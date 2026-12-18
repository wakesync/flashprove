-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Surface.Iop

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **The random string.** Let $\nu_1, \dots, \nu_l$ be an IOP's list of names (`HolographicIOP`), of length $l$, and $H_{11}$ the hash with tag $11$ (`tagged`). The _random string_ is $\Sigma = (H_{11}(\nu_1), \dots, H_{11}(\nu_l))$. These names are fixed, so the prover knows $\Sigma$ before it commits. -/
def HolographicIOP.drawString (P : HolographicIOP) :
    DeterministicAlgorithm (List Bytes) :=
  let draw (name : Bytes) := hash (tagged 11 name)
  P.randomString.mapM draw

/-! **The commitment to a secret in an IOP.** Let $S$ be an encoding (`Encoding`) with commit function $\mathsf{Com}_S$ (`Encoding.commit`), $\bar H$ the hash function under the proof-of-work fallback (`workFallback`) and $\Sigma$ the random string of an IOP (`HolographicIOP.drawString`), drawn with $\bar H$. The _commitment_ to a secret $u$ with randomness $\theta$ is $\mathsf{Com}_S^{\bar H}(\Sigma, u; \theta)$. -/
def HolographicIOP.commit (P : HolographicIOP) {role Secret}
    (S : Encoding role Secret) (secret : Secret)
    (randomness : S.EncodingRandomness × Salts) :
    DeterministicAlgorithm Commitment :=
  DeterministicAlgorithm.underOverride workFallback do
    S.commit (← P.drawString) secret randomness

/-! **The commitment scheme of an encoding.** An IOP $\Pi$ (`HolographicIOP`), an encoding $S$ of secrets $u$ (`Encoding`) and a map $f$ from secrets to values $v$, such as models, give a commitment scheme for values (`CommitmentScheme`). Its commit keys $\mathsf{ck}$ are index keys (`IndexKey`), and its commitments are commitments with header $(C, \mathsf{hd})$, $(D, \mathsf{hd}')$ (`Encoding.checkProof`).

- The openings are pairs $(u, \theta)$ of a secret $u$ and randomness $\theta$, which is randomness for the encoder and a table of salts (`Encoding.commit`). Such a pair opens $(C, \mathsf{hd})$ to $v$ if $f(u) = v$ and $C$ is the commitment to $u$ with $\theta$ (`HolographicIOP.commit`). This test reads neither $\mathsf{ck}$ nor $\mathsf{hd}$.
- The commit verifier computes the random string (`HolographicIOP.drawString`). It accepts $(C, \mathsf{hd})$ and a proof if the check of a commit proof under $\mathsf{ck}$ decides yes (`decides`).
- The link verifier accepts $(C, \mathsf{hd})$, $(D, \mathsf{hd}')$ and a proof if $C = D$ and, likewise, the check of a link proof for $(D, \mathsf{hd}')$ decides yes. -/
def HolographicIOP.commitmentScheme (P : HolographicIOP) {role Secret Value}
    (S : Encoding role Secret) (value : Secret → Value) :
    CommitmentScheme Value IndexKey (Commitment × Bytes) Bytes :=
  let verify linking key cm proof :=
    decides do S.checkProof linking (← P.drawString) key cm proof
  { Opening := Secret × S.EncodingRandomness × Salts
    opens
      | _, (C, _), x, (secret, randomness) => do
        let recomputed ← P.commit S secret randomness
        pure (value secret = x && recomputed = C)
    verify := verify (linking := false)
    links
      | key, (C, _), (D, head), proof => do
        pure (C = D && (← verify (linking := true) key (D, head) proof)) }

/-! **Passing commit strings.** Take an IOP (`HolographicIOP`), an encoding (`Encoding`) and a commitment $C$. Let a commit string split for $C$ into a commitment with header and a proof (`Encoding.split`). It _passes_ for $C$ with a commit key $\mathsf{ck}$ if the check of $\mathsf{ck}$ (`Encoding.checkKey`) decides yes (`decides`) and the commit verifier of the encoding (`HolographicIOP.commitmentScheme`) accepts both parts under $\mathsf{ck}$. -/
def HolographicIOP.acceptsCommitString (P : HolographicIOP) {role Secret}
    (S : Encoding role Secret) (C : Commitment) :
    IndexKey × Bytes → DeterministicAlgorithm Bool
  | (key, proofString) => do
    let (cm, proof) := S.split C proofString
    pure ((← decides (S.checkKey key)) &&
      (← (P.commitmentScheme S id).verify key cm proof))

/-! **The key check for index keys.** Let $p$ be a batch layout of an IOP (`HolographicIOP`) and $\Sigma$ a list of byte strings. An index key (`IndexKey`) passes at $p$ for $\Sigma$ if $p$ has no index, or if it passes its check (`PublicIndex.check`) for the index of $p$ and $\Sigma$. It _passes the key check_ at $p$ if this holds for the random string (`HolographicIOP.drawString`), under the proof-of-work fallback (`decides`). -/
def HolographicIOP.checkKey (P : HolographicIOP) (p : P.BatchLayout)
    (key : IndexKey) (string : List Bytes) : Check Unit :=
  match P.index p with
  | some I => I.check string key
  | none => pure ()
def HolographicIOP.keyPasses (P : HolographicIOP)
    (p : P.BatchLayout) (key : IndexKey) : DeterministicAlgorithm Bool :=
  decides (α := Unit) do P.checkKey p key (← P.drawString)

/-! **The check of a batch string.** Let $p$ be a batch layout of an IOP (`HolographicIOP`), with online verifiers $V_p^a$ for proof attempts $a \in \{1, 2\}$, batch label $\mathsf{lab}_p$ and layout bytes $\bar p$. Bytes $\mathbb B$, $\|$ and $0^{32}$ are as in `Bytes`. The check takes a batch string, an index key $\mathsf{ik}$ (`IndexKey`) with index sample $\sigma_I$ (`IndexKey.sample`), the random string $\Sigma$ (`HolographicIOP.drawString`), and a commitment summary, the root of a working copy and an out-of-domain sample: $(\mathsf{sum}, \mathsf{rt}, \sigma)$ for the weights and $(\mathsf{sum}', \mathsf{rt}', \sigma')$ for the safeguard (`checkCopy`). With the key tag $\mathsf{tag}(\mathsf{ik})$ (`IndexKey.tagBytes`), the _batch header_ is $\mathsf{hd}_p(\mathsf{ik}) = \mathsf{lab}_p \| \mathsf{tag}(\mathsf{ik}) \| \bar p$.

1. The batch string is parsed completely (`Reading.whole`) as $f_1 \| f_2 \| \mathsf{rt}_{\mathsf{sl}} \| u \| \pi'$, with arbitrary flag bytes $f_1, f_2 \in \mathbb B$, the root $\mathsf{rt}_{\mathsf{sl}} \in \mathbb B^{32}$ of a tree of slots (`HolographicIOP.proveBatch`), an arbitrary $u \in \mathbb B^{32}$, and the rest $\pi'$. Put $a = 2$ if $f_2 = 1$, and $a = 1$ otherwise.
2. $V_p^a(\Sigma, \sigma, \sigma', \sigma_I)$ is executed on $\pi'$ (`Verifier.run`). The working copies are oracles $1$ and $8$, under $\mathsf{rt}$ and $\mathsf{rt}'$, and the codeword of the index, if there is one, is read under the root of $\mathsf{ik}$ (`indexOracle`). The first transcript state is the one below, where $\mathsf{ext}$ extends a state by a role tag, here $\texttt{batch}$, and data (`chain`).

$$\mathsf{ext}\big(0^{32}, \texttt{batch}, \mathsf{hd}_p(\mathsf{ik}) \| \mathsf{sum} \| f_1 \| f_2 \| \mathsf{rt}_{\mathsf{sl}} \| u \| \mathsf{sum}'\big).$$
The check returns $\mathsf{rt}_{\mathsf{sl}}$, $a$, the verifier's batch result and the last transcript. Of the IOP, only its labels and the layout bytes are hashed directly. The index key enters through its key tag, and its root isn't compared with the index (`PublicIndex.check`). The verifier's moves and $\Sigma$ aren't hashed directly. -/
def HolographicIOP.batchHeader (P : HolographicIOP)
    (p : P.BatchLayout) (key : IndexKey) : Bytes :=
  P.batchLabel p ++ key.tagBytes ++ P.layoutBytes p
def HolographicIOP.checkBatchString (P : HolographicIOP)
    (p : P.BatchLayout) (key : IndexKey) (string : List Bytes) :
    (copy copy' : Bytes × Bytes × Bytes) → (proofString : Bytes) →
      Check (Bytes × Bool × P.BatchResult × Transcript)
  | (statement, root, sample), (statement', root', sample'), proofString =>
    Reading.whole proofString do
      let options ← read 2
      let slotsRoot ← read 32
      let free ← read 32
      let start ← chain (littleEndian 32 0) "batch"
        (P.batchHeader p key ++ statement ++ options ++ slotsRoot ++
          free ++ statement')
      let second := options.getD 1 0 == 1
      let oracle (I : PublicIndex) := (indexOracle, I.format, key.root)
      let (result, last) ←
        (P.onlineBatch p second string sample sample' key.sample).run start
          ([(1, P.weights.copy, root), (8, P.safeguard.copy, root')] ++
            (P.index p).toList.map oracle)
      pure (slotsRoot, second, result, last)

/-! **Proofs and the check of a batch.** A _proof-string tuple_ $\Psi$ holds what all requests of a batch share: the strings of the commitments to the weights and to the safeguard (`SecretStrings`), and a proof string for the batch, the _batch string_. The shared proof of the compiled argument (`HolographicIOP.verifyRequest`) is only a part of it: both working-copy strings and the batch string. A _proof_ for an IOP (`HolographicIOP`) is a triple $\pi = (p, \mathsf{ik}, \Psi)$ of a batch layout $p$, an index key $\mathsf{ik}$ (`IndexKey`) and such a tuple. The check of a batch takes commitments $C$ to the weights and $C'$ to the safeguard (`Commitment`) and $\pi$. It computes the random string $\Sigma$ (`HolographicIOP.drawString`), and passes if the following holds.

1. $\mathsf{ik}$ passes at $p$ for $\Sigma$ (`HolographicIOP.checkKey`).
2. $C$ passes the check of its strings in $\Psi$ (`Encoding.checkCommitment`), and its working-copy string passes for the result (`checkCopy`). Then the same holds for $C'$.
3. With the values from step 2, the batch string of $\Psi$ passes its check, whose values are returned (`HolographicIOP.checkBatchString`). -/
structure SharedProof where
  (weights safeguard : SecretStrings)
  batch : Bytes
structure HolographicIOP.Proof (P : HolographicIOP) where
  layout : P.BatchLayout
  key : IndexKey
  shared : SharedProof
def HolographicIOP.checkBatch (P : HolographicIOP) (C C' : Commitment)
    (proof : P.Proof) :
    Check (Bytes × Bool × P.BatchResult × Transcript) := do
  let string ← P.drawString
  P.checkKey proof.layout proof.key string
  let (own, own') := (proof.shared.weights, proof.shared.safeguard)
  let copy ← checkCopy (← P.weights.checkCommitment string C own) own.copy
  let copy' ←
    checkCopy (← P.safeguard.checkCommitment string C' own') own'.copy
  P.checkBatchString proof.layout proof.key string copy copy'
    proof.shared.batch

/-! **The check of a slot string.** Let $p$ be a batch layout of an IOP, with $N_p$ slots, mask length $l_p$ and slot predicates $\mathsf{Acc}_p^a$ for proof attempts $a$ (`HolographicIOP`). The check takes $p$, the root $\mathsf{rt}_{\mathsf{sl}}$ of a tree of slots, a proof attempt $a$ and a batch result $z$ from the check of a batch string (`HolographicIOP.checkBatchString`), a prompt $x$ with its score in front, an output $y$ and a slot string. Let $x^-$ be $x$ without its first entry, the score, which only step 4 reads. Bytes $\mathbb B$, $\|$ and $0^1$ are as in `Bytes`, $\mathrm{val}$ is `number`, $\langle\!\langle \cdot \rangle\!\rangle$ is `wordBytes`, and $H_n$ is the hash with tag $n \in \mathbb N$ (`tagged`). The check passes if the following holds.

1. The slot string is parsed completely (`Reading.whole`) as $0^1 \| u \| \bar e \| \mathsf{s}_1 \| \mathsf m \| \mathsf{s}_2 \| v \| \mathsf{path}$: a slot $i = \mathrm{val}(u)$ with $u \in \mathbb B^4$, two further commitments $\bar e \in \mathbb B^{64}$ of the slot, salts $\mathsf{s}_1, \mathsf{s}_2 \in \mathbb B^{40}$, a request mask $\mathsf m \in \mathbb B^{l_p}$, an arbitrary $v \in \mathbb B^{20}$ and an authentication path $\mathsf{path}$.
2. The _auxiliary commitment_ is $e_0 = H_{23}(\mathsf{s}_2 \| v)$, and the _request commitment_ is $e = H_6(\mathsf{s}_1 \| \mathsf m \| e_0 \| \langle\!\langle x^- \rangle\!\rangle \| \langle\!\langle y \rangle\!\rangle)$.
3. By $\mathsf{path}$, $H_{22}(e \| \bar e)$ is at position $i$ of $N_p$ under $\mathsf{rt}_{\mathsf{sl}}$ (`checkPaths`).
4. $\mathsf{Acc}_p^a(z, i, \mathsf m, x, y)$ holds. -/
def HolographicIOP.checkSlotString (P : HolographicIOP)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (result : P.BatchResult) (prompt output : List Token)
    (proofString : Bytes) : Check Unit :=
  Reading.whole proofString do
    let zero ← read 1
    let slot ← read 4
    let otherEnvelopes ← read 64
    let salt ← read 40
    let mask ← read (P.maskLength p)
    guard (zero = [0])
    let replySalt ← read 40
    let free ← read 20
    let replyEnvelope ← hash (tagged 23 (replySalt ++ free))
    let requestEnvelope ← hash (tagged 6 (salt ++ mask ++ replyEnvelope ++
      wordBytes prompt.tail ++ wordBytes output))
    checkPaths (P.maxBatchSize p) slotsRoot
      [(number slot, ← hash (tagged 22 (requestEnvelope ++ otherEnvelopes)))]
    guard (P.acceptsSlot p second result (number slot) mask prompt output)

/-! **The opening of a slot.** Let $p$ be a batch layout of an IOP, with $N_p$ slots, mask length $l_p$ and maps $\mathsf{Read}_p^a$ for proof attempts $a$ (`HolographicIOP`). Safeguard bits are read from the root $\mathsf{rt}_{\mathsf{sl}}$ of a tree of slots, a proof attempt $a$ and a batch result $z$ from the check of a batch string at $p$ (`HolographicIOP.checkBatchString`) and from a further proof string, the _opening_ of a slot. Bytes $\mathbb B$ and $\|$ are as in `Bytes`, $\mathrm{val}$ is `number`, and $H_n$ is the hash with tag $n \in \mathbb N$ (`tagged`).
1. The opening is parsed completely as $u \| \bar e \| \mathsf{s} \| \mathsf m' \| \mathsf{path}$: a slot $i = \mathrm{val}(u)$ with $u \in \mathbb B^4$, two commitments $\bar e \in \mathbb B^{64}$ of the slot, a salt $\mathsf{s} \in \mathbb B^{32}$, a safeguard-bit mask $\mathsf m' \in \mathbb B^{l_p}$ and an authentication path $\mathsf{path}$.
2. The _safeguard-bits commitment_ is $e = H_{24}(\mathsf{s} \| \mathsf m')$. By $\mathsf{path}$, $H_{22}(\bar e \| e)$ is at position $i$ of $N_p$ under $\mathsf{rt}_{\mathsf{sl}}$ (`checkPaths`).
3. Let $b = \mathsf{Read}_p^a(z, i, \mathsf m')$. The check rejects if $b = \bot$, and returns $(i, b)$ otherwise. -/
def HolographicIOP.readOpening (P : HolographicIOP)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (result : P.BatchResult) (opening : Bytes) : Check (ℕ × ℕ) :=
  Reading.whole opening do
    let slot ← read 4
    let otherEnvelopes ← read 64
    let salt ← read 32
    let mask ← read (P.maskLength p)
    let salted ← hash (tagged 24 (salt ++ mask))
    checkPaths (P.maxBatchSize p) slotsRoot
      [(number slot, ← hash (tagged 22 (otherEnvelopes ++ salted)))]
    match P.readBits p second result (number slot) mask with
    | some bits => pure (number slot, bits)
    | none => failure

/-! **The check of a slot.** A _slot proof_ $\sigma = (c, o)$ consists of two byte strings, a _slot string_ $c$ and an opening $o$. The check takes a batch layout $p$ of an IOP, the root of a tree of slots, the proof attempt and the batch result from the check of a batch string (`HolographicIOP.checkBatchString`), a request to prove $r = (x, y, \mathsf{sc}, b)$ with prompt $x$ (without a score), output $y$, score $\mathsf{sc}$ and safeguard bits $b$ (`ProofRequest`), and a slot proof. Let $\mathsf{sc} \| x$ be $x$ with $\mathsf{sc}$ in front.
1. $p$ allows $\mathsf{sc} \| x$ (`HolographicIOP`).
2. The slot string passes its check for $\mathsf{sc} \| x$ and $y$ (`HolographicIOP.checkSlotString`).
3. For the slot number $i$ of $c$ (`slotNumber`), the opening gives $(i, b)$ (`HolographicIOP.readOpening`). -/
abbrev SlotProof : Type := Bytes × Bytes
def HolographicIOP.checkSlot (P : HolographicIOP)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (result : P.BatchResult) (r : ProofRequest) : SlotProof → Check Unit
  | (slotString, opening) => do
    guard (P.Allows p (r.score :: r.prompt))
    P.checkSlotString p slotsRoot second result (r.score :: r.prompt)
      r.output slotString
    let opened ← P.readOpening p slotsRoot second result opening
    guard (opened = (slotNumber slotString, r.bits))

/-! **The verifier of a request.** For an IOP $\Pi$ (`HolographicIOP`) and hash function $H$, the verifier $\mathcal V_\Pi^H$ takes a batch layout $p$, an index key $\mathsf{ik}$, which it doesn't check (`IndexKey`), commitments with header $\hat C, \hat C'$ (`Encoding.checkProof`), a request to prove (`ProofRequest`), a shared proof of two working-copy strings and a batch string, and a slot proof (`HolographicIOP.checkSlot`). It accepts if the following pass under the proof-of-work fallback (`decides`), each on the values of the steps before.

1. The first working-copy string for $\hat C$, and the second for $\hat C'$ (`checkCopy`).
2. The batch string, for $p$, $\mathsf{ik}$ and the drawn random string (`HolographicIOP.checkBatchString`).
3. The slot, for the request and the slot proof. -/
def HolographicIOP.verifyRequest (P : HolographicIOP)
    (p : P.BatchLayout) (key : IndexKey) (cm cm' : Commitment × Bytes)
    (r : ProofRequest) :
    (shared : Bytes × Bytes × Bytes) → SlotProof → DeterministicAlgorithm Bool
  | (copy, copy', batch), part => decides do
    let copy ← checkCopy cm copy
    let copy' ← checkCopy cm' copy'
    let (slotsRoot, second, result, _) ←
      P.checkBatchString p key (← P.drawString) copy copy' batch
    P.checkSlot p slotsRoot second result r part

/-! **The full request check.** Given commitments $C, C'$ to weights and safeguard, a request to prove $r$ (`ProofRequest`), a proof $\pi$ and a slot proof $\sigma$, the _full request check_ passes if the batch passes its check for $C, C', \pi$ (`HolographicIOP.checkBatch`), and then the slot does, with $r$ and $\sigma$ (`HolographicIOP.checkSlot`). With hash function $H$, its decision (`decides`) is written $\mathsf{Check}^H(C, C', r, \pi, \sigma)$. -/
def HolographicIOP.checkAll (P : HolographicIOP)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof)
    (part : SlotProof) : Check Unit := do
  let (slotsRoot, second, result, _) ← P.checkBatch C C' proof
  P.checkSlot proof.layout slotsRoot second result r part

/-! **The indexer of the compiled argument.** Let $\Pi$ be an IOP (`HolographicIOP`) with batch layouts $p$ and encodings $S, S'$ of weights and safeguards. Its _keys_ are key sets (`KeySet`) with the batch layouts as key names, index keys (`IndexKey`) as commit and verifier keys, and committed indices (`CommittedIndex`) as prover keys.

With a hash function $H$, $\mathsf{Ind}_\Pi^H$ commits to each index in the list of $\Pi$ (`PublicIndex.commit`), for the random string (`HolographicIOP.drawString`). It returns $(\mathsf{ci}_p)_p$, where $\mathsf{ci}_p$ is the committed index of the index of $p$, or the empty one if $p$ has none. Let $\bar H$ be $H$ under the proof-of-work fallback (`workFallback`) and $\mathsf{Ind}_S, \mathsf{Ind}_{S'}$ the indexers of the encodings (`Encoding.indexer`). The _indexer_ $\mathcal I^H$ runs
$$(\mathsf{ci}_p)_p \gets \mathsf{Ind}_\Pi^{\bar H};\ \ \mathsf{ci} \gets \mathsf{Ind}_S^{\bar H};\ \ \mathsf{ci}' \gets \mathsf{Ind}_{S'}^{\bar H}.$$
It returns the index keys of $\mathsf{ci}, \mathsf{ci}'$ as commit keys, $\mathsf{ci}_p$ as the prover key of $p$, and the index key of $\mathsf{ci}_p$ as its verifier key. -/
abbrev HolographicIOP.Keys (P : HolographicIOP) : Type :=
  KeySet P.BatchLayout IndexKey CommittedIndex IndexKey
def HolographicIOP.indexer (P : HolographicIOP) :
    DeterministicAlgorithm (P.BatchLayout → CommittedIndex) := do
  let commit (I : PublicIndex) := do I.commit (← P.drawString)
  let made ← P.indices.mapM commit
  let indexFor p := made.getD (P.indexOf p) {}
  pure indexFor
def HolographicIOP.generateKeys (P : HolographicIOP) :
    DeterministicAlgorithm P.Keys :=
  DeterministicAlgorithm.underOverride workFallback do
    let proverKey ← P.indexer
    let first ← P.weights.indexer
    let second ← P.safeguard.indexer
    pure { modelKey := first.key, constraintsKey := second.key
           proverKey, verifierKey p := (proverKey p).key }

/-! **Salts for the safeguard.** The _later salts_ of a table of salts $T$ (`Salts`) are the table $T^+$ with $T^+(h, j, j') = T(4 + h, j, j')$ for $h, j, j' \in \mathbb N$. -/
def laterSalts (salts : Salts) : Salts
  | (group, index) => salts (4 + group, index)

/-! **The proof of a batch.** Take a batch layout $p$ of an IOP, with $N_p$ slots $i$ (`HolographicIOP`), a committed index (`CommittedIndex`) whose key has the evaluation point $\xi_I$, the commit outputs of both secrets (`HolographicIOP.Provers.State`), pairs $(x_i, y_i)$ of a prompt with its score in front and an output, empty past the end of their list, a table of salts $T$ (`Salts`), and an online prover with request and safeguard-bit masks $\mathsf m_i, \mathsf m'_i$ at $\xi_I$ (`OnlineProver`). Put $T_{hij} = T(h, i, j)$ for $h, j \in \mathbb N$, and let $x_i^-$ be $x_i$ without its first entry. Here $H_n$ is the hash with tag $n \in \mathbb N$ (`tagged`), $\|$ and $0^l$ ($l \in \mathbb N$) are as in `Bytes`, $\langle \cdot \rangle_l$ is `littleEndian`, and $\langle\!\langle \cdot \rangle\!\rangle$ is `wordBytes`.

1. Each slot $i < N_p$ gets three salted hashes, given below, its _salted commitments_: the request commitment $e_i$ (`HolographicIOP.checkSlotString`), a commitment $e'_i$ to $32$ zero bytes, and the safeguard-bits commitment $e''_i$ (`HolographicIOP.readOpening`). The _tree of slots_ is the tree (`Tree.over`) over all $H_{22}(e_i \| e'_i \| e''_i)$, with root $\mathsf{rt}_{\mathsf{sl}}$ and authentication paths $\mathsf{path}_i$.
2. The strategy for proof attempt $a \in \{1, 2\}$ is serialized to a proof string $\pi'$ (`Verifier.write`, `twoAttempts`), with salts $T(1 + a, \cdot, \cdot)$ and the verifier and first state of `HolographicIOP.checkBatchString`. Working copies and the index's codeword are already sent.

The outputs are the batch string $\pi_{\mathsf{bat}}$, slot strings $c_i$ and openings $o_i$, for the attempt $a$ that is output:
$$\begin{array}{rl} e_i = & H_6(T_{0i0} \| \mathsf m_i \| H_{23}(T_{0i1} \| 0^{20}) \| \langle\!\langle x_i^- \rangle\!\rangle \| \langle\!\langle y_i \rangle\!\rangle) \\ e'_i = & H_{26}(T_{1i1} \| 0^{32}) \\ e''_i = & H_{24}(T_{1i0} \| \mathsf m'_i) \\ \pi_{\mathsf{bat}} = & 0^1 \| \langle a - 1 \rangle_1 \| \mathsf{rt}_{\mathsf{sl}} \| 0^{32} \| \pi' \\ c_i = & 0^1 \| \langle i \rangle_4 \| e'_i \| e''_i \| T_{0i0} \| \mathsf m_i \| T_{0i1} \| 0^{20} \| \mathsf{path}_i \\ o_i = & \langle i \rangle_4 \| e_i \| e'_i \| T_{1i0} \| \mathsf m'_i \| \mathsf{path}_i \end{array}$$ -/
def HolographicIOP.proveBatch (P : HolographicIOP)
    (p : P.BatchLayout) (index : CommittedIndex)
    (outputs : ForBoth CommitOutput)
    (messages : List (List Token × List Token)) (online : OnlineProver)
    (salts : Salts) :
    DeterministicAlgorithm (Bytes × (ℕ → SlotProof)) := do
  let (model, guard) := outputs
  let zeros := littleEndian 32 0
  let point := index.key.sample.take 32
  let requestMask slot := let (mask, _) := online.masks point slot; mask
  let bitsMask slot := let (_, mask) := online.masks point slot; mask
  let envelopes (slot : ℕ) := do
    let (prompt, output) := messages.getD slot ([], [])
    let reply ← hash (tagged 23
      (salts (0, slot, 1) ++ littleEndian 20 0))
    pure (← hash (tagged 6 (salts (0, slot, 0) ++
        requestMask slot ++ reply ++ wordBytes prompt.tail ++
        wordBytes output)),
      ← hash (tagged 26 (salts (1, slot, 1) ++ zeros)),
      ← hash (tagged 24 (salts (1, slot, 0) ++ bitsMask slot)))
  let salted ← (List.range (P.maxBatchSize p)).mapM envelopes
  let leaf : Bytes × Bytes × Bytes → DeterministicAlgorithm Bytes
    | (request, empty, bits) => hash (tagged 22 (request ++ empty ++ bits))
  let slots ← Tree.over (← salted.mapM leaf)
  let string ← P.drawString
  let head (second : Bool) : Bytes :=
    [0, if second then 1 else 0] ++ slots.root ++ zeros
  let attempt (second : Bool) := do
    let treeSalts index := salts (2 + second.toNat, index)
    (P.onlineBatch p second string model.sample guard.sample
        index.key.sample).write treeSalts
      (online.prover second string model.sample guard.sample point) 0
      (← chain (littleEndian 32 0) "batch" (P.batchHeader p index.key ++
        model.statement ++ head second ++ guard.statement))
      ([(1, model.sent), (8, guard.sent)] ++ index.sent) []
  let (second, proofString, _) ← twoAttempts attempt
  let part (slot : ℕ) :=
    let (request, empty, bits) := salted.getD slot ([], [], [])
    let path := slots.opening [slot]
    ([0] ++ littleEndian 4 slot ++ empty ++ bits ++
        salts (0, slot, 0) ++ requestMask slot ++
        salts (0, slot, 1) ++ littleEndian 20 0 ++ path,
      littleEndian 4 slot ++ request ++ empty ++
        salts (1, slot, 0) ++ bitsMask slot ++ path)
  pure (head second ++ proofString, part)

/-! **The steps of the honest prover.** Let $\Phi$ be honest provers of an IOP $\Pi$ (`HolographicIOP.Provers`), with sets of random tapes $\mathcal T, \mathcal T', \mathcal T''$, encoding provers $\mathsf{EP}, \mathsf{EP}'$ and an online prover $\mathsf{OP}_p$ for each batch layout $p$. Let $w$ be weights, $g$ a safeguard, and $T^+$ the later salts of a table of salts $T$ (`laterSalts`). Tapes are drawn by the algorithms of $\Phi$, and hashes are computed under the proof-of-work fallback (`withWorkFallback`). The compiled prover (`HolographicIOP.Provers.compile`) and the batch, joint and staggered provers of Section 8 ("Shared commitments and weight interoperability" of STATEMENTS.html) are made of the following steps.

A _model state_ is a tuple $(w, \rho, T, \Sigma, O)$ with $\rho \in \mathcal T$, a list of byte strings $\Sigma$ and a commit output $O$ (`CommitOutput`). A _state_ is a tuple $((w, g), \rho, T, \rho', (O, O'))$ with $\rho' \in \mathcal T' \cup \{\bot\}$ and a second commit output $O'$.
$\mathsf{Draw}$ draws $\rho \in \mathcal T$ and a table of salts $T$ (`drawSalts`) with salt length $32$ in group $0$.
$\mathsf{ComMod}(w, (\rho, T))$ computes the random string $\Sigma$ (`HolographicIOP.drawString`) and the commit output $O$ of $w$ (`Encoding.commitOutput`) with $\mathsf{EP}(w, \rho, \bot)$ and $T$ for both tables. It returns $(w, \rho, T, \Sigma, O)$.
$\mathsf{ComSg}(g, (w, \rho, T, \Sigma, O))$ computes the commit output $O'$ of $g$ with $\mathsf{EP}'(w, g, \rho, \bot)$ and $T^+$ for both tables. It returns $((w, g), \rho, T, \bot, (O, O'))$.
$\mathsf{Ren}$, on a state with $(w, g), \rho, T$, draws $\rho' \in \mathcal T'$ and salts $T_1$ as above, and computes $\Sigma$ and commit outputs with link proofs: $O_1$ of $w$ with $\mathsf{EP}(w, \rho, \rho')$ and $T, T_1$, and $O_1'$ of $g$ with $\mathsf{EP}'(w, g, \rho, \rho')$ and $T^+, T_1^+$. It returns $((w, g), \rho, T, \rho', (O_1, O_1'))$.
$\mathsf{Prv}$ takes $p$, a committed index (`CommittedIndex`), a state $((w, g), \rho, T, \rho', (O, O'))$ and a list $\vec m$ of prompts with scores and outputs. It draws $\rho'' \in \mathcal T''$ for $p$ and salts of length $40$ in group $0$, and proves $\vec m$ with $\mathsf{OP}_p(w, g, \rho, \rho', \rho'', \vec m)$ from $(O, O')$ (`HolographicIOP.proveBatch`). It returns the batch string and a slot proof for each slot. -/
structure HolographicIOP.Provers.ModelState {P : HolographicIOP}
    (H : P.Provers) where
  weights : P.Weights
  tape : H.Tape
  salts : Salts
  string : List Bytes
  output : CommitOutput
structure HolographicIOP.Provers.State {P : HolographicIOP}
    (H : P.Provers) where
  secrets : P.Secrets
  tape : H.Tape
  salts : Salts
  linkTape : Option H.LinkTape
  outputs : ForBoth CommitOutput
def HolographicIOP.Provers.draw {P : HolographicIOP} (H : P.Provers) :
    RandomizedAlgorithm (H.Tape × Salts) := do
  pure (← H.sampleTape, ← drawSalts 32)
def HolographicIOP.Provers.commitModel {P : HolographicIOP} (H : P.Provers)
    (w : P.Weights) : H.Tape × Salts → RandomizedAlgorithm H.ModelState
  | (ρ, salts) => withWorkFallback do
    let string ← P.drawString
    let output ← P.weights.commitOutput (linking := false) string w
      (H.modelCommitter w ρ none) salts salts
    pure ⟨w, ρ, salts, string, output⟩
def HolographicIOP.Provers.commitSafeguard {P : HolographicIOP}
    (H : P.Provers) (g : P.Safeguard) :
    H.ModelState → RandomizedAlgorithm H.State
  | ⟨w, ρ, salts, string, output⟩ => withWorkFallback do
    let output' ← P.safeguard.commitOutput (linking := false) string g
      (H.safeguardCommitter (w, g) ρ none) (laterSalts salts) (laterSalts salts)
    pure ⟨(w, g), ρ, salts, none, (output, output')⟩
def HolographicIOP.Provers.renew {P : HolographicIOP} (H : P.Provers) :
    H.State → RandomizedAlgorithm H.State
  | ⟨(w, g), ρ, salts, _, _⟩ => do
    let ρ' := some (← H.sampleLinkTape)
    let fresh ← drawSalts 32
    withWorkFallback do
      let string ← P.drawString
      let output ← P.weights.commitOutput (linking := true) string w
        (H.modelCommitter w ρ ρ') salts fresh
      let output' ← P.safeguard.commitOutput (linking := true) string g
        (H.safeguardCommitter (w, g) ρ ρ') (laterSalts salts) (laterSalts fresh)
      pure ⟨(w, g), ρ, salts, ρ', (output, output')⟩
def HolographicIOP.Provers.prove {P : HolographicIOP} (H : P.Provers)
    (p : P.BatchLayout) (index : CommittedIndex) (state : H.State)
    (messages : List (List Token × List Token)) :
    RandomizedAlgorithm (Bytes × (ℕ → SlotProof)) := do
  let τ ← H.sampleBatchTape p
  withWorkFallback (P.proveBatch p index state.outputs messages
    (H.onlineProver p state.secrets state.tape state.linkTape τ messages)
    (← drawSalts 40))

/-! **The compiler: indexer and verifiers.** Let $\Pi$ be an IOP (`HolographicIOP`) with encodings $S$ of weights $w$ and $S'$ of safeguards $g$, and $\mathcal R$ a relation (`Relation`). Let $w \mapsto M_w$ map weights to models, $g \mapsto B_g$ safeguards to constraints, and $\phi$ each request of $\mathcal R$ to a request to prove (`ProofRequest`). The _compiler_ gives the following preprocessing argument for $\mathcal R$ (`BatchArgument`).

The indexer is the algorithm $\mathcal I$ defined below (`HolographicIOP.generateKeys`), and the key names are the batch layouts $p$. Take a batch $\vec r$, with a request or $\bot$ as $r_i$ in slot $i \in \mathbb N$. Let $x_i, y_i$ be prompt and output of $\phi(r_i)$, empty at $r_i = \bot$. The key name $p$ supports $\vec r$ if $(x_i, y_i)$ is well formed for $\Pi$ at each $r_i \ne \bot$, and the pairs $(x_i, y_i)$ can form a batch at $p$.
The commitment schemes are those of the encodings $S, S'$ (`HolographicIOP.commitmentScheme`), along $w \mapsto M_w$ and $g \mapsto B_g$. All parties know $\Pi$ and compute its random string themselves, by hashing fixed names (`HolographicIOP.drawString`).
Take a hash function $H$, a batch layout $p$, an index key $\mathsf{ik}$ (`IndexKey`), commitments with header $\hat C, \hat C'$, a request $r$, a shared proof $\pi$ of three byte strings and a slot proof $\sigma$ (`HolographicIOP.checkSlot`) as private part. With the verifier $\mathcal V_\Pi$ of a request (`HolographicIOP.verifyRequest`), the verifier $\mathcal V$ is $\mathcal V^H(p, \mathsf{ik}, \hat C, \hat C', r, \pi, \sigma) = \mathcal V_\Pi^H(p, \mathsf{ik}, \hat C, \hat C', \phi(r), \pi, \sigma)$. -/
def HolographicIOP.compile (P : HolographicIOP)
    {R : Relation} (model : P.Weights → R.Model)
    (constraints : P.Safeguard → R.Constraints)
    (request : R.Request → ProofRequest) : BatchArgument R :=
  let texts : Option R.Request → List Token × List Token
    | some r => ((request r).prompt, (request r).output)
    | none => ([], [])
  { KeyName := P.BatchLayout, CommitKey := IndexKey
    ProverKey := CommittedIndex, VerifierKey := IndexKey
    index := P.generateKeys
    Supports p batch :=
      (∀ r, some r ∈ batch →
        P.WellFormed (request r).prompt (request r).output) ∧
      P.Admitted p (batch.map texts)
    Commitment := Commitment × Bytes
    CommitProof := Bytes
    model := P.commitmentScheme P.weights model
    constraints := P.commitmentScheme P.safeguard constraints
    Proof := Bytes × Bytes × Bytes
    Part := SlotProof
    verify p key cm cm' r := P.verifyRequest p key cm cm' (request r) }

/-! **The compiler: honest committer and prover.** Let $\Phi$ be honest provers of an IOP $\Pi$, with the steps $\mathsf{Draw}$, $\mathsf{ComMod}$, $\mathsf{ComSg}$, $\mathsf{Ren}$, $\mathsf{Prv}$, their states, and the encoding provers $\mathsf{EP}, \mathsf{EP}'$ (`HolographicIOP.Provers.State`). The honest committer and prover $\operatorname{Prov}_\Pi(\Phi)$ (`BatchArgument.Prover`) for the compiled argument is as follows, with the algorithms $\mathcal C$, $\mathcal C'$, $\mathsf{Renew}$ and $\mathcal P$. Its secrets are the weights $w$ and the safeguards $g$, and its domain has all pairs $(w, g)$. Commit strings and link proofs are published in split form (`Encoding.split`).

$\mathcal C$ runs $\mathsf{Draw}$ and $\mathsf{ComMod}$ on $w$. $\mathcal C'$ takes the state of $\mathcal C$, with tape $\rho_1$ and salts $T_1$, and runs $\mathsf{Draw}$ again, which gives $\rho_2, T_2$. It replaces the tape by $\mathsf{join}(\rho_1, \rho_2)$ (`HolographicIOP.Provers`) and the salts by the table that is $T_1$ at groups $h \in \mathbb N$ below $4$ and $T_2$ at $h \ge 4$, and runs $\mathsf{ComSg}$ on $g$. Each ignores its commit key and publishes the commit string of its commit output.
Let $\rho, T$ be the tape and the salts in the state of the step, and $\omega, \omega'$ the encoder randomness (`Committer`) of $\mathsf{EP}(w, \rho, \bot)$ and $\mathsf{EP}'(w, g, \rho, \bot)$. The openings are $(w, \omega, T)$ and $(g, \omega', T^+)$ (`laterSalts`).
$\mathsf{Renew}$ runs $\mathsf{Ren}$ and publishes both link proofs.
Let $p$ be the key name, a batch layout. The prover key is a committed index. Take a batch with a request or $\bot$ as $r_i$ in slot $i \in \mathbb N$, and the map $\phi$ to requests to prove (`HolographicIOP.compile`). Let $x_i, y_i, \mathsf{sc}_i$ be prompt, output and score of $\phi(r_i)$ (`ProofRequest`), and $\mathsf{sc}_i \| x_i$ the prompt with the score in front. Let $\vec m$ list $m_i = (\mathsf{sc}_i \| x_i, y_i)$, and $m_i = ((0), ())$ at $r_i = \bot$. $\mathcal P$ runs $\mathsf{Prv}$ on $p$, the prover key, its state and $\vec m$, and leaves the state unchanged. The shared proof consists of the batch string and the working-copy strings of both commit outputs in the state. The private parts are the slot proofs. $\mathcal P$ refuses no request and doesn't count proving steps (`ProvingStep`), which an implemented prover has to do. -/
def HolographicIOP.Provers.compile {P : HolographicIOP} (H : P.Provers)
    {R : Relation} {model constraints request} :
    (P.compile (R := R) model constraints request).Prover :=
  let model' (made : CommitOutput) :=
    P.weights.split made.commitment made.proof
  let safeguard' (made : CommitOutput) :=
    P.safeguard.split made.commitment made.proof
  let message : Option R.Request → List Token × List Token
    | some r => let r := request r; (r.score :: r.prompt, r.output)
    | none => ([0], [])
  let joined (old new : Salts) : Salts
    | (group, index) => (if group < 4 then old else new) (group, index)
  { Model := P.Weights, Constraints := P.Safeguard
    model, constraints, InDomain _ _ := True
    ModelState := H.ModelState, State := H.State
    commitModel _ w := do
      let state ← H.commitModel w (← H.draw)
      pure (model' state.output, state)
    commitConstraints _ state g := do
      let (ρ, salts) ← H.draw
      let state ← H.commitSafeguard g { state with
        tape := H.joinTapes state.tape ρ, salts := joined state.salts salts }
      pure (safeguard' state.outputs.safeguard, state)
    modelOpening
      | ⟨w, ρ, salts, _, _⟩ =>
        (w, (H.modelCommitter w ρ none).randomness, salts)
    constraintsOpening
      | ⟨x, ρ, salts, _, _⟩ =>
        (x.safeguard, (H.safeguardCommitter x ρ none).randomness,
          laterSalts salts)
    renew state := do
      let state ← H.renew state
      let (made, made') := state.outputs
      pure ((model' made, safeguard' made'), state)
    prove p index state batch := do
      let (string, parts) ← H.prove p index state (batch.map message)
      let (made, made') := state.outputs
      pure (((made.copy, made'.copy, string), parts), state) }

end Statements.Surface
