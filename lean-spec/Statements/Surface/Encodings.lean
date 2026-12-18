-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Steps

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Surface

/-! **A check passes.** A check (`Check`) _passes_ at a hash function $H$ if it decides yes under $H$ (`decides`). -/
abbrev _root_.Statements.Check.Passes {α : Type} (check : Check α)
    (hash : Hash) : Prop :=
  (decides check).evaluate hash = true

/-! **The two roles of committed secrets.** A committed secret has one of two _roles_, weights or safeguard. The role gives three role tags (`Verifier.run`): for the evaluation point, for commit proofs and for link proofs. They are $\texttt{sample}$, $\texttt{weights}$, $\texttt{link}$ for weights, and $\texttt{sample2}$, $\texttt{safeguard}$, $\texttt{link2}$ for a safeguard. -/
inductive Role | weights | safeguard
def Role.sampleTag : Role → String
  | weights => "sample"
  | safeguard => "sample2"
def Role.proofTag : Role → (linking : Bool) → String
  | weights, false => "weights"
  | weights, true => "link"
  | safeguard, false => "safeguard"
  | safeguard, true => "link2"

/-! **Encodings: an encoder with two IOPs.** An _encoding_ $S$ of a set $U$ of secrets, in a given role (`Role`), consists of the following. Let $\mathbb B$ be the set of bytes (`Bytes`) and $\Sigma \in (\mathbb B^*)^*$ the random string of the protocol (`HolographicIOP`).

A set $\Omega$ of randomness and an encoder $\operatorname{Enc}_\Sigma : U \times \Omega \to (\mathbb{N} \to \mathbb B^*)$, whose value gives the symbol at each position of an oracle, the _codeword_. The commitment is to the codeword. Batches open a second encoding, the _working copy_, which can be renewed. Each has an oracle format (`OracleFormat`).
An _out-of-domain sample_ $\sigma = \xi \,\|\, \eta$ consists of an _evaluation point_ $\xi \in \mathbb B^{32}$, which the verifier draws, and _claimed evaluations_ $\eta \in \mathbb B^l$ for a given $l \in \mathbb{N}$. For $u \in U$ and $\omega \in \Omega$, the honest evaluations are $\operatorname{ev}_\Sigma(u, \omega, \xi) \in \mathbb B^*$.
Verifiers (`Verifier`) $V_{\mathrm{com}}^a(\Sigma, \xi, \eta, \sigma_I)$ and $V_{\mathrm{link}}^a(\Sigma, \xi, \eta, \xi_I)$ with results in $\mathbb B^*$, for proof attempts $a \in \{1, 2\}$ and strings $\sigma_I, \xi_I \in \mathbb B^*$ from the index of the next row. The _commit IOP_, also called the offline IOP, is meant to show that the codeword encodes a secret. Its result is meant to be an out-of-domain sample that singles out the same secret in the first working copy. The _link IOP_ is meant to give such a sample for a renewed working copy. Both are given the codeword and its sample, and don't read the working copy.
An index $I$ (`PublicIndex`) of the commit IOP, or $\bot$. If $I \ne \bot$, the verifier of the commit IOP is meant to be given the out-of-domain sample of $I$ as $\sigma_I$ and to read the codeword of $I$ (`Encoding.checkProof`). The verifier of the link IOP is given only the evaluation point $\xi_I$ of this sample.
Two strings in $\mathbb B^*$, the _commit-key label_ and the _proof label_. They are hashed with each execution of these IOPs, and the first also with each commitment. -/
structure Encoding (role : Role) (Secret : Type) where
  (word copy : OracleFormat)
  EncodingRandomness : Type
  encode : (string : List Bytes) → Secret →
    EncodingRandomness → (place : ℕ) → Bytes
  answerLength : ℕ
  honestOutOfDomainAnswer : (string : List Bytes) → Secret →
    EncodingRandomness → (point : Bytes) → Bytes
  (offline link : (second : Bool) → (string : List Bytes) →
    (point answer indexSample : Bytes) → Verifier Bytes)
  index : Option PublicIndex
  (label proofLabel : Bytes)

/-! **Encoding provers: the honest side of one encoding.** Let $\mathbb B$ be the set of bytes (`Bytes`) and $\Sigma \in (\mathbb B^*)^*$ the random string of the protocol (`HolographicIOP`). An _encoding prover_ for an encoding $S$ (`Encoding`) with set $\Omega$ of randomness consists of

- the encoder's randomness $\omega \in \Omega$,
- the symbols $\operatorname{wc}_\Sigma : \mathbb{N} \to \mathbb B^*$ of the working copy,
- prover strategies $\mathsf{St}^a(\Sigma, \xi, \xi_I)$ (`Strategy`) for the commit or the link IOP, one for each proof attempt $a \in \{1, 2\}$, evaluation point $\xi$, and evaluation point $\xi_I$ in the out-of-domain sample of the index of $S$. -/
structure Committer {role Secret} (S : Encoding role Secret) where
  randomness : S.EncodingRandomness
  copy : (string : List Bytes) → (place : ℕ) → Bytes
  prover : (second : Bool) → (string : List Bytes) →
    (point indexPoint : Bytes) → Strategy

variable {role : Role} {Secret : Type}

/-! **The evaluation point of a codeword.** In an encoding $S$ (`Encoding`), the _evaluation point_ of a codeword is the hash, with tag $3$ (`tagged`), of a transcript state and $8$ zero bytes. This state extends $32$ zero bytes (`chain`) by the role tag for the evaluation point (`Role`), the root of the codeword's tree and the commit-key label of $S$. -/
def Encoding.point (S : Encoding role Secret) (root : Bytes) :
    DeterministicAlgorithm Bytes := do
  let start ← chain (littleEndian 32 0) role.sampleTag (root ++ S.label)
  hash (tagged 3 (start.state ++ littleEndian 8 0))

/-! **Salted commitments and the derived commitment.** The _salted commitment_ to a codeword commits to the root of the codeword's tree, the evaluation point and the claimed evaluations at it. It is a hash tree whose oracle format (`OracleFormat`) has one symbol, $64$ bytes longer than the claimed evaluations, and the salted leaf rule with tree number $0$.

The commitment _derived_ from a salted commitment is the digest, with tag $7$ (`tagged`), of the commit-key label of the encoding (`Encoding`) and the root of the salted commitment. -/
def Encoding.saltedCommitment (S : Encoding role Secret) : OracleFormat :=
  ⟨1, 64 + S.answerLength, .salted 0⟩
def Encoding.ofSaltedCommitment (S : Encoding role Secret) (root : Bytes) :
    DeterministicAlgorithm Commitment :=
  digestOf (tagged 7 (S.label ++ root))

/-! **The commitment to a secret in an encoding.** Let $S$ be an encoding (`Encoding`) with encoder $\operatorname{Enc}_\Sigma$ and honest evaluations $\operatorname{ev}_\Sigma$ for the random string $\Sigma$ (`HolographicIOP.drawString`). Let $u$ be a secret, and let $\theta = (\omega, T)$ be randomness for the encoder and a table of salts (`Salts`). With hash function $H$, the _commitment_ $\mathsf{Com}_S^H(\Sigma, u; \theta)$ to $u$ is computed as follows.

1. $\mathsf{rt}$ is the root of the tree of $\operatorname{Enc}_\Sigma(u, \omega)$, with salts $T(0, 0, \cdot)$ (`OracleFormat.build`).
2. $\xi$ is the evaluation point for $\mathsf{rt}$ (`Encoding.point`), and $\eta = \operatorname{ev}_\Sigma(u, \omega, \xi)$.
3. The result is the commitment derived from the salted commitment to the concatenation $\mathsf{rt} \| \xi \| \eta$ with salt $T(0, 1, 0)$ (`Encoding.saltedCommitment`). -/
def Encoding.commit (S : Encoding role Secret)
    (string : List Bytes) (secret : Secret)
    (randomness : S.EncodingRandomness × Salts) :
    DeterministicAlgorithm Commitment := do
  let (ρ, salts) := randomness
  let word ← S.word.build (salts ⟨0, 0, ·⟩) (S.encode string secret ρ)
  let point ← S.point word.root
  let salt (_ : ℕ) := salts (0, 1, 0)
  let symbol (_ : ℕ) := word.root ++ point ++
    S.honestOutOfDomainAnswer string secret ρ point
  let committed ← S.saltedCommitment.build salt symbol
  S.ofSaltedCommitment committed.root

/-! **The check of a commit key.** An index key _passes_ for an encoding (`Encoding`) if it passes its check for the encoding's index (`PublicIndex.check`), with the empty list in place of the random string. Without an index, only the empty key passes. -/
def Encoding.checkKey (S : Encoding role Secret) (key : IndexKey) :
    Check Unit :=
  match S.index with
  | some I => I.check [] key
  | none => guard (key = {})

/-! **Header and proof of a proof string.** Let $l$ be the length of claimed evaluations of an encoding (`Encoding`). A commit string or a link proof $\pi$ for a commitment $C$ (`Encoding.checkProof`) is split into the commitment with header $(C, \pi[0{:}98 + l])$ and the proof $\pi[98 + l{:}]$ (parts as in `Bytes`). -/
def Encoding.split (S : Encoding role Secret)
    (C : Commitment) (proofString : Bytes) : (Commitment × Bytes) × Bytes :=
  let length := 98 + S.answerLength
  ((C, proofString.take length), proofString.drop length)

/-! **The check of a commit or link proof.** Let $S$ be an encoding (`Encoding`) and $\Sigma$ a random string (`HolographicIOP.drawString`), and take an index key (`IndexKey`), which isn't checked here. A _commitment with header_ $\hat C = (C, \mathsf{hd})$ is a commitment $C$ (`Commitment`) and a byte string $\mathsf{hd}$. For a commit proof $\pi$, the concatenation $\mathsf{hd} \| \pi$ is a _commit string_, a proof string for an execution of the commit IOP. For a link proof $\pi$, it is a proof string for an execution of the link IOP, and "link proof" also names this whole string. The check parses $\mathsf{hd} \| \pi$ completely (`Reading.whole`), as follows.

1. The proof string begins with a _header_: two flag bytes, the root of a salted commitment in $32$ bytes, the hash of the root of a working copy in $32$ bytes, which only the check of a working-copy string compares with a root (`checkCopy`), and the working copy's out-of-domain sample in $32 + l$ bytes, where $l$ is the length of claimed evaluations of $S$. Both flag bytes are $0$ or $1$. The first is $1$ exactly for a link proof, and the second is $1$ for a second proof attempt.
2. The commitment derived from the salted commitment (`Encoding.saltedCommitment`) is $C$. The salted commitment is opened to the root of the codeword's tree, an evaluation point and claimed evaluations, where the evaluation point is the one computed from this root (`Encoding.point`).
3. The verifier of the commit IOP, given $\Sigma$ and the key's out-of-domain sample, or of the link IOP, given $\Sigma$ and the key's evaluation point, is executed on the rest (`Verifier.run`) for this proof attempt, evaluation point and claimed evaluations. The codeword is oracle $1$. In a commit string the verifier also reads the codeword of the index of $S$, if there is one, under the key's root (`indexOracle`). The transcript state starts from $32$ zero bytes. These are extended (`chain`) by the role tag for the commit or the link proof (`Role`) and by the proof label of $S$, the key tag (`IndexKey.tagBytes`), the commit-key label, the two flag bytes, the root of the salted commitment and the hash of the working copy's root.
4. The verifier's result is the sample from the header, and the header is $\mathsf{hd}$. -/
def Encoding.checkProof (S : Encoding role Secret) (linking : Bool)
    (string : List Bytes) (key : IndexKey) :
    Commitment × Bytes → (proof : Bytes) → Check Unit
  | (C, head), proof => Reading.whole (head ++ proof) do
    let options ← read 2
    let envelopeRoot ← read 32
    let copyHash ← read 32
    let sample ← read (32 + S.answerLength)
    guard (options.all (·.toNat ≤ 1) ∧
      options.head? = some (if linking then 1 else 0) ∧
      (← S.ofSaltedCommitment envelopeRoot) = C)
    let leaf := (← S.saltedCommitment.opening envelopeRoot [0]).flatten
    let (wordRoot, answer) := (leaf.take 32, leaf.drop 64)
    let point := (leaf.drop 32).take 32
    guard ((← S.point wordRoot) = point)
    let second := options.getD 1 0 == 1
    let start ← chain (littleEndian 32 0) (role.proofTag linking)
      (S.proofLabel ++ key.tagBytes ++ S.label ++ options ++ envelopeRoot ++
        copyHash)
    let iop := if linking
      then S.link second string point answer (key.sample.take 32)
      else S.offline second string point answer key.sample
    let index := if linking then none else S.index
    let (result, _) ← iop.run start ((1, S.word, wordRoot) ::
      index.toList.map (indexOracle, ·.format, key.root))
    guard (result = sample ∧
      options ++ envelopeRoot ++ copyHash ++ sample = head)

/-! **The check of a commitment's strings.** Take a random string (`HolographicIOP.drawString`), a commitment $C$ and its strings (`SecretStrings`) in an encoding (`Encoding`). The check passes if the key among the strings passes its check (`Encoding.checkKey`), and the commit string and the link proof, if there is one, split for $C$ (`Encoding.split`), pass their checks under this key (`Encoding.checkProof`). It returns $C$ with the header of the link proof if there is one, and with that of the commit string otherwise. -/
def Encoding.checkCommitment (S : Encoding role Secret)
    (string : List Bytes) (C : Commitment) (own : SecretStrings) :
    Check (Commitment × Bytes) := do
  let check linking proofString := do
    let (cm, proof) := S.split C proofString
    S.checkProof linking string own.key cm proof
    pure cm
  S.checkKey own.key
  let first ← check (linking := false) own.commitString
  own.link.elim (pure first) (check (linking := true))

/-! **The check of a working-copy string.** Let $(C, \mathsf{hd})$ be a commitment with header (`Encoding.checkProof`), with parts of strings as in `Bytes`. A _working-copy string_ passes if it consists of the number $1$ in $4$ bytes followed by the $32$ bytes of the root of the working copy, and the hash of this root with tag $21$ (`tagged`) is $\mathsf{hd}[34{:}66]$. The check returns a _commitment summary_, the root of the working copy and the out-of-domain sample $\mathsf{hd}[66{:}]$. The commitment summary consists of $C$, the hash of $\mathsf{hd}$, and the hash of the working-copy string, both with tag $9$. -/
def checkCopy : Commitment × Bytes → (proofString : Bytes) →
    Check (Bytes × Bytes × Bytes)
  | (C, head), proofString => do
    let root := proofString.drop 4
    guard (proofString.length = 36 ∧ proofString.take 4 = littleEndian 4 1 ∧
      (← hash (tagged 21 root)) = (head.drop 34).take 32)
    pure (digestBytes C ++ (← hash (tagged 9 head)) ++
      (← hash (tagged 9 proofString)), root, head.drop 66)

/-! **The index of a commit IOP.** Let $S$ be an encoding (`Encoding`) and $\mathsf{Ind}_S^H$ its indexer with hash function $H$. If $S$ has an index, $\mathsf{Ind}_S^H$ commits to it (`PublicIndex.commit`), with the empty list in place of the random string. Otherwise it returns the empty committed index. -/
def Encoding.indexer (S : Encoding role Secret) :
    DeterministicAlgorithm CommittedIndex :=
  S.index.elim (pure {}) (·.commit [])

/-! **The commit output of a secret.** The commit output (`CommitOutput`) of a secret by an encoding prover (`Committer`) has the strings that the checks of a commit or link proof and of a working-copy string read, and the values that the latter returns (`Encoding.checkProof`, `checkCopy`). It is computed as follows.

1. The index is committed to (`Encoding.indexer`). The hash trees of the codeword and of the working copy are built. The evaluation point for the codeword's root (`Encoding.point`) and the honest evaluations at it are computed. The root, the evaluation point and the evaluations are put in a salted commitment, from which the commitment is derived.
2. An execution of the commit or link IOP is serialized (`Verifier.write`) after the opening of the salted commitment, in at most two proof attempts (`twoAttempts`). A commit IOP also opens the index.

Two tables of salts $T, T'$ (`Salts`) are given. The codeword has the salts $T(0, 0, \cdot)$ and the salted commitment $T(0, 1, 0)$, as in `Encoding.commit`. The working copy has the salts $T'(1, 1, \cdot)$, and proof attempt $a \in \{1, 2\}$ has $T'(1 + a, \cdot, \cdot)$. -/
def Encoding.commitOutput (S : Encoding role Secret)
    (linking : Bool) (string : List Bytes)
    (secret : Secret) (committer : Committer S)
    (salts fresh : Salts) : DeterministicAlgorithm CommitOutput := do
  let index ← S.indexer
  let symbols := S.encode string secret committer.randomness
  let word ← S.word.build (salts ⟨0, 0, ·⟩) symbols
  let copy ← S.copy.build (fresh ⟨1, 1, ·⟩) (committer.copy string)
  let point ← S.point word.root
  let answer :=
    S.honestOutOfDomainAnswer string secret committer.randomness point
  let salt (_ : ℕ) := salts (0, 1, 0)
  let symbol (_ : ℕ) := word.root ++ point ++ answer
  let committed ← S.saltedCommitment.build salt symbol
  let commitment ← S.ofSaltedCommitment committed.root
  let copyHash ← hash (tagged 21 copy.root)
  let head (second : Bool) : Bytes :=
    [if linking then 1 else 0, if second then 1 else 0] ++
      committed.root ++ copyHash
  let indexPoint := index.key.sample.take 32
  let iop second := if linking
    then S.link second string point answer indexPoint
    else S.offline second string point answer index.key.sample
  let attempt (second : Bool) := do
    (iop second).write (fresh ⟨2 + second.toNat, ·⟩)
      (committer.prover second string point indexPoint) 0
      (← chain (littleEndian 32 0) (role.proofTag linking)
        (S.proofLabel ++ index.key.tagBytes ++ S.label ++ head second))
      ((1, symbols, word) :: if linking then [] else index.sent)
      (committed.opening [0])
  let (second, proofString, result) ← twoAttempts attempt
  let sample := result.getD []
  let copyString := littleEndian 4 1 ++ copy.root
  pure ⟨commitment, head second ++ sample ++ proofString, copyString,
    digestBytes commitment ++
      (← hash (tagged 9 (head second ++ sample))) ++
      (← hash (tagged 9 copyString)),
    sample, (committer.copy string, copy), index.key⟩

end Statements.Surface
