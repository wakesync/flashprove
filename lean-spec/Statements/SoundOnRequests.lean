-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import Statements.Compiler
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Adaptive adversaries.** An _adaptive adversary_ is a tree of moves. It stops, queries the hash function, draws a number uniformly from $0, \dots, n$, or sends a _submission_, to which it gets a _response_. Unless it stops, it goes on with the digest, the number or the response. -/
inductive AdaptiveAdversary (Message Reply : Type) : Type
  | stop
  | query (input : BitString)
      (next : Digest → AdaptiveAdversary Message Reply)
  | sample (n : ℕ)
      (next : Fin (n + 1) → AdaptiveAdversary Message Reply)
  | send (message : Message)
      (next : Reply → AdaptiveAdversary Message Reply)

/-! **Bounds on an adaptive adversary.** It _makes at most $n$ hash queries and sends at most $k$ submissions_ if it does so on every path. -/
def AdaptiveAdversary.Bound {Message Reply : Type} :
    AdaptiveAdversary Message Reply → (n k : ℕ) → Prop
  | .stop, _, _ => True
  | .query _ next, n, k => 0 < n ∧ ∀ x, (next x).Bound (n - 1) k
  | .sample _ next, n, k => ∀ x, (next x).Bound n k
  | .send _ next, n, k => 0 < k ∧ ∀ x, (next x).Bound n (k - 1)

/-! **The execution of an adaptive adversary.** Its _execution_ against an algorithm that computes the responses returns the list of its submissions with their responses. -/
def AdaptiveAdversary.run {Message Reply : Type}
    (replyTo : Message → DeterministicAlgorithm Reply) :
    AdaptiveAdversary Message Reply →
      RandomizedAlgorithm (List (Message × Reply))
  | .stop => .done []
  | .query input next => .query input fun x => (next x).run replyTo
  | .sample n next => .sample n fun x => (next x).run replyTo
  | .send message next => do
      let reply ← (replyTo message).toRandomized
      pure ((message, reply) :: (← (next reply).run replyTo))

/-! **The soundness error for many proofs.** The _soundness error for $k$ proofs_ at $n$ hash queries by a cheating prover is
$$\varepsilon(n, k) = \frac{n}{2^{128}} + \frac{47 k}{2^{125}} + \frac{16 (m + 1)(m + 2)}{2^{256}} + \frac{1}{2^{250}} + \frac{3}{5 \cdot 2^{125}}, \qquad m = n + 2^{49} k.$$
Informally, the sum is about $n / 2^{128} + k / 2^{119}$ for $n \le 2^{120}$ and $k \le 2^{28}$. -/
def soundnessErrorForMany (n k : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := n + 2 ^ 49 * k
  n / 2 ^ 128 + 47 * k / 2 ^ 125 +
    16 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125

/-! **Binding with an extractor.** Let a commitment be computed from a secret and randomness. It is _binding with_ an extractor $\mathcal E$ and error $\varepsilon$ if the following holds.
Let $\mathcal C$ be a committer that makes at most $n$ hash queries and returns a commitment $C$ and a state. Let $\mathcal O$ be an opener that gets this state, makes at most $n'$ hash queries and returns a secret and randomness.
First $\mathcal C$ runs, with query log $Q$. Then $\mathcal O$ runs, and then the commitment to its secret with its randomness is computed.
With probability at most $\varepsilon(n + n')$, this commitment is $C$, and $\mathcal E(C, Q)$ is not the secret. -/
def BindsWith {Secret Randomness : Type}
    (commit : Secret → Randomness → DeterministicAlgorithm Commitment)
    (extractor : Commitment → Trace → Option Secret)
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries openerQueries : ℕ) (State : Type)
    (committer : RandomizedAlgorithm (Commitment × State))
    (opener : State → RandomizedAlgorithm (Secret × Randomness)),
    committer.QueryBound committerQueries →
    (∀ state, (opener state).QueryBound openerQueries) →
    Prob (do
        let ((commitment, state), trace) ← committer.withTrace
        let (secret, randomness) ← opener state
        let recomputed ← (commit secret randomness).toRandomized
        pure (extractor commitment trace, commitment, secret,
          recomputed))
      {(extracted, commitment, secret, recomputed) |
        recomputed = commitment ∧ extracted ≠ some secret}
      ≤ ε (committerQueries + openerQueries)

/-! **The binding error for a fixed protocol.** The _binding error_ at $n$ hash queries is $8 (m + 1)(m + 2) / 2^{256} + 1 / 2^{250}$, where $m = n + 2^{49}$. -/
def fixedBindingError (n : ℕ) : ℝ≥0∞ :=
  let m : ℝ≥0∞ := (n + 2 ^ 49 : ℕ)
  8 * (m + 1) * (m + 2) / 2 ^ 256 + 1 / 2 ^ 250

/-! **The decision of a check.** A check (`Check`) _decides_ yes if it passes under the proof-of-work fallback (`workFallback`). -/
def decides {α : Type} (check : Check α) : DeterministicAlgorithm Bool :=
  DeterministicAlgorithm.underOverride workFallback do
    pure (← check.run).isSome

/-! **Requests to prove.** A _request to prove_ consists of the following.

- A prompt, which begins with seed and temperature (`request`), and an output.
- The _score_ under the decoding rule, which says how close the output is to the model's.
- A number that holds the revealed _safeguard bits_.

The score and the safeguard bits are what the constraints reveal. -/
structure ProofRequest where
  (prompt output : List Token)
  (score bits : ℕ)

/-! **The opening of a slot.** Safeguard bits are read from the values that the check of a batch string returns at a batch layout (`HolographicProtocol.checkBatchString`) and from a further proof string, the _opening_ of a slot.
1. The opening is parsed completely. It gives a slot in $4$ bytes, two commitments of the slot in $64$ bytes, a salt of $32$ bytes, and a safeguard-bit mask.
2. The _safeguard-bits commitment_ is the hash, with tag $24$ (`tagged`), of the salt and the safeguard-bit mask. The hash with tag $22$ of the two commitments and the safeguard-bits commitment is at the position of this slot under the root of the tree of slots (`checkPaths`).
3. The safeguard bits are read off the slot with the safeguard-bit mask, and the check rejects if nothing is read.

The check returns the slot and the safeguard bits. -/
def HolographicProtocol.readOpening (P : HolographicProtocol)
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

/-! **The check of a slot.** The check takes a batch layout, the values that the check of a batch string returns, a request, the client string and an opening.
1. The batch layout allows the prompt with the score in front (`HolographicProtocol`).
2. The client string passes its check, with the score in front of the prompt (`HolographicProtocol.checkSlotString`).
3. The opening gives the client's slot (`slotNumber`) and the request's safeguard bits (`HolographicProtocol.readOpening`). -/
def HolographicProtocol.checkSlot (P : HolographicProtocol)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (result : P.BatchResult) (r : ProofRequest) (slotString opening : Bytes) :
    Check Unit := do
  guard (P.Allows p (r.score :: r.prompt))
  P.checkSlotString p slotsRoot second result (r.score :: r.prompt)
    r.output slotString
  let opened ← P.readOpening p slotsRoot second result opening
  guard (opened = (slotNumber slotString, r.bits))

/-! **The full request check.** Given the digests of both commitments, the _full request check_ consists of the checks of keys, commit proofs, link proofs and the batch (`HolographicProtocol.checkBatch`), and then that of the slot (`HolographicProtocol.checkSlot`). The proof has to name the second digest. -/
def HolographicProtocol.checkAll (P : HolographicProtocol)
    (C C' : Commitment) (r : ProofRequest) (proof : P.Proof)
    (opening : Bytes) : Check Unit := do
  let (p, key, proofStrings) := proof
  guard (proofStrings.safeguardCommitment = C')
  let (slotsRoot, second, result, _) ←
    P.checkBatch p key (C, C') proofStrings
  P.checkSlot p slotsRoot second result r proofStrings.slotString opening

/-! **Requests by slot.** A _request by slot_ has no prompt and no output. It consists of a slot in a batch, safeguard bits, and an opening. -/
structure SlotRequest where
  (slot bits : ℕ)
  opening : Bytes

/-! **The check without prompt and output.** Given the digests of both commitments, the _check without prompt and output_ checks keys, commit proofs, link proofs and the batch (`HolographicProtocol.checkBatch`). It also checks that the opening gives the slot and the safeguard bits (`HolographicProtocol.readOpening`). It doesn't read the client string. -/
def HolographicProtocol.checkWithoutMessages (P : HolographicProtocol)
    (C C' : Commitment) (b : SlotRequest) (proof : P.Proof) :
    Check Unit := do
  let (slotsRoot, second, result, _) ←
    P.checkBatch proof.layout proof.key (C, C') proof.strings
  let opened ← P.readOpening proof.layout slotsRoot second result b.opening
  guard (opened = (b.slot, b.bits))

end Statements
