-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/AdaptiveEach.lean: a prover that sees each decision, against a client that checks each proof at several variants of its prompt
(in a score mode, one for each class that it tries). The twin of Face/AdaptiveProver for SoundAtEachWith (Face/Score).
-/
import Face.AdaptiveProver

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- A prover that interacts with the hash function and with a client that checks each proof at several variants of its prompt. At each
step it stops, or queries the hash function, or samples a number uniformly from 0, …, `bound`, or sends a prompt, output tokens and a
proof, and continues with the decisions at all variants, in order. -/
inductive AdaptiveProverEach (Proof : Type) : Type
  | stop : AdaptiveProverEach Proof
  | query (input : BitString) (next : Digest → AdaptiveProverEach Proof) : AdaptiveProverEach Proof
  | sample (bound : ℕ) (next : Fin (bound + 1) → AdaptiveProverEach Proof) : AdaptiveProverEach Proof
  | send (prompt output : List Token) (proof : Proof) (next : List Bool → AdaptiveProverEach Proof) : AdaptiveProverEach Proof

/-- No branch of the prover holds more than `queries` hash calls, or more than `proofs` proofs that it sends (a proof counts
once, whatever the number of its variants). -/
def AdaptiveProverEach.Bound {Proof : Type} : AdaptiveProverEach Proof → (queries proofs : ℕ) → Prop
  | .stop, _, _ => True
  | .query _ _, 0, _ => False
  | .query _ next, queries + 1, proofs => ∀ answer, (next answer).Bound queries proofs
  | .sample _ next, queries, proofs => ∀ draw, (next draw).Bound queries proofs
  | .send _ _ _ _, _, 0 => False
  | .send _ _ _ next, queries, proofs + 1 => ∀ decisions, (next decisions).Bound queries proofs

/-- The interaction under one commitment with a client that runs the verifier on each proof at every variant of its prompt, in order.
The result lists, for each proof and each variant in order, the variant, the output tokens and the decision. -/
def ArgumentSystem.interactEach (system : ArgumentSystem) (variants : List Token → List (List Token)) (commitment : Commitment) :
    AdaptiveProverEach system.Proof → RandomizedOracleAlgorithm (List (List Token × List Token × Bool))
  | .stop => .done []
  | .query input next => .query input fun answer => system.interactEach variants commitment (next answer)
  | .sample bound next => .sample bound fun draw => system.interactEach variants commitment (next draw)
  | .send prompt output proof next =>
      (system.verifyEach commitment ((variants prompt).map (·, output, proof))).bind fun checked =>
        (system.interactEach variants commitment (next (checked.map (·.2.2)))).bind fun others =>
          .done (((variants prompt).zip (checked.map (·.2.2))).map (fun entry => (entry.1, output, entry.2)) ++ others)

/-- `SoundAtEachWith` for many proofs and a prover that sees each decision, with each proof checked at every
variant of its prompt. The prover wins if, at some proof and some variant, the verifier accepts and the claim fails at the extracted weights (or none are extracted) for
that variant and the output. After each proof it sees the decision at every variant (so, in a score mode, the class that a trying client
prints), not the verifier's queries or a reason for a rejection. The verifier's queries are not counted in `proverQueries`. The committer,
which passes its state to the prover, sees no decision. -/
def SoundAdaptiveAtEachWith (system : ArgumentSystem) (extractor : Commitment → QueryLog → Option system.Weights)
    (claim : system.Weights → List Token → List Token → Prop) (variants : List Token → List (List Token)) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (committerQueries proverQueries proofCount : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm (Commitment × State)),
    committer.QueryBound committerQueries →
    ∀ prover : State → AdaptiveProverEach system.Proof,
      (∀ state, (prover state).Bound proverQueries proofCount) →
      Prob (do
          let ((commitment, state), queryLog) ← committer.withQueryLog
          let checked ← system.interactEach variants commitment (prover state)
          pure (extractor commitment queryLog, checked))
        {(extracted, checked) |
          ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ claim weights prompt output}
        ≤ ε (committerQueries + proverQueries) proofCount

end VerifiableInference
