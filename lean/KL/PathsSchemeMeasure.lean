-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsSchemeMeasure.lean: the chance in the game on digests of KL/PathsSchemeAny is measurable. -/
import KL.PathsSchemeAny
noncomputable section
namespace KL.Keyed.Indexed
open FlashProve FlashProve.Compiler VerifiableInference Paths Keyed.Proof.Sound
open CommitAndProve (OracleAlgorithm)
open scoped Classical
theorem Proof.measurable_read {C St Answer β : Type} (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer) (d : _ → DeterministicOracleAlgorithm β) (P : _ → β → Prop) :
    Measurable fun hash => CommitAndProve.prob (stages hash committer prover) {z | P z ((d z).evaluate (endRule.on hash))} := by
  have k := measurable_eventProbability_run (.ofCommitAndProve (committer.withTrace.bind fun c => (prover c.1).bind fun x => (reading endRule (d (c, x))).bind fun b => .pure ((c, x), b))) {y | P y.1 y.2}
  simp only [RandomizedOracleAlgorithm.run_ofCommitAndProve, eventProbability_eq] at k
  convert k using 2
  simp only [stages, CommitAndProve.run_bind, Proof.run_reading, PMF.pure_bind, OracleAlgorithm.run, CommitAndProve.prob, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
/-- **The chance in the game on digests is measurable** in the hash function, so its integral is the mean. -/
theorem wrong_isMeasurable {Mode Tag W S C St Answer : Type} {modes : Modes (Mode × Tag) W S ℕ} (X : Sealing modes) (part e e' Valid IsVerdict) (committer : OracleAlgorithm 256 (C × St)) (prover : C × St → OracleAlgorithm 256 Answer)
    (name : C × St → Commitment × Commitment) (sent : C × St → Answer → _) :
    Measurable fun hash => CommitAndProve.prob (stages hash committer prover) {z | X.Wrong part e e' Valid IsVerdict (endRule.on hash) (name z.1.1) z.1.2 (sent z.1.1 z.2)} := by
  let d (c : Commitment × Commitment) : (Option Bytes × Option Bytes) ⊕ List Token × List Token × X.Proof × List Bytes → DeterministicOracleAlgorithm (Option Unit × Option Unit × Option (List (Option (ℕ × ℕ))))
    | .inl (a, b) => do pure (← (AnyFiles.perhaps modes.model modes.randomString c.1 a).run, ← (AnyFiles.perhaps part modes.randomString c.2 b).run, none)
    | .inr (p, o, π, y) => do pure (none, none, ← (X.all c p o π y).run)
  let P (c : Commitment × Commitment) (log : QueryLog) : (Option Bytes × Option Bytes) ⊕ List Token × List Token × X.Proof × List Bytes → Option Unit × Option Unit × Option (List (Option (ℕ × ℕ))) → Prop
    | .inl (a, b), r => (r.1 = some () ∧ r.2.1 = some ()) ∧ ¬((a.isSome → (e c.1 log).isSome) ∧ (b.isSome → (e' c.2 log).isSome))
    | .inr (p, o, π, _), r => π.2.2.1.safeguardCommitment = c.2 ∧ ∃ found ∈ r.2.2, ¬∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Valid π.1.1 w p o ∧ ∀ v, some (number ((π.2.2.1.client.drop 1).take 4), v) ∈ found → IsVerdict π.1.1 w g p o v
  have same h c log x : X.Wrong part e e' Valid IsVerdict h c log x = P c log x ((d c x).evaluate h) := by
    obtain ⟨_, _⟩ | ⟨_, _, _, _⟩ := x <;> simp only [d, P, evaluate_bind, evaluate_pure] <;> rfl
  simp only [same]
  exact Proof.measurable_read committer prover (fun z => d (name z.1.1) (sent z.1.1 z.2)) fun z => P (name z.1.1) z.1.2 (sent z.1.1 z.2)
end KL.Keyed.Indexed
