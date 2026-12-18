-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Agree
import Proofs.Games.ManyToOne
import Proofs.Steps.SoundSteps

/-! Binding and soundness of the steps, from the games on all files. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open Statements Proofs.Games
variable {ε : ℕ → ℝ≥0∞}

theorem logged_map {α β} (f : α → β) (h : Hash) (a : RandomizedAlgorithm α) :
    (f <$> a).withTrace.run h = (a.withTrace.run h).map fun x => (f x.1, x.2) := by
  induction a with
  | done x => exact (PMF.pure_map (fun x : α × Trace => (f x.1, x.2)) (x, [])).symm
  | query i k ih =>
    show (((_ <$> k (h i)).withTrace.bind _).run h) = ((((k (h i)).withTrace.bind _).run h).map _)
    have b {α β} (a : RandomizedAlgorithm α) (r : α → RandomizedAlgorithm β) : (a.bind r).run h = _ := RandomizedAlgorithm.run_bind h a r
    rw [b, b, ih, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun x => (PMF.pure_map (fun x : α × Trace => (f x.1, x.2)) (x.1, (i, h i) :: x.2)).symm)
  | sample b k ih =>
    show PMF.bind _ (fun d => (_ <$> k d).withTrace.run h) = (PMF.bind _ fun d => (k d).withTrace.run h).map _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)

theorem logged_first {α β} (h : Hash) (a : DeterministicAlgorithm α) : ∃ log, a.toRandomized.withTrace.run h = PMF.pure (a.evaluate h, log) ∧
    ∀ f : α → RandomizedAlgorithm β, (a.toRandomized >>= f).withTrace.run h = ((f (a.evaluate h)).withTrace.run h).map fun x => (x.1, log ++ x.2) := by
  have b {α β} (a : RandomizedAlgorithm α) (r : α → RandomizedAlgorithm β) : (a.bind r).run h = _ := RandomizedAlgorithm.run_bind h a r
  induction a with
  | done x => exact ⟨[], rfl, fun f => (PMF.map_id _).symm⟩
  | query i k ih =>
    obtain ⟨log, u, v⟩ := ih (h i)
    refine ⟨(i, h i) :: log, ?_, fun f => ?_⟩
    · show ((k (h i)).toRandomized.withTrace.bind _).run h = _
      rw [b, u, PMF.pure_bind]; rfl
    · show (((k (h i)).toRandomized >>= f).withTrace.bind _).run h = _
      rw [b, v, PMF.bind_map]; rfl

section
variable {Keys Answer : Type} {index : DeterministicAlgorithm Keys} {check : Commitment × Commitment → Answer → DeterministicAlgorithm Bool} {Wrong : _ → Trace → Answer → Prop}

/-- The implementation's game after an honest first step. -/
theorem fooled_of_after {Y W} (after : KL.AnyFiles.After (X := Y) index.toSrc W ε) (sent : Keys → Answer → Y)
    (le : ∀ h c log o, (check c o).evaluate h = true → Wrong c log o → W (ruledHash h) c log (sent (index.evaluate h) o)) : RarelyFooledAfter index.toRandomized ε check Wrong := by
  intro n n' State committer prover bc bp
  rw [prob_eq]
  open VerifiableInference.RandomizedOracleAlgorithm in
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_)
    (after n n' _ _ _ (fun keys => ((fun x => ((x.1, keys), x.2)) <$> committer keys).toSrc.toCommitAndProve) (fun c => (prover c.2).toSrc.toCommitAndProve)
      (fun keys => (queryBound_toCommitAndProve ..).2 ((RandomizedAlgorithm.queryBound_toSrc ..).2 ((queryBound_map ..).2 (bc keys))))
      (fun c => (queryBound_toCommitAndProve ..).2 ((RandomizedAlgorithm.queryBound_toSrc ..).2 (bp _))) (fun c => c.1.1) fun c => sent c.1.2)
  obtain ⟨log, u, v'⟩ := logged_first (β := ((Commitment × Commitment) × Keys) × State) h index
  open VerifiableInference.RandomizedOracleAlgorithm in
  rw [KL.Keyed.Proof.Sound.stages, ← toCommitAndProve_bind, run_toCommitAndProve_withTrace, ← DeterministicAlgorithm.toSrc_toRandomized, src_bind_eq,
    ← RandomizedAlgorithm.toSrc_bind, RandomizedAlgorithm.run_withTrace_toSrc, v', logged_map]
  simp only [RandomizedAlgorithm.run_bind, u, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.map_bind, PMF.pure_map,
    PMF.bind_map, VerifiableInference.RandomizedOracleAlgorithm.run_toCommitAndProve, RandomizedAlgorithm.run_toSrc]
  refine outer_bind_le _ fun x => outer_bind_le _ fun o => ?_
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split
  · next c => rw [if_pos (by exact le _ _ _ _ c.1 c.2)]
  · exact bot_le
end

variable {P : HolographicProtocol}

/-- The files that commitments, commit proofs and a proof make up. -/
def filesOf (ck : IndexKey × IndexKey) (cm cm' : Commitment × Bytes) (π π' : Bytes) (proof : ProofWithEvidence) : ProofStrings :=
  ⟨⟨cm.2 ++ π, proof.copy, none, ck.1⟩, ⟨cm'.2 ++ π', proof.copy', none, ck.2⟩, cm'.1, proof.batch, proof.client⟩

theorem perhaps_of {Secret Secret'} {S : Encoding Secret} {g} {part : FlashProve.Compiler.Committed ℕ Secret'} {link key K} (m : S.Keyed g part link key K) {h cm π}
    (yes : (S.verify g false P.drawString key cm π).evaluate h = true) :
    FlashProve.Compiler.Check.at (ruledHash h) (KL.Paths.Once.perhaps K part P.randomString cm.1 (some (cm.2 ++ π))) = some () := by
  obtain ⟨r, e, -⟩ := verify_iff.1 yes
  rw [Proofs.Compiler.keyed_first m, P.drawString_eq] at e
  simp only [KL.Paths.Once.perhaps, Option.elim_some, KL.Paths.Once.lone, FlashProve.Compiler.Check.at_bind, FlashProve.Compiler.Check.at_liftM, Option.bind_some, e]
  rfl

end Proofs.Steps
