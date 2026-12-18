-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/LookAlike.lean: two services with one simulator look alike.
-/
import Face.LookAlike
import FaceProof.OnRequest

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace VerifiableInference
open FlashProve.Wrap
variable {I : Interface} {AtBatch AtPart : Type}

theorem distance_via {α : Type} (a b c : Set α → ℝ≥0∞) :
    statisticalDistance a b ≤ statisticalDistance a c + statisticalDistance b c := by
  refine iSup_le fun e => max_le ?_ ?_
  · exact tsub_le_tsub_add_tsub.trans (add_le_add (le_iSup_of_le e (le_max_left _ _)) (le_iSup_of_le e (le_max_right _ _)))
  · exact tsub_le_tsub_add_tsub.trans ((add_comm _ _).trans_le
      (add_le_add (le_iSup_of_le e (le_max_right _ _)) (le_iSup_of_le e (le_max_left _ _))))

theorem ideal_steps_congr (simulator : ServiceSimulator I AtBatch AtPart) (leak leak' : Batch I.Mode → PMF (AtBatch × AtPart)) (k : ℕ)
    {scheduler scheduler' : ServiceView I → Option (Batch I.Mode)}
    (same : ∀ view, (scheduler view).map (fun batch => (batch.mode, batch.corrupted, leak batch)) =
      (scheduler' view).map fun batch => (batch.mode, batch.corrupted, leak' batch)) (adversary : Adversary I) : ∀ n u σ,
    (simulator.world leak k).steps scheduler adversary n u σ = (simulator.world leak' k).steps scheduler' adversary n u σ := by
  induction adversary with
  | stop => exact fun _ _ _ => rfl
  | query x next ih => exact fun n u σ => congrArg (PMF.bind _) (funext fun s => ih _ _ _ _)
  | sample b next ih => exact fun n u σ => congrArg (PMF.bind _) (funext fun s => ih _ _ _ _)
  | askPart i a next ih => exact fun n u σ => congrArg (PMF.bind _) (funext fun s => ih _ _ _ _)
  | nextBatch next ih =>
    intro n u σ
    cases n with
    | zero => rfl
    | succ n =>
      have e := same u
      rw [World.steps, World.steps]
      cases hb : scheduler u <;> cases hb' : scheduler' u <;> rw [hb, hb'] at e
      · cases e
      · cases e
      next b b' =>
        obtain ⟨e1, e2⟩ := Prod.mk.inj (Option.some.inj e)
        obtain ⟨e2, e3⟩ := Prod.mk.inj e2
        have : (simulator.world leak k).batch σ b = (simulator.world leak' k).batch σ b' := by
          dsimp only [ServiceSimulator.world]
          rw [e1, e2, e3]
        exact congrArg₂ PMF.bind this (funext fun s => ih _ _ _ _)

/-- **Two services with one simulator look alike**, within the sum of the errors. -/
theorem ZeroKnowledgeBy.lookAlike {simulator : ServiceSimulator I AtBatch AtPart} {service service' : Service I} {leak leak' limits}
    {error error' : ℝ≥0∞} (h : ZeroKnowledgeBy simulator service leak limits error)
    (h' : ZeroKnowledgeBy simulator service' leak' limits error') : LookAlike service service' leak leak' limits (error + error') := by
  intro run run' ea en same
  have e : (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (simulator.world leak' run'.batchCount).experiment run'.scheduler run'.adversary run'.batchCount := by
    rw [← ea, ← en]
    exact congrArg (PMF.bind _) (funext fun s => ideal_steps_congr simulator leak leak' _ same _ _ _ _)
  exact (distance_via _ _ _).trans (add_le_add (h run).1 (e ▸ (h' run').1))

end VerifiableInference
