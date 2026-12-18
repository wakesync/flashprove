-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/OnRequest.lean: general lemmas on services: zero knowledge passes to a service that shows a function of what another shows.
-/
import FaceProof.OnRequestReplay

set_option autoImplicit false
open scoped ENNReal
noncomputable section

namespace VerifiableInference
open FlashProve.Wrap
variable {I : Interface} {AtBatch AtPart : Type}

theorem Adversary.Bounded.mono {adversary : Adversary I} : ∀ {q p k q' p' : ℕ}, adversary.Bounded q p k → q ≤ q' → p ≤ p' →
    adversary.Bounded q' p' k := by
  induction adversary with
  | stop => exact fun _ _ _ => trivial
  | query x next ih => exact fun h hq hp => ⟨h.1.trans_le hq, fun d => ih d (h.2 d) (Nat.sub_le_sub_right hq 1) hp⟩
  | sample b next ih => exact fun h hq hp d => ih d (h d) hq hp
  | nextBatch next ih => exact fun h hq hp d => ih d (h d) hq hp
  | askPart i a next ih => exact fun h hq hp => ⟨h.1.trans_le hp, h.2.1, fun d => ih d (h.2.2 d) hq (Nat.sub_le_sub_right hp 1)⟩

section dress
variable {J : Interface} {D : Dress I J} {limits : Limits I.Mode}

theorem Dress.real {full : Service I} {cut : Service J} {hash : Hash} (S : D.Shows (full.world.at hash) (cut.world.at hash))
    (r : Run J (limits.on D.mode)) : (cut.world.experiment r.scheduler r.adversary r.batchCount).run hash =
      ((full.world.experiment (D.run r).scheduler (D.run r).adversary (D.run r).batchCount).run hash).map
        (D.back r.scheduler r.adversary) := by
  rw [World.experiment_at, World.experiment_at]
  exact S.experiment r

/-- Zero knowledge passes to a service that shows a function of what another shows. -/
theorem ZeroKnowledgeBy.dress {Now Later : Type} {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I} {leak error}
    (h : ZeroKnowledgeBy simulator service leak limits error) {simulator' : ServiceSimulator J Now Later} {service' : Service J} {leak'}
    (log : ∀ u v, D.Rel u v → v.queryLog = u.queryLog) (real : ∀ hash, D.Shows (service.world.at hash) (service'.world.at hash))
    (ideal : ∀ n, D.Shows (simulator.world leak n) (simulator'.world leak' n)) :
    ZeroKnowledgeBy simulator' service' leak' (limits.on D.mode) error := by
  intro r
  obtain ⟨near, consistent⟩ := h (D.run r)
  have e1 := fun hash => Dress.real (real hash) r
  have e2 := (ideal r.batchCount).experiment r
  have e3 : D.back r.scheduler r.adversary ⁻¹' {view | ¬ view.queryLog.Consistent} = {view | ¬ view.queryLog.Consistent} := by
    ext u
    show ¬ (D.back r.scheduler r.adversary u).queryLog.Consistent ↔ _
    rw [log _ _ (D.rel_back _ _ u)]
    rfl
  simp only [e2, statisticalDistance, Prob, e1, eventProbability, PMF.toOuterMeasure_map_apply, e3] at near consistent ⊢
  exact ⟨iSup_le fun event => (le_iSup_of_le (D.back r.scheduler r.adversary ⁻¹' event) le_rfl).trans near, consistent⟩

end dress

end VerifiableInference
