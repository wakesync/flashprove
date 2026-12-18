-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/DrawnServiceKit.lean: a general tool on services: worlds with related steps have equal views.
-/
import Face.Extended
import FaceProof.OnRequest
import HashCoreProof.ZK.Lift
import HashCore.Grade.Tag
import VerifiableInference.ManyProofs

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference.Drawn
open ManyProofsKit
variable {I : Interface}

/-! ## Related steps -/

structure Alike (A B : World PMF I) (R : A.State → B.State → Prop) (ok : Batch I.Mode → Prop) : Prop where
  start : ∀ (F : _ → PMF (ServiceView I)) G, (∀ c p a b, R a b → F (c, p, a) = G (c, p, b)) → A.start.bind F = B.start.bind G
  draw : ∀ n, A.draw n = B.draw n
  query : ∀ a b x (F : _ → PMF (ServiceView I)) G, R a b → (∀ d a b, R a b → F (d, a) = G (d, b)) → (A.query a x).bind F = (B.query b x).bind G
  batch : ∀ a b batch (F : _ → PMF (ServiceView I)) G, ok batch → R a b → (∀ s a b, R a b → F (s, a) = G (s, b)) →
    (A.batch a batch).bind F = (B.batch b batch).bind G
  part : ∀ a b i ask (F : _ → PMF (ServiceView I)) G, R a b → (∀ s a b, R a b → F (s, a) = G (s, b)) → (A.part a i ask).bind F = (B.part b i ask).bind G

theorem Alike.steps {A B : World PMF I} {R ok} (h : Alike A B R ok) {scheduler : ServiceView I → Option (Batch I.Mode)}
    (fits : ∀ v, ∀ b ∈ scheduler v, ok b) (adversary : Adversary I) :
    ∀ n v a b, R a b → A.steps scheduler adversary n v a = B.steps scheduler adversary n v b := by
  induction adversary with
  | stop => exact fun _ _ _ _ _ => rfl
  | query x next ih => exact fun n v a b r => h.query a b x _ _ r fun d a b r => ih d n _ a b r
  | sample k next ih =>
    intro n v a b r
    show (A.draw k).bind _ = (B.draw k).bind _
    rw [h.draw]
    exact congrArg _ (funext fun d => ih d n _ a b r)
  | askPart i ask next ih => exact fun n v a b r => h.part a b i ask _ _ r fun s a b r => ih s n _ a b r
  | nextBatch next ih =>
    intro n v a b r
    cases n with
    | zero => rfl
    | succ n =>
      rw [World.steps, World.steps]
      cases e : scheduler v with
      | none => rfl
      | some batch => exact h.batch a b batch _ _ (fits v batch e) r fun s a b r => ih s n _ a b r

theorem near_of_alike {A B : World RandomizedOracleAlgorithm I} {limits : Limits I.Mode}
    (h : ∀ hash, ∃ R, Alike (A.at hash) (B.at hash) R fun batch => limits.admits batch.mode (batch.members.map (·.1))) (error : ℝ≥0∞) :
    A.Near B limits error := fun run => by
  have e : Prob (A.experiment run.scheduler run.adversary run.batchCount) = Prob (B.experiment run.scheduler run.adversary run.batchCount) := by
    funext event
    simp only [Prob]
    congr 1
    funext hash
    obtain ⟨R, h⟩ := h hash
    rw [World.experiment_at, World.experiment_at]
    exact congrArg (eventProbability · event) (h.start _ _ fun c p a b r => h.steps run.fits _ _ _ a b r)
  rw [e]
  simp [statisticalDistance]

/-! ## The hop from seeds -/

variable {ν K : Type} {α γ : Type}

theorem bind_congr_support {β : Type} {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases z : p a = 0
  · simp [z]
  · rw [h a z]

end VerifiableInference.Drawn
