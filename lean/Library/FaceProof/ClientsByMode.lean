-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ClientsByMode.lean: FaceProof/ClientsFromBits.ZeroKnowledgeBy.drawingSlots where what the simulator draws for itself depends on the batch's mode.
ServiceSimulator.drawing: the simulator is handed less with a batch, draws the rest by a law of the mode and the number of corrupted requests, and answers no ask. SHOWN: ZeroKnowledgeBy.drawing: without asks it does as well as the simulator that is handed
the whole leak, if the leak's drawn part has that law on admitted batches. LIMITS: no ask stands in any run.
After FaceProof/ClientsFromBits.
-/
import FaceProof.ClientsFromBits
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace VerifiableInference
variable {I : Interface}

/-- The simulator that draws a part of what is leaked with a batch itself, by the mode and the number of its requests. -/
def ServiceSimulator.drawing {Now X Later : Type} (simulator : ServiceSimulator I (Now × X) Later) (draw : I.Mode → ℕ → PMF X) : ServiceSimulator I Now Unit :=
  { simulator with
    batch := fun state mode requests leaked => do
      let drawn ← draw mode requests.length
      simulator.batch state mode requests (leaked, drawn)
    part := fun state _ _ _ => pure (none, state) }

/-- Without asks the values leaked at a part are not read, and the simulator may draw a part of the value leaked with a batch itself. -/
theorem ZeroKnowledgeBy.drawing {Now X Later : Type} {simulator : ServiceSimulator I (Now × X) Later} {service : Service I}
    {leak : Batch I.Mode → PMF ((Now × X) × Later)} {limits : Limits I.Mode} {error} (now : Batch I.Mode → Now) (draw : I.Mode → ℕ → PMF X)
    (law : ∀ batch, limits.admits batch.mode (batch.members.map (·.1)) → (leak batch).map (·.1) = (draw batch.mode batch.corrupted.length).map fun x => (now batch, x))
    (h : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (simulator.drawing draw) service (fun batch => PMF.pure (now batch, ())) { limits with parts := 0 } error := by
  intro run
  let wide : Run I limits := ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
  have steps : ∀ (adversary : Adversary I) q k n u (σ : simulator.State) (kept : List Unit) (kept' : List Later), adversary.Bounded q 0 k →
      ((simulator.drawing draw).world (fun batch => PMF.pure (now batch, ())) run.batchCount).steps run.scheduler adversary n u (σ, kept) =
        (simulator.world leak run.batchCount).steps run.scheduler adversary n u (σ, kept') := by
    intro adversary
    induction adversary with
    | stop => exact fun _ _ _ _ _ _ _ _ => rfl
    | query x next ih =>
      intro q k n u σ kept kept' b
      refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
      exact congrArg (PMF.bind _) (funext fun r => ih _ _ _ _ _ _ _ _ (b.2 r.1))
    | sample bound next ih =>
      intro q k n u σ kept kept' b
      exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ _ _ (b d))
    | askPart i a next ih => exact fun _ _ _ _ _ _ _ b => absurd b.1 (lt_irrefl 0)
    | nextBatch next ih =>
      intro q k n u σ kept kept' b
      cases n with
      | zero => rfl
      | succ n =>
        simp only [World.steps]
        cases e : run.scheduler u with
        | none => rfl
        | some batch =>
          let rest (told : Now × X) : PMF (ServiceView I) := (simulator.batch σ batch.mode batch.corrupted told).bind fun made =>
            let shown : Shown I := (batch.mode, made.1, batch.corrupted.zipIdx.map fun member => (member.1, made.2.1 member.2))
            (simulator.world leak run.batchCount).steps run.scheduler (next shown) n { u with batches := u.batches ++ [shown] } (made.2.2, kept')
          have right : ((leak batch).map (·.1)).bind rest = _ := PMF.bind_map _ _ _
          rw [law batch (run.fits u batch e), PMF.bind_map] at right
          refine Eq.trans ?_ (right.trans ?_)
          · refine (PMF.bind_bind _ _ _).trans ((PMF.pure_bind _ _).trans ((PMF.bind_bind _ _ _).trans ((PMF.bind_bind _ _ _).trans ?_)))
            refine congrArg (PMF.bind _) (funext fun π => congrArg (PMF.bind _) (funext fun made => (PMF.pure_bind _ _).trans ?_))
            exact ih _ _ _ _ _ _ _ _ (b _)
          · refine Eq.trans ?_ (PMF.bind_bind _ _ _).symm
            refine congrArg (PMF.bind _) (funext fun told => Eq.trans ?_ (PMF.bind_bind _ _ _).symm)
            refine congrArg (PMF.bind _) (funext fun made => Eq.trans ?_ (PMF.pure_bind _ _).symm)
            exact (ih _ _ _ _ _ _ [] _ (b _)).symm.trans (ih _ _ _ _ _ _ [] _ (b _))
  have e : ((simulator.drawing draw).world (fun batch => PMF.pure (now batch, ())) run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount := by
    refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    exact congrArg (PMF.bind _) (funext fun s => steps _ _ _ _ _ _ _ _ (run.bounded _ _))
  have z := h wide
  dsimp only at z ⊢
  rw [e]
  exact z

end VerifiableInference
