-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RecastAlongside.lean: further files of the start, written anew. -/
import KL.JointIds
import KL.RecastAll
noncomputable section
namespace VerifiableInference.Recast
open FlashProve.Compiler
variable {I : Interface} {M P F Y : Type} (R : Recast I M P F) (more : Y → DeterministicOracleAlgorithm Y)
/-- Further files of the start are written anew too. -/
def alongside : Recast (I.also Y) M (P × Y) F :=
  ⟨R.Known × Y, fun c p => do pure (← R.start c p.1, ← more p.2), fun p k => (R.shows p.1 k.1, k.2), fun k => R.mode k.1, R.back, fun k => R.back_mode k.1, fun k => R.file k.1, R.part⟩
theorem alongside_start (h : Hash) (c p) : ((R.alongside more).start c p).evaluate h = ((R.start c p.1).evaluate h, (more p.2).evaluate h) := by simp only [alongside, evaluate_bind, evaluate_pure]
theorem view_alongside (h : Hash) (u : ServiceView (I.also Y)) : (R.alongside more).view h u = { R.view h u.without with published := ((R.view h u.without).published, (more u.published.2).evaluate h) } := by
  simp only [view, alongside_start]; rfl
variable {R more} in
theorem Asks.alongside {a b c} (k : R.Asks a b) (few : ∀ y, (more y).asExperimentStep.QueryBound c) : (R.alongside more).Asks (a + c) b :=
  ⟨fun x p => Ride.qb_bind (q := c) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) (more p.2) _ (few _)) (R.start x p.1) _ (k.1 ..), fun y => k.2 y.1⟩
end VerifiableInference.Recast
