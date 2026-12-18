-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveGame.lean: checks in one game when the prover sees each decision: the move to another system.
-/
import Face.AdaptiveProver
import HashCoreProof.Sh.Played
import VerifiableInference.ManyProofs

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory

namespace VerifiableInference.AdaptiveProver
variable {P : Type}

/-- The same prover at mapped prompts and proofs. -/
def map {P' : Type} (f : List Token → List Token) (g : P → P') : AdaptiveProver P → AdaptiveProver P'
  | .stop => .stop
  | .query x next => .query x fun d => map f g (next d)
  | .sample b next => .sample b fun d => map f g (next d)
  | .send p o π next => .send (f p) o (g π) fun d => map f g (next d)

end VerifiableInference.AdaptiveProver

namespace VerifiableInference
open AdaptiveProver

theorem ep_map {α β : Type} (h : Hash) (a : RandomizedOracleAlgorithm α) (f : α → β) (E : Set β) :
    eventProbability ((a.bind fun x => .done (f x)).run h) E = eventProbability (a.run h) (f ⁻¹' E) := by
  rw [ManyProofsKit.run_bind]
  exact PMF.toOuterMeasure_map_apply f (a.run h) E

theorem interact_move {A B : ArgumentSystem} (prompt : List Token → List Token) (proof : B.Proof → A.Proof) (h : Hash) (c : Commitment)
    (same : ∀ p o π, (B.verify c p o π).evaluate h = (A.verify c (prompt p) o (proof π)).evaluate h) :
    ∀ (a : AdaptiveProver B.Proof) (E E' : Set (List (List Token × List Token × Bool))),
      (∀ r, (∀ e ∈ r, ∃ π, (B.verify c e.1 e.2.1 π).evaluate h = e.2.2) → r ∈ E → r.map (fun e => (prompt e.1, e.2)) ∈ E') →
      eventProbability ((B.interact c a).run h) E ≤ eventProbability ((A.interact c (a.map prompt proof)).run h) E'
  | .stop, _, _, imp => ManyProofsKit.ep_pure_le (imp [] fun _ m => nomatch m)
  | .query x next, E, E', imp => interact_move prompt proof h c same (next (h x)) E E' imp
  | .sample _ next, E, E', imp => ManyProofsKit.ep_bind_le fun d => interact_move prompt proof h c same (next d) E E' imp
  | .send p o π next, E, E', imp => by
    show eventProbability (((B.verify c p o π).asExperimentStep.bind fun a => (B.interact c (next a)).bind fun r => .done ((p, o, a) :: r)).run h) E ≤
      eventProbability (((A.verify c (prompt p) o (proof π)).asExperimentStep.bind fun a =>
        (A.interact c ((next a).map prompt proof)).bind fun r => .done ((prompt p, o, a) :: r)).run h) E'
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_bind (a := (A.verify ..).asExperimentStep),
      ManyProofsKit.run_step, PMF.pure_bind, ← same, ep_map, ep_map]
    refine interact_move prompt proof h c same _ _ _ fun r all m => imp (_ :: r) (fun e q => ?_) m
    rcases List.mem_cons.1 q with rfl | q
    exacts [⟨π, rfl⟩, all e q]

end VerifiableInference

namespace HashCore.Sh.Game
open HashCore HashCore.Game VerifiableInference.AdaptiveProver

theorem prob_zero {α : Type} {a : Alg α} {E : Set α} (no : ∀ h r ys, Reach h a [] r ys → r ∉ E) : Prob a E = 0 := by
  unfold Prob
  refine (lintegral_congr fun h => ?_).trans lintegral_zero
  rw [prob_run h E a []]
  exact le_antisymm ((ex_mono a [] fun r ys e => (if_neg (no h r ys e)).le).trans (ex_const h 0 a []).le) bot_le

end HashCore.Sh.Game
