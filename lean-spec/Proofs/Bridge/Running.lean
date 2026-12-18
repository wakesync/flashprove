-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Surface.Running
import Statements.Code.Earlier.Twins
import Proofs.Bridge.Base
/-! The page's changes of a prover are those that the proofs use. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
variable {K K₀ P X Y : Type} (Z : StatefulProver K₀ P X Y) (f : K → K₀)
theorem queryBound_pull {a b} (h : Z.QueryBound a b) : (Z.pull f).QueryBound a b := ⟨fun _ => h.1 _, fun _ => h.2 _⟩
theorem queryBound_push {a b} (h : (Z.pull id).QueryBound a b) : Z.QueryBound a b := h
theorem worksAtMost_pull {i a} (h : Z.WorksAtMost i a) : (Z.pull f).WorksAtMost i a := ⟨fun _ => h.1 _, h.2⟩
theorem possibleRuns_pull (hash keys secrets) : (Z.pull f).possibleRuns hash keys secrets = Z.possibleRuns hash (f keys) secrets :=
  Set.ext fun (_, _) => runs_pull.trans ⟨fun ⟨t, k, s, a, v, b, c, d⟩ => ⟨t, k, s, a, v, b, by rw [c, d]⟩, fun ⟨t, k, s, a, v, b, c⟩ => ⟨t, k, s, a, v, b, (Prod.ext_iff.1 c).1.symm, (Prod.ext_iff.1 c).2.symm⟩⟩
theorem runs_exact {Z : StatefulProver K₀ P X Y} {f : K → K₀} {hash keys secrets published steps} (h : (published, steps) ∈ (Z.pull f).possibleRuns hash keys secrets) (t) {k} (le : steps.length ≤ k) :
    ∃ session : Z.Session t k, session.secrets = secrets ∧ ∃ view ∈ ((session.real (f keys)).run hash).support, view.key = published ∧ view.proofs = steps := by
  open Proofs.Extra.Lift in
  have {steps s} (r : (Z.pull f).Reaches hash keys secrets published steps s) : ∀ (T : Proofs.Extra.Lift.Tree X Z.Witness Y Unit) j, j + steps.length = k → T.Fine (Z.Admits secrets) t j (steps.map (·.1)) → ∃ play : Play Z Unit t k, play.secrets = secrets ∧
      (T.seen (plain hash) (fun s x u => (Z.prove (f keys) s x u).run hash) { key := published, proofs := steps } s).support ⊆ (play.real (f keys) hash).support := by
    induction r with
    | start s m => rintro T j rfl b; exact ⟨⟨secrets, fun _ => T, fun _ => b⟩, rfl, fun y c => (PMF.mem_support_bind_iff ..).2 ⟨(published, s), m, c⟩⟩
    | step l s x u π s' _ a m ih =>
      intro T j e b
      obtain ⟨play, e, sub⟩ := ih (.prove x u fun π' => if π' = π then T else .stop ()) (j + 1) (by simp at e; omega) ⟨j.succ_pos, a, fun π' => by
        dsimp only; split; exacts [by simpa using b, trivial]⟩
      exact ⟨play, e, fun y c => sub ((PMF.mem_support_bind_iff ..).2 ⟨(π, s'), m, by simpa using c⟩)⟩
  obtain ⟨s, r⟩ := h
  obtain ⟨play, e, sub⟩ := this r (.stop ()) (k - steps.length) (by omega) trivial
  refine ⟨play.session, e, { key := published, proofs := steps }, ?_, rfl, rfl⟩
  rw [Proofs.Extra.Lift.Play.real_eq]; exact (PMF.mem_support_map_iff ..).2 ⟨((), { key := published, proofs := steps }), sub ((PMF.mem_support_pure_iff ..).2 rfl), rfl⟩
theorem restrictedTo_pull (A) : (Z.pull f).restrictedTo A = (Z.restrictedTo A).pull f := rfl
theorem withSecretSeeds_pull (F idle) : (Z.pull f).withSecretSeeds F idle = (Z.withSecretSeeds F idle).pull f := rfl
theorem mixed_pull {m} (Z : Fin (m + 1) → StatefulProver K₀ P X Y) : Surface.StatefulProver.mixed (fun i => (Z i).pull f) = (StatefulProver.mixed Z).pull f := rfl
theorem aborting_pull (N b) : (Z.pull id).aborting N b = (Z.aborting N b).pull id := by
  unfold Surface.StatefulProver.aborting StatefulProver.aborting StatefulProver.pull; congr 1
  funext keys state _ attempt
  exact bind_congr fun | none => rfl | some (_, _) => rfl
theorem precomputing_pull (N) : (Z.pull f).precomputing N = (Z.precomputing N).pull f := by
  unfold Surface.StatefulProver.precomputing StatefulProver.precomputing StatefulProver.pull; congr 1
  · funext keys ⟨a, b, c⟩ d e; cases e <;> rfl
  · funext a b c e; cases e <;> rfl
theorem testing_pull {Note} (N) (note : _ → _ → _ → DeterministicAlgorithm Note) : (Z.pull f).testing N note = (Z.testing N note).pull f := rfl
theorem disclosingLater_pull {C I C' O} (read : X → Divided C I) (split : Y → Divided C' O) (t) : (Z.pull f).disclosingLater read split t = (Z.disclosingLater read split t).pull f := by
  unfold Surface.StatefulProver.disclosingLater StatefulProver.disclosingLater StatefulProver.pull; congr 1
  funext keys ⟨a, b, c⟩ d e; rcases d with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
theorem disclosingBitsLater_pull {C C'} (read : X → Divided C _) (split : Y → Divided C' _) (t) : (Z.pull f).disclosingBitsLater read split t = (Z.disclosingBitsLater read split t).pull f := by
  unfold Surface.StatefulProver.disclosingBitsLater StatefulProver.disclosingBitsLater; exact disclosingLater_pull ..
theorem openingSlots_pull (Z : StatefulProver K₀ P X StepAnswer) (r d) : (Z.pull f).openingSlots r d = (Z.openingSlots r d).pull f := rfl
end Statements.Bridge
