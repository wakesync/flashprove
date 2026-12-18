-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/AdaptiveVerdictsGame.lean: lemmas on the parties of Face/AdaptiveVerdicts. A party queries, samples and sends, and each sending is answered by one honest program, whose result
the party sees. Here: bounds on a party, the party behind a map, and the move to other answers with the same values.
-/
import Face.AdaptiveVerdicts
import FaceProof.AdaptiveGame
import HashCoreProof.Sh.PrintedSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open VerifiableInference MeasureTheory

namespace VerifiableInference.AdaptiveParty
variable {X R : Type}

theorem bound_sample {b : ℕ} {next : Fin (b + 1) → AdaptiveParty X R} {q n : ℕ} :
    (AdaptiveParty.sample b next).Bound q n ↔ ∀ d, (next d).Bound q n := by
  cases q <;> cases n <;> rfl

theorem bound_query {x : BitString} {next : Digest → AdaptiveParty X R} {q n : ℕ} :
    (AdaptiveParty.query x next).Bound q n ↔ ∃ q', q = q' + 1 ∧ ∀ d, (next d).Bound q' n := by
  cases q with
  | zero => exact ⟨fun h => by cases n <;> exact h.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | succ q => exact ⟨fun h => ⟨q, rfl, by cases n <;> exact h⟩, fun ⟨_, e, h⟩ => by cases e; cases n <;> exact h⟩

theorem bound_send {x : X} {next : R → AdaptiveParty X R} {q n : ℕ} :
    (AdaptiveParty.send x next).Bound q n ↔ ∃ n', n = n' + 1 ∧ ∀ d, (next d).Bound q n' := by
  cases n with
  | zero => exact ⟨fun h => by cases q <;> exact h.elim, fun ⟨_, e, _⟩ => nomatch e⟩
  | succ n => exact ⟨fun h => ⟨n, rfl, by cases q <;> exact h⟩, fun ⟨_, e, h⟩ => by cases e; cases q <;> exact h⟩

theorem bound_stop {q n : ℕ} : (AdaptiveParty.stop : AdaptiveParty X R).Bound q n := by
  cases q <;> cases n <;> trivial

/-- The same party behind a map of what it sends and of what it is shown. -/
def map {X' R' : Type} (f : X → X') (g : X → R' → R) : AdaptiveParty X R → AdaptiveParty X' R'
  | .stop => .stop
  | .query x next => .query x fun d => map f g (next d)
  | .sample b next => .sample b fun d => map f g (next d)
  | .send x next => .send (f x) fun r => map f g (next (g x r))

theorem Bound.map {X' R' : Type} (f : X → X') (g : X → R' → R) :
    ∀ {a : AdaptiveParty X R} {q n : ℕ}, a.Bound q n → (a.map f g).Bound q n
  | .stop, _, _, _ => bound_stop
  | .query _ _, _, _, h => let ⟨q', e, h⟩ := bound_query.1 h; bound_query.2 ⟨q', e, fun d => Bound.map f g (h d)⟩
  | .sample _ _, _, _, h => bound_sample.2 fun d => Bound.map f g (bound_sample.1 h d)
  | .send _ _, _, _, h => let ⟨n', e, h⟩ := bound_send.1 h; bound_send.2 ⟨n', e, fun d => Bound.map f g (h _)⟩

/-- **Other answers with the same values.** -/
theorem interact_move {X' R' : Type} (f : X → X') (g : X → R' → R) (h : Hash) (answer : X → DeterministicOracleAlgorithm R)
    (answer' : X' → DeterministicOracleAlgorithm R') (same : ∀ x, (answer x).evaluate h = g x ((answer' (f x)).evaluate h)) :
    ∀ (a : AdaptiveParty X R) (E : Set (List (X × R))) (E' : Set (List (X' × R'))),
      (∀ r : List X, (r.map fun x => (x, (answer x).evaluate h)) ∈ E → (r.map fun x => (f x, (answer' (f x)).evaluate h)) ∈ E') →
      eventProbability ((a.interact answer).run h) E ≤ eventProbability (((a.map f g).interact answer').run h) E'
  | .stop, _, _, imp => ManyProofsKit.ep_pure_le (imp [])
  | .query x next, E, E', imp => interact_move f g h answer answer' same (next (h x)) E E' imp
  | .sample _ next, E, E', imp => ManyProofsKit.ep_bind_le fun d => interact_move f g h answer answer' same (next d) E E' imp
  | .send x next, E, E', imp => by
    show eventProbability (((answer x).asExperimentStep.bind fun s => ((next s).interact answer).bind fun r => .done ((x, s) :: r)).run h) E ≤
      eventProbability (((answer' (f x)).asExperimentStep.bind fun s =>
        (((next (g x s)).map f g).interact answer').bind fun r => .done ((f x, s) :: r)).run h) E'
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_bind (a := (answer' (f x)).asExperimentStep),
      ManyProofsKit.run_step, PMF.pure_bind, ← same, ep_map, ep_map]
    exact interact_move f g h answer answer' same _ _ _ fun r m => imp (x :: r) m

end VerifiableInference.AdaptiveParty

namespace HashCore.Sh.Game
open HashCore HashCore.Game VerifiableInference.AdaptiveParty

/-- With nothing sent the list is empty. -/
theorem party_none {X R : Type} {answer : X → DeterministicOracleAlgorithm R} {h : Hash} :
    ∀ {a : AdaptiveParty X R} {q xs r ys}, a.Bound q 0 → Reach h (a.interact answer) xs r ys → r = []
  | .stop, _, _, _, _, _, e => e.1
  | .query x _, _, _, _, _, b, e => let ⟨_, _, b⟩ := bound_query.1 b; party_none (b (h x)) e
  | .sample _ _, _, _, _, _, b, ⟨i, e⟩ => party_none (bound_sample.1 b i) e
  | .send _ _, _, _, _, _, b, _ => let ⟨_, e, _⟩ := bound_send.1 b; nomatch e

end HashCore.Sh.Game
