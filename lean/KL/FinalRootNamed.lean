-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootNamed.lean: statement 3 by name under a root, for a setup, rooms and files that the prover picks; the rule for a setup and for rooms. -/
import KL.FinalRootAny
import KL.RootNames
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.ByName FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
/-- The experiment of RepliesAfter. The prover wins if the twin passes and some record passes on accepted scores, and isn't near under weights of the told rows. -/
def RuleSoundUnderRoot {F R W : Type} (system : ArgumentSystem) (variants : List Token → List (List Token)) (hold : Commitment → Commitment → F → Test) (rows : Bond.Reader R) (Of : R → W → Prop)
    (Gaps : W → Line → (ℕ → ℤ) → Prop) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (tellerQueries plannerQueries proverQueries count : ℕ) (State State' : Type) (teller : Alg (Commitment × State)) (planner : State → Alg ((Commitment × F) × State')) (prover : State' → AdaptiveProverEach system.Proof),
    teller.QueryBound tellerQueries → (∀ state, (planner state).QueryBound plannerQueries) → (∀ state, (prover state).Bound proverQueries count) →
    Prob (teller.withQueryLog.bind fun told => (planner told.1.2).bind fun named => (hold told.1.1 named.1.1 named.1.2).asExperimentStep.bind fun passes =>
        (system.interactEach variants named.1.1 (prover named.2)).bind fun checked => .done (rows told.1.1 told.2, passes, checked))
      {(found, passes, checked) | passes = true ∧ ∃ record : Record, record.Passes ∧ record.Backed (fun prompt output => (prompt, output, true) ∈ checked) ∧ ¬∃ x ∈ found, ∃ weights, Of x weights ∧ record.Near (Gaps weights)}
      ≤ ε (tellerQueries + plannerQueries + proverQueries) count
theorem Ruled.underRoot {F R W : Type} {A variants} {hold : Commitment → Commitment → F → Test} {r : Bond.Reader R} {Of : R → W → Prop} {claim : W → List Token → List Token → Prop} {Gaps ε} (s : RepliesOnce A variants hold r (fun x w p o => Of x w ∧ claim w p o) ε)
    (k : ∀ w (R : Record), R.Passes → R.Backed (claim w) → R.Near (Gaps w)) : RuleSoundUnderRoot A variants hold r Of Gaps ε := fun a b c n _ _ t u v x y z => by
  refine le_trans (MeasureTheory.lintegral_mono fun _ => MeasureTheory.measure_mono ?_) (s a b c n _ _ t u v x y z)
  rintro ⟨x, ok, l⟩ ⟨passes, R, yes, backed, no⟩; refine ⟨passes, fun one => by_contra fun z => no ?_⟩
  have all p o (m : (p, o, true) ∈ l) : ∃ y ∈ x, ∃ w ∈ one, Of y w ∧ claim w p o := by_contra fun y => z ⟨p, o, m, y⟩
  obtain ⟨_, _, m⟩ := someLine yes backed; obtain ⟨y, found, w, rfl, of, -⟩ := all _ _ m
  exact ⟨y, found, w, of, k w R yes fun x m s e => (backed x m s e).imp fun _ => And.imp_right fun y => by obtain ⟨_, -, _, ⟨⟩, -, t⟩ := all _ _ y; exact t⟩
end KL.Final
