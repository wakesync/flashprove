-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.OneArgument
import Proofs.Family.Across
import Proofs.Single.Games

/-! The games for one argument or prover follow from those for a family with one member. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Family
open Statements

def alone {ι Keys : Type} {Choice : ι → Type} {n} (i : ι) (a : Keys → Bounded n (Choice i)) : ParameterAdversary (fun _ : ι => Keys) Choice 0 n := ⟨pure ⟨i, a⟩, trivial⟩

theorem run_alone {ι Keys : Type} {Choice : ι → Type} {n} (i : ι) (a : Keys → Bounded n (Choice i)) (index : DeterministicAlgorithm (Option Keys)) :
    (alone i a).run (fun _ => index) = (fun x => (x.1.map fun y => ⟨i, y⟩, x.2)) <$> (afterIndexer index a).withTrace := by
  unfold ParameterAdversary.run afterIndexer
  rw [← log_map]
  congr 1
  simp only [alone, pure_bind, map_bind]
  congr 1; funext k
  cases k
  · rfl
  · simp only [map_bind, map_pure]; rfl

variable {R} {A : PreprocessingArgument R} {X : A.Extractor} {ε}

theorem rarely_one {Answer : Type} {check Wrong} (k : PreprocessingArgument.RarelyFooled (Answer := fun _ => Answer) (fun _ : Unit => X) ε (fun _ => check) fun _ => Wrong) :
    X.RarelyFooled ε check Wrong := fun n n' c => by
  have := k 0 n n' (alone (Choice := fun _ => (A.Commitment × A.Commitment) × Bounded n' Answer) () c)
  rw [Nat.zero_add] at this
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) this
  rw [run_alone, bind_map_left]
  congr 1; funext ⟨x, Q⟩
  rcases x with _ | ⟨keys, ⟨C, C'⟩, prover⟩ <;> rfl

set_option smartUnfolding false in
theorem binding_one (k : PreprocessingArgument.Binding (fun _ : Unit => X) ε) : X.Binding ε :=
  ⟨rarely_one k.1, rarely_one k.2.1, rarely_one k.2.2.1, rarely_one k.2.2.2⟩

set_option smartUnfolding false in
theorem sound_one (k : PreprocessingArgument.Sound (fun _ : Unit => X) ε) : X.Sound ε := rarely_one k

theorem drop_log {α β : Type} (a : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : a.withTrace >>= (fun x => f x.1) = a >>= f := by
  induction a with
  | done => rfl
  | query i k ih =>
    refine congrArg (RandomizedAlgorithm.query i) (funext fun x => ?_)
    show (k x).withTrace.bind _ >>= _ = k x >>= f
    rw [← ih, RandomizedAlgorithm.bind_eq, bind_assoc]; rfl
  | sample m k ih => exact congrArg (RandomizedAlgorithm.sample m) (funext ih)

theorem distance_map {α β : Type} (f : α → β) (a b : RandomizedAlgorithm α) : statisticalDistance (Prob (f <$> a)) (Prob (f <$> b)) ≤ statisticalDistance (Prob a) (Prob b) := by
  rw [Proofs.Single.prob_map f fun h => RandomizedAlgorithm.run_map h a f, Proofs.Single.prob_map f fun h => RandomizedAlgorithm.run_map h b f]
  exact iSup_le fun s => le_iSup_of_le (f ⁻¹' s) le_rfl

set_option smartUnfolding false in
theorem hides_one {Keys Published Instance Proof : Type} {Z : StatefulProver Keys Published Instance Proof} {index S N ζ}
    (k : StatefulProver.ZeroKnowledge (fun _ : Unit => index) (fun _ => Z) (fun _ => S) (fun _ => N) ζ) : Z.Hides index S N ζ := fun n n' m c => by
  have := k 0 n n' m (alone (Choice := fun _ => Z.Session n' (min m N)) () c)
  rw [Nat.zero_add] at this
  refine le_trans (le_of_eq ?_) ((distance_map (Option.map fun y => y.2) _ _).trans this)
  congr 2 <;> rw [run_alone, bind_map_left, map_bind, ← drop_log] <;> congr 1 <;> funext ⟨x, Q⟩ <;> rcases x with _ | ⟨keys, session⟩ <;>
    simp only [Option.map_some, Option.map_none, map_bind, map_pure] <;> rfl

end Proofs.Family
