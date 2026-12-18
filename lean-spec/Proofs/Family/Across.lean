-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.RarelyFooled
import Statements.Repeated
import Proofs.Base.Algorithms
import Proofs.Earlier.SoundOnRequests

/-! Games over one type of parameters or submissions carry over to another along a map: the adversary's choice is mapped, and the experiment is the same tree. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Family
open Statements
variable {α β γ : Type}

theorem bound_map (f : α → β) (a : RandomizedAlgorithm α) : ∀ {n}, a.QueryBound n → (f <$> a).QueryBound n := by
  induction a with
  | done x => exact fun _ => show (RandomizedAlgorithm.done (f x)).QueryBound _ by simp only [RandomizedAlgorithm.QueryBound]
  | query i k ih =>
    intro n b
    show (RandomizedAlgorithm.query i fun x => f <$> k x).QueryBound n
    cases n <;> simp only [RandomizedAlgorithm.QueryBound] at b ⊢
    exact fun x => ih x (b x)
  | sample m k ih =>
    intro n b
    show (RandomizedAlgorithm.sample m fun x => f <$> k x).QueryBound n
    simp only [RandomizedAlgorithm.QueryBound] at b ⊢
    exact fun x => ih x (b x)

def mapped {n} (f : α → β) (a : Bounded n α) : Bounded n β := ⟨f <$> a.val, bound_map f _ a.property⟩

theorem log_map (f : α → β) (a : RandomizedAlgorithm α) : (f <$> a).withTrace = (fun x => (f x.1, x.2)) <$> a.withTrace := by
  induction a with
  | done => rfl
  | query i k ih =>
    refine congrArg (RandomizedAlgorithm.query i) (funext fun x => ?_)
    show (f <$> k x).withTrace.bind _ = _ <$> (k x).withTrace.bind _
    simp only [ih, RandomizedAlgorithm.bind_eq, bind_map_left, map_bind]; rfl
  | sample m k ih => exact congrArg (RandomizedAlgorithm.sample m) (funext ih)

/-- An experiment that starts with a mapped committer. -/
theorem start_map {n} (f : α → β) (a : Bounded n α) (rest : β × Trace → RandomizedAlgorithm γ) :
    (mapped f a).val.withTrace >>= rest = a.val.withTrace >>= fun x => rest (f x.1, x.2) := by
  simp only [mapped, log_map, bind_map_left]

section Parameters
variable {P P' : Type} (f : P' → P) {Keys Choice : P → Type} {n n'}

def chooserMap (c : ParameterAdversary (fun x => Keys (f x)) (fun x => Choice (f x)) n n') : ParameterAdversary Keys Choice n n' :=
  mapped (fun x => ⟨f x.1, x.2⟩) c

theorem run_chooserMap (c : ParameterAdversary (fun x => Keys (f x)) (fun x => Choice (f x)) n n') (index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))) :
    (chooserMap f c).run index = (fun x => (x.1.map fun y => ⟨f y.1, y.2⟩, x.2)) <$> c.run fun x => index (f x) := by
  unfold ParameterAdversary.run
  rw [← log_map]
  congr 1
  simp only [chooserMap, mapped, bind_map_left, map_bind]
  congr 1; funext ⟨pp, next⟩; congr 1; funext k
  cases k
  · rfl
  · simp only [map_bind, map_pure]; rfl

theorem rarely {Commitments : Type} {Answer : P → Type} {index : ∀ x, DeterministicAlgorithm (Option (Keys x))} {ε}
    {check : ∀ x, Keys x → Commitments → Answer x → DeterministicAlgorithm Bool} {Wrong : ∀ x, Commitments → Trace → Answer x → Prop}
    (k : RarelyFooled index ε check Wrong) : RarelyFooled (fun x => index (f x)) ε (fun x => check (f x)) fun x => Wrong (f x) := fun n₀ n₁ n₂ c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n₀ n₁ n₂ (chooserMap f (Choice := fun x => Commitments × Bounded n₂ (Answer x)) c))
  rw [run_chooserMap, bind_map_left]
  congr 1; funext ⟨x, Q⟩
  rcases x with _ | ⟨x, keys, C, prover⟩ <;> rfl

variable {R} {A : P → PreprocessingArgument R} {X : ∀ pp, (A pp).Extractor} {ε}

theorem argument {Answer : P → Type} {check Wrong} (k : PreprocessingArgument.RarelyFooled (Answer := Answer) X ε check Wrong) :
    PreprocessingArgument.RarelyFooled (A := fun x => A (f x)) (fun x => X (f x)) ε (fun x => check (f x)) fun x => Wrong (f x) := fun n₀ n₁ n₂ c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n₀ n₁ n₂ (chooserMap f (Keys := (A · |>.Keys)) (Choice := fun pp => ((A pp).Commitment × (A pp).Commitment) × Bounded n₂ (Answer pp)) c))
  rw [run_chooserMap, bind_map_left]
  congr 1; funext ⟨x, Q⟩
  rcases x with _ | ⟨x, keys, ⟨C, C'⟩, prover⟩ <;> rfl

set_option smartUnfolding false in
theorem binding (k : PreprocessingArgument.Binding X ε) : PreprocessingArgument.Binding (A := fun x => A (f x)) (fun x => X (f x)) ε :=
  ⟨argument f k.1, argument f k.2.1, argument f k.2.2.1, argument f k.2.2.2⟩

set_option smartUnfolding false in
theorem sound (k : PreprocessingArgument.Sound X ε) : PreprocessingArgument.Sound (A := fun x => A (f x)) (fun x => X (f x)) ε :=
  argument f k

end Parameters

section Submissions
variable {M M' Reply : Type} (g : M' → M)

def sending : AdaptiveAdversary M' Reply → AdaptiveAdversary M Reply
  | .stop => .stop
  | .query i k => .query i fun x => sending (k x)
  | .sample m k => .sample m fun x => sending (k x)
  | .send x k => .send (g x) fun y => sending (k y)

theorem sending_bound (a : AdaptiveAdversary M' Reply) : ∀ {n k}, a.Bound n k → (sending g a).Bound n k := by
  induction a with
  | stop => exact id
  | query i k ih => exact fun b => ⟨b.1, fun x => ih x (b.2 x)⟩
  | sample m k ih => exact fun b x => ih x (b x)
  | send x k ih => exact fun b => ⟨b.1, fun x => ih x (b.2 x)⟩

def sent {n k} (a : {a : AdaptiveAdversary M' Reply // a.Bound n k}) : {a : AdaptiveAdversary M Reply // a.Bound n k} := ⟨sending g a.val, sending_bound g _ a.property⟩

theorem run_sending (reply : M → DeterministicAlgorithm Reply) (a : AdaptiveAdversary M' Reply) :
    (sending g a).run reply = List.map (fun x => (g x.1, x.2)) <$> a.run fun x => reply (g x) := by
  induction a with
  | stop => rfl
  | query i k ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
  | sample m k ih => exact congrArg (RandomizedAlgorithm.sample m) (funext ih)
  | send x k ih => simp only [sending, AdaptiveAdversary.run, ih, map_bind, bind_map_left, map_pure, List.map_cons]

theorem repeatedly {Commitments : Type} {check : Commitments → M → DeterministicAlgorithm Reply} {Wrong ε} (k : RarelyFooledRepeatedly check Wrong ε) :
    RarelyFooledRepeatedly (fun C x => check C (g x)) (fun C Q x => Wrong C Q (g x)) ε := fun n n' m c => by
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n n' m (mapped (fun x => (x.1, sent g x.2)) c))
  rw [start_map]
  congr 1; funext ⟨⟨C, a⟩, Q⟩
  simp only [sent, run_sending, bind_map_left]
  congr 1; funext run; congr 1
  exact propext ⟨fun ⟨x, m, w⟩ => ⟨_, List.mem_map_of_mem m, w⟩, fun ⟨_, h, w⟩ => by obtain ⟨x, h', rfl⟩ := List.mem_map.1 h; exact ⟨x, h', w⟩⟩

theorem repeatedly' {Commitments : Type} {check : Commitments → M → DeterministicAlgorithm Reply} {Wrong ε check' Wrong'} (k : RarelyFooledRepeatedly check Wrong ε)
    (c : ∀ C x, check' C x = check C (g x)) (w : ∀ C Q x, Wrong' C Q x = Wrong C Q (g x)) : RarelyFooledRepeatedly check' Wrong' ε := by
  obtain rfl : check' = _ := funext₂ c
  obtain rfl : Wrong' = _ := funext₃ w
  exact repeatedly g k

end Submissions

end Proofs.Family
