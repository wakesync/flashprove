-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The games of binding and soundness carry over along a map of parameters that keeps all checks. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import Statements.Code.Derive
import Proofs.Base.Algorithms
noncomputable section
open scoped ENNReal Classical
namespace Readable.Top
open Statements
variable {α β : Type}

theorem bound_map (f : α → β) {a : RandomizedAlgorithm α} : ∀ {n}, a.QueryBound n → (f <$> a).QueryBound n := by
  induction a with
  | done => exact fun _ => trivial
  | query _ _ ih => rintro (_ | _) h; exacts [h, fun x => ih x (h x)]
  | sample _ _ ih => exact fun h x => ih x (h x)
def mapped {n} (f : α → β) (a : Bounded n α) : Bounded n β := ⟨f <$> a.1, bound_map f a.2⟩
theorem log_map (f : α → β) (a : RandomizedAlgorithm α) : (f <$> a).withTrace = Prod.map f id <$> a.withTrace := by
  induction a with
  | done => rfl
  | query i next ih =>
    refine congrArg (RandomizedAlgorithm.query i) (funext fun x => ?_)
    show (f <$> next x).withTrace >>= _ = Prod.map f id <$> (_ >>= _)
    rw [ih, map_bind, bind_map_left]; rfl
  | sample n next ih => exact congrArg (RandomizedAlgorithm.sample n) (funext ih)
theorem random_map (f : α → β) (a : DeterministicAlgorithm α) : (f <$> a).toRandomized = f <$> a.toRandomized := by
  induction a with
  | done => rfl
  | query i next ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)

theorem chooser_map {X Y : Type} {K C : Y → Type} {K' C' : X → Type} (π : X → Y) (κ : ∀ x, K (π x) → K' x) (c : ∀ x, C' x → C (π x))
    {index : ∀ y, DeterministicAlgorithm (Option (K y))} {index' : ∀ x, DeterministicAlgorithm (Option (K' x))}
    (made : ∀ x, index' x = Option.map (κ x) <$> index (π x)) {n n'} (a : ParameterAdversary K' C' n n') :
    ∃ b : ParameterAdversary K C n n', ∀ (f : _ → RandomizedAlgorithm Prop) f', (∀ Q, f' (none, Q) = f (none, Q)) →
      (∀ x k u Q, f' (some ⟨x, κ x k, u⟩, Q) = f (some ⟨π x, k, c x u⟩, Q)) → a.run index' >>= f' = b.run index >>= f := by
  refine ⟨mapped (fun z => ⟨π z.1, fun k => mapped (c z.1) (z.2 (κ z.1 k))⟩) a, fun f f' no yes => ?_⟩
  let M : RandomizedAlgorithm (Option (Σ x, K (π x) × C' x)) := a.1 >>= fun z => (index (π z.1)).toRandomized >>= fun k =>
    k.elim (pure none) fun k => (fun u => some ⟨z.1, k, u⟩) <$> (z.2 (κ z.1 k)).1
  have l : a.run index' = (Option.map (fun z => ⟨z.1, κ z.1 z.2.1, z.2.2⟩) <$> M).withTrace := by
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [M, map_bind, made, random_map, bind_map_left]
    refine bind_congr fun z => bind_congr ?_
    rintro (_ | k) <;> simp
  have r : ParameterAdversary.run (mapped (fun z => ⟨π z.1, fun k => mapped (c z.1) (z.2 (κ z.1 k))⟩) a) index =
      (Option.map (fun z => ⟨π z.1, z.2.1, c z.1 z.2.2⟩) <$> M).withTrace := by
    refine congrArg RandomizedAlgorithm.withTrace ?_
    simp only [M, mapped, map_bind, bind_map_left]
    refine bind_congr fun z => bind_congr ?_
    rintro (_ | k) <;> simp
  rw [l, r, log_map, log_map, bind_map_left, bind_map_left]
  refine bind_congr ?_
  rintro ⟨_ | z, Q⟩; exacts [no Q, yes ..]

theorem argument_fooled {R} {X Y : Type} (π : X → Y) {A : Y → PreprocessingArgument R} {E : ∀ y, (A y).Extractor} {ε} {Answer check Wrong}
    (h : PreprocessingArgument.RarelyFooled E ε (Answer := Answer) check Wrong) :
    PreprocessingArgument.RarelyFooled (A := fun x => A (π x)) (fun x => E (π x)) ε (fun x => check (π x)) fun x => Wrong (π x) := fun _ _ n a => by
  obtain ⟨b, e⟩ := chooser_map (K := (A · |>.Keys)) (C := fun y => ((A y).Commitment × (A y).Commitment) × Bounded n (Answer y)) π (fun _ => id) (fun _ => id)
    (index := (A · |>.index)) (index' := fun x => (A (π x)).index) (fun _ => by simp) a
  exact (congrArg (Prob · _) (e _ _ (fun _ => rfl) fun _ _ _ _ => rfl)).trans_le (h _ _ _ b)
theorem argument_sound {R} {X Y : Type} (π : X → Y) {A : Y → PreprocessingArgument R} {E : ∀ y, (A y).Extractor}
    {A' : X → PreprocessingArgument R} {E' : ∀ x, (A' x).Extractor} {ε}
    (same : ∀ x, (⟨A' x, E' x⟩ : Σ A : PreprocessingArgument R, A.Extractor) = ⟨A (π x), E (π x)⟩)
    (h : PreprocessingArgument.Binding E ε ∧ PreprocessingArgument.Sound E ε) :
    PreprocessingArgument.Binding E' ε ∧ PreprocessingArgument.Sound E' ε := by
  obtain rfl : A' = fun x => A (π x) := funext fun x => congrArg (·.1) (same x)
  obtain rfl : E' = fun x => E (π x) := funext fun x => eq_of_heq (Sigma.mk.inj (same x)).2
  exact ⟨⟨argument_fooled π h.1.1, argument_fooled π h.1.2.1, argument_fooled π h.1.2.2.1, argument_fooled π h.1.2.2.2⟩, argument_fooled π h.2⟩

theorem fooled {X Y C A : Type} (π : X → Y) {K : Y → Type} {K' : X → Type} {index : ∀ y, DeterministicAlgorithm (Option (K y))}
    {index' : ∀ x, DeterministicAlgorithm (Option (K' x))} {ε} {check : Y → C → A → _} {check' : X → _} {Wrong : Y → C → _ → Prop} {Wrong' : X → _}
    (made : ∀ x, ∃ κ, index' x = Option.map κ <$> index (π x)) (same : ∀ x, check' x = check (π x) ∧ Wrong' x = Wrong (π x))
    (h : RarelyFooled index ε (fun y _ => check y) fun y c Q _ => Wrong y c Q) :
    RarelyFooled index' ε (fun x _ => check' x) fun x c Q _ => Wrong' x c Q := fun _ _ n a => by
  choose κ made using made
  obtain ⟨b, e⟩ := chooser_map (C := fun _ => C × Bounded n A) π κ (fun _ => id) made a
  exact (congrArg (Prob · _) (e _ _ (fun _ => rfl) fun x _ _ _ => by simp only [same, id])).trans_le (h _ _ _ b)

def sending {M M' R : Type} (f : M' → M) : AdaptiveAdversary M' R → AdaptiveAdversary M R
  | .stop => .stop
  | .query i next => .query i fun x => sending f (next x)
  | .sample n next => .sample n fun x => sending f (next x)
  | .send m next => .send (f m) fun x => sending f (next x)
theorem repeated {C M M' R : Type} {check : C → M → DeterministicAlgorithm R} {check' : C → M' → _} {Wrong Wrong' ε}
    (same : ∀ m', ∃ m, ∀ c, check' c m' = check c m ∧ ∀ Q, Wrong' c Q m' = Wrong c Q m)
    (h : RarelyFooledRepeatedly check Wrong ε) : RarelyFooledRepeatedly check' Wrong' ε := fun _ n k a => by
  choose f same using same
  have bound (a : AdaptiveAdversary M' R) : ∀ n k, a.Bound n k → (sending f a).Bound n k := by
    induction a with
    | stop => exact fun _ _ => id
    | sample _ _ ih => exact fun _ _ h x => ih x _ _ (h x)
    | query _ _ ih | send _ _ ih => exact fun _ _ h => ⟨h.1, fun x => ih x _ _ (h.2 x)⟩
  have run c (a : AdaptiveAdversary M' R) : (sending f a).run (check c) = List.map (Prod.map f id) <$> a.run (check' c) := by
    induction a with
    | stop => rfl
    | query i _ ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
    | sample i _ ih => exact congrArg (RandomizedAlgorithm.sample i) (funext ih)
    | send m _ ih => simp [sending, AdaptiveAdversary.run, ih, (same m c).1]
  refine (congrArg (Prob · _) ?_).trans_le (h _ n k (mapped (fun z => (z.1, ⟨sending f z.2.1, bound _ _ _ z.2.2⟩)) a))
  simp only [mapped, log_map, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [Prod.map, run, bind_map_left, id]
  refine bind_congr fun l => congrArg pure ?_
  simpa [fun m => (same m z.1.1).2] using exists_comm

theorem openings {K K'} {T : Translator K} {T' : Translator K'} {E Secret Secret' S S' g tensors tensors' ε}
    (same : ∀ x w ρ, ∃ y v ρ', T'.checkSeparators x.description x.separators 0 = T.checkSeparators y.description y.separators 0 ∧
      x.iop.drawString = y.iop.drawString ∧ (∀ s, (S' x).commit g s w ρ = (S y).commit g s v ρ') ∧ tensors' x w = tensors y v)
    (h : BindsOpenings T E (Secret := Secret) S g tensors ε) : BindsOpenings T' E (Secret := Secret') S' g tensors' ε := fun n n' a => by
  choose y v ρ same using same
  refine (congrArg (Prob · _) ?_).trans_le
    (h n n' (mapped (fun z => (z.1, mapped (fun u => ⟨y u.1 u.2.1 u.2.2, v u.1 u.2.1 u.2.2, ρ u.1 u.2.1 u.2.2⟩) z.2)) a))
  simp only [mapped, log_map, bind_map_left]
  refine bind_congr fun z => ?_
  simp only [Prod.map, bind_map_left, id]
  refine bind_congr fun u => ?_
  obtain ⟨a, b, c, d⟩ := same u.1 u.2.1 u.2.2
  simp only [a, b, c, d]
end Readable.Top
