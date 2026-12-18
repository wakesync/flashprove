-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The digits of a chunk's number. -/
import Direct.TensorBasics
import Direct.Match
import Direct.StageLayout
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL
variable [Setting] {A B : Axes} {y z : List ℕ} {η : Place}
theorem flat_box (h : InBox y (sizes A)) : flat.V A y < Readable.volume A ∧ (∀ z, flat.V A (y ++ z) = flat.V A y) ∧
    (∀ B z, B.length ≤ z.length → flat.V (A ++ B) (y ++ z) = Readable.volume B * flat.V A y + flat.V B z) ∧
    ∀ z, InBox z (sizes A) → flat.V A y = flat.V A z → y = z := by
  induction A generalizing y with
  | nil => cases h; simp +contextual [flat_nil, sizes]
  | cons v A ih =>
    obtain _ | ⟨lt, h⟩ := h
    have len {y} (h : InBox y (sizes A)) : A.length ≤ y.length := by simpa [sizes] using h.length_eq.ge
    obtain ⟨a, b, c, d⟩ := ih h
    refine ⟨flat_cons (len h) ▸ digits_lt lt a, fun z => ?_, fun B z l => ?_, ?_⟩
    · rw [List.cons_append, flat_cons (by have := len h; simp; omega), b, flat_cons (len h)]
    · rw [List.cons_append, List.cons_append, flat_cons (by have := len h; simp; omega), c B z l, flat_cons (len h), volume_append]; ring
    · rintro _ (_ | ⟨-, g⟩) e
      rw [flat_cons (len h), flat_cons (len g), digit_eq a (ih g).1] at e; rw [e.1, d _ g e.2]
theorem box_append (h : InBox y (sizes (A ++ B))) : ∃ u v, y = u ++ v ∧ InBox u (sizes A) ∧ InBox v (sizes B) :=
  have h : InBox y (sizes A ++ sizes B) := List.map_append ▸ h
  ⟨_, _, (List.take_append_drop (sizes A).length y).symm, by simpa using List.forall₂_take (sizes A).length h, by simpa using List.forall₂_drop (sizes A).length h⟩
theorem volume_live (h : ∀ v ∈ A, 0 < v.size) : Readable.volume (live A) = Readable.volume A := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    have := ih fun w m => h w (.tail _ m); have := h v (.head _)
    unfold live at *; rw [List.filter_cons]; split <;> simp_all; rw [show v.size = 1 by omega, one_mul]
theorem overAll_at (h : InBox y (sizes A)) (f : Values) :
    overAll (sizes A) (fun l => f l * if flat.V A l = flat.V A y then 1 else 0) = f y := by
  rw [overAll_congr (g := fun l => f l * if l = y then 1 else 0) fun l k => by
    rw [if_congr ⟨(flat_box k).2.2.2 y h, congrArg _⟩ rfl rfl]]
  generalize sizes A = ns at h
  induction h generalizing f with
  | nil => simp
  | cons lt _ ih =>
    rw [overAll_cons, sum_eq_single_of_mem _ (mem_range.2 lt) fun i _ n => by simp [n]]
    simpa using ih fun l => f (_ :: l)
/-- Neighbours without masks as one axis. -/
def mergedAxes (axes : Axes) : Axes := (axes.filter fun a => a.size > 1 ∨ a.masks ≠ []).foldr (init := []) fun
  | a, b :: l => if a.masks = [] ∧ b.masks = [] then { b with size := a.size * b.size } :: l else a :: b :: l | a, [] => [a]
/-- The digits y on B spell the index on A. -/
structure Spelt (η : Place) (A B : Axes) (y : List ℕ) : Prop where
  digits : List.Forall₂ (fun i (a : Axis) => i < a.size ∧ (a.masks ≠ [] → i = η { a with masks := [] })) y B
  (index : flat.V B y = index (Readable.bare A) η) (volume : Readable.volume B = Readable.volume A)
  same : ∀ a, a.masks ≠ [] → (a ∈ B ↔ a ∈ A)
theorem Spelt.box (h : Spelt η A B y) : InBox y (sizes B) := List.forall₂_map_right_iff.2 (h.digits.imp fun _ _ => And.left)
theorem Spelt.append {C E} (h : Spelt η A B y) (g : Spelt η C E z) : Spelt η (A ++ C) (B ++ E) (y ++ z) :=
  ⟨List.rel_append h.digits g.digits, by
    rw [(flat_box h.box).2.2.1 _ _ g.digits.length_eq.ge, Readable.bare, List.map_append, index_append, h.index, g.index, g.volume]
    simp [Readable.volume, Readable.bare, Function.comp_def],
    by simp [h.volume, g.volume], fun a n => by simp [h.same a n, g.same a n]⟩
theorem Spelt.at (h : Spelt η A B y) {a} (m : a ∈ B) (n : a.masks ≠ []) : y.getD (B.idxOf a) 0 = η { a with masks := [] } := by
  have := h.digits; clear h
  induction this with
  | nil => cases m
  | @cons _ b _ _ p _ ih => by_cases e : b = a; exacts [by subst e; simpa using p.2 n, by simpa [e] using ih (by simpa [Ne.symm e] using m)]
theorem exists_spelt (r : InRange η) (p : ∀ a ∈ A, 0 < a.size) : ∃ y, Spelt η A (mergedAxes A) y := by
  induction A with
  | nil => exact ⟨[], .nil, flat_nil, rfl, by simp [mergedAxes]⟩
  | cons a A ih =>
    obtain ⟨y, h⟩ := ih fun b m => p b (.tail _ m)
    have lt : η { a with masks := [] } < a.size := r _ (p a (.head _))
    have one : Spelt η (a :: A) (a :: mergedAxes A) (η { a with masks := [] } :: y) := Spelt.append (A := [a]) (B := [a]) (y := [_])
      ⟨.cons ⟨lt, fun _ => rfl⟩ .nil, by simp [flat_cons, flat_nil, Readable.bare], rfl, fun _ _ => .rfl⟩ h
    unfold mergedAxes at *; rw [List.filter_cons]; split
    · rw [List.foldr_cons]; generalize List.foldr _ _ _ = B at h one
      obtain _ | ⟨b, B⟩ := B; · exact ⟨_, one⟩
      dsimp only; split; swap; · exact ⟨_, one⟩
      rename_i c; obtain ⟨_ | ⟨q, k⟩, -, -, -⟩ := h
      refine ⟨_, .cons ⟨digits_lt lt q.1, (absurd c.2 ·)⟩ k, .trans ?_ one.index, .trans (by simp [mul_assoc]) one.volume, fun x n => .trans ?_ (one.same x n)⟩
      · rw [flat_cons k.length_eq.ge, flat_cons (by simp [k.length_eq]), flat_cons k.length_eq.ge, volume_cons]; ring
      · simp only [List.mem_cons]; refine ⟨.imp ?_ .inr, fun o => .inr (o.elim ?_ (·.elim ?_ id))⟩ <;> rintro rfl <;> simp_all
    · rename_i c; simp only [gt_iff_lt, decide_eq_true_eq, not_or, not_not] at c
      exact ⟨y, h.digits, h.index.trans (by simp [Readable.bare, index, show η { a with masks := [] } = 0 by omega]),
        h.volume.trans (by simp [show a.size = 1 by omega]), fun x n => (h.same x n).trans (by simp; rintro rfl; exact absurd c.2 n)⟩
end Readable.Direct
