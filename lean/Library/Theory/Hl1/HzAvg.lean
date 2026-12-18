-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HzAvg.lean: averages over finite types (the plain rules). Proved. Used by HzDist.
avg f is the sum of f over a finite type, divided by its size; the average of an indicator is the share of the type where it holds.
-/
import Mathlib.Tactic

set_option autoImplicit false

namespace HZ
open Finset
open scoped Classical

/-- The average over a finite type. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := (∑ a, f a) / Fintype.card α

/-- The share of a finite type where E holds. -/
noncomputable def share {α : Type*} [Fintype α] (E : α → Prop) : ℝ := avg fun a => if E a then (1 : ℝ) else 0

section
variable {α β : Type*} [Fintype α] [Fintype β]

theorem share_eq (E : α → Prop) : share E = (#{a | E a} : ℝ) / Fintype.card α := by
  unfold share avg
  rw [sum_boole]

theorem avg_mono {f g : α → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_congr {f g : α → ℝ} (h : ∀ a, f a = g a) : avg f = avg g := by
  unfold avg
  rw [sum_congr rfl fun a _ => h a]

theorem avg_nonneg {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f := div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem avg_const [Nonempty α] (c : ℝ) : avg (fun _ : α => c) = c := by
  unfold avg
  rw [sum_const, nsmul_eq_mul, card_univ, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

theorem avg_zero : avg (fun _ : α => 0) = 0 := by simp [avg]

theorem avg_mul_right (f : α → ℝ) (c : ℝ) : avg f * c = avg fun a => f a * c := by
  unfold avg
  rw [← sum_mul, div_mul_eq_mul_div]

theorem avg_mul_left (c : ℝ) (f : α → ℝ) : c * avg f = avg fun a => c * f a := by
  unfold avg
  rw [← mul_sum, mul_div_assoc]

theorem avg_add (f g : α → ℝ) : (avg fun a => f a + g a) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib, add_div]

theorem avg_sum {J : Type*} (s : Finset J) (f : J → α → ℝ) : (avg fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, avg (f j) := by
  unfold avg
  rw [sum_comm, sum_div]

theorem avg_equiv (e : α ≃ β) (f : β → ℝ) : (avg fun a => f (e a)) = avg f := by
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

theorem avg_prod (f : α × β → ℝ) : avg f = avg fun a => avg fun b => f (a, b) := by
  unfold avg
  rw [Fintype.sum_prod_type, ← sum_div, Fintype.card_prod, div_div]
  push_cast
  rw [mul_comm]

theorem avg_swap (f : α → β → ℝ) : (avg fun a => avg fun b => f a b) = avg fun b => avg fun a => f a b := by
  unfold avg
  rw [← sum_div, ← sum_div, sum_comm, div_div, div_div, mul_comm]

theorem avg_unique [Unique α] (f : α → ℝ) : avg f = f default := by
  unfold avg
  rw [Fintype.sum_unique, Fintype.card_unique]
  simp

end

section
variable {X : Type*} [Fintype X]

theorem avg_cons (n : ℕ) (f : (Fin (n + 1) → X) → ℝ) : avg f = avg fun x => avg fun g : Fin n → X => f (Fin.cons x g) := by
  rw [← avg_equiv (Fin.consEquiv fun _ : Fin (n + 1) => X) f]
  exact avg_prod _

theorem avg_pi (n : ℕ) (h : Fin n → X → ℝ) : (avg fun g : Fin n → X => ∏ i, h i (g i)) = ∏ i, avg (h i) := by
  induction n with
  | zero =>
    rw [avg_unique]
    simp
  | succ n ih =>
    rw [avg_cons, Fin.prod_univ_succ, avg_mul_right]
    refine avg_congr fun x => ?_
    rw [← ih, avg_mul_left]
    refine avg_congr fun g => ?_
    rw [Fin.prod_univ_succ]
    simp

end

/-- **Coordinates that are not read don't matter.** -/
theorem avg_comp {A B Λ : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype Λ] [Nonempty Λ] (g : A → B)
    (hg : Function.Injective g) (f : (A → Λ) → ℝ) : (avg fun r : B → Λ => f (r ∘ g)) = avg f := by
  obtain ⟨e, he⟩ : ∃ e : (B → Λ) ≃ (A → Λ) × ({b : B // ¬ b ∈ Set.range g} → Λ), ∀ r, (e r).1 = r ∘ g :=
    ⟨(Equiv.piEquivPiSubtypeProd (fun b : B => b ∈ Set.range g) fun _ => Λ).trans
      (Equiv.prodCongr ((Equiv.ofInjective g hg).arrowCongr (Equiv.refl Λ)).symm (Equiv.refl _)), fun _ => rfl⟩
  have h1 : (avg fun r : B → Λ => f (r ∘ g)) = avg fun r : B → Λ => (fun z : (A → Λ) × ({b : B // ¬ b ∈ Set.range g} → Λ) => f z.1) (e r) :=
    avg_congr fun r => by
      show f (r ∘ g) = f (e r).1
      rw [he]
  refine h1.trans ((avg_equiv e fun z : (A → Λ) × ({b : B // ¬ b ∈ Set.range g} → Λ) => f z.1).trans ?_)
  rw [avg_prod]
  exact avg_congr fun a => avg_const (f a)

end HZ
