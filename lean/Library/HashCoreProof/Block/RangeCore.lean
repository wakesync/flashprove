-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Block/RangeCore.lean: the approximate range test (after Baum, Lyubashevsky, ePrint 2017/759): one level of random bits, digits. Any abelian group, any ring.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace FlashProve.Blocks
open Finset
variable {A Index Label Row : Type}

/-- **One bit.** If a sum is small at both values of the bit of an entry, the entry is a difference of two small elements. -/
theorem small_of_flip [AddCommGroup A] {small twice : A → Prop} (sub : ∀ x y, small x → small y → twice (x - y)) (weight : Bool → A) {z rest : A}
    (w0 : weight false = 0) (w1 : weight true = z) (b : Bool) (h : small (weight b + rest)) (h' : small (weight (!b) + rest)) : twice z := by
  cases b
  · simpa [w0, w1] using sub _ _ h' h
  · simpa [w0, w1] using sub _ _ h h'

open Classical in
/-- **Events that flips undo.** Each row has an involution that keeps the premise and the events of the other rows and undoes its own: all events hold for a share 2^-rows at most.
The involution may depend on the point, so the entry that is flipped may be chosen from what the flip leaves unchanged. -/
theorem flips_count {α : Type} [Fintype α] (rows : Finset Row) (P : α → Prop) (G : Row → α → Prop) (flip : Row → α → α) (inv : ∀ k ∈ rows, Function.Involutive (flip k))
    (h : ∀ a, P a → ∀ k ∈ rows, P (flip k a) ∧ (∀ k' ∈ rows, k' ≠ k → G k' a → G k' (flip k a)) ∧ (G k a → ¬ G k (flip k a))) :
    #{a | P a ∧ ∀ k ∈ rows, G k a} * 2 ^ #rows ≤ Fintype.card α := by
  suffices ∀ s ⊆ rows, #{a | P a ∧ ∀ k ∈ s, G k a} * 2 ^ #s ≤ Fintype.card α from this rows Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => by simpa using card_le_univ _
  | insert k s hk ih =>
    intro sub
    have mem := sub (mem_insert_self k s)
    have sub' := (subset_insert k s).trans sub
    set T : Finset α := {a | P a ∧ ∀ k ∈ s, G k a} with hT
    have h1 : #{a ∈ T | G k a} ≤ #{a ∈ T | ¬ G k a} :=
      card_le_card_of_injOn (flip k) (fun a q => by
        simp only [hT, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at q ⊢
        have := h a q.1.1 k mem
        exact ⟨⟨this.1, fun k' m => this.2.1 k' (sub' m) (fun e => hk (e ▸ m)) (q.1.2 k' m)⟩, this.2.2 q.2⟩) (inv k mem).injective.injOn
    have h2 : #{a ∈ T | G k a} + #{a ∈ T | ¬ G k a} = #T := by convert card_filter_add_card_filter_not (s := T) (G k)
    have e : ({a | P a ∧ ∀ k' ∈ insert k s, G k' a} : Finset α) = {a ∈ T | G k a} := by ext a; simp [hT]; tauto
    rw [e, card_insert_of_notMem hk, pow_succ', ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega)).trans (ih sub')

open Classical in
/-- **One level.** An entry of the group is not small at twice the bound: all rows of sums are small for a share 2^-rows of the bits at most. -/
theorem level_count [AddCommGroup A] [Fintype Label] [Fintype Row] {small twice : A → Prop} (sub : ∀ x y, small x → small y → twice (x - y))
    (group : Finset Index) (label : Index → Label) (inj : Set.InjOn label group) (Z : Index → A) (shift : Row → A) {i : Index} (hi : i ∈ group) (big : ¬ twice (Z i)) :
    #{bits : Row → Label → Bool | ∀ k, small (∑ j ∈ group, (if bits k (label j) then Z j else 0) + shift k)} * 2 ^ Fintype.card Row ≤
      Fintype.card (Row → Label → Bool) := by
  have := flips_count (α := Row → Label → Bool) univ (fun _ => True) (fun k bits => small (∑ j ∈ group, (if bits k (label j) then Z j else 0) + shift k))
    (fun k bits => Function.update bits k (Function.update (bits k) (label i) (!bits k (label i)))) (fun k _ bits => by simp)
    fun bits _ k _ => ⟨trivial, fun k' _ ne q => by rwa [Function.update_of_ne ne], fun q q' => by
      rw [Function.update_self] at q'
      rw [← add_sum_erase _ _ hi, add_assoc] at q q'
      rw [Function.update_self, sum_congr rfl fun j hj => by rw [Function.update_of_ne fun e => ne_of_mem_erase hj (inj (mem_of_mem_erase hj) hi e)]] at q'
      exact big (small_of_flip sub (fun b => if b then Z i else 0) rfl rfl _ q q')⟩
  simpa only [true_and, mem_univ, forall_const, card_univ] using this

/-- Digits below the base give a number below the power. -/
theorem digits_lt {base : ℕ} (d : ℕ → ℕ) : ∀ count : ℕ, (∀ a < count, d a < base) → ∑ a ∈ range count, base ^ a * d a < base ^ count
  | 0, _ => by simp
  | count + 1, h => by
    have := digits_lt d count fun a ha => h a (by omega)
    have := Nat.mul_le_mul_left (base ^ count) (Nat.succ_le_of_lt (h count (by omega)))
    rw [sum_range_succ, pow_succ]
    rw [Nat.mul_succ] at this
    omega

end FlashProve.Blocks
