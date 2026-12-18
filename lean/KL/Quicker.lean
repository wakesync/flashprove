-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Quicker.lean: tests on lists and pairs that the compiler can specialize. -/
import Mathlib
import ThirdParty.Lean.Lists
namespace KL.Quicker
universe u v
@[inline] def listEq {α : Type u} [DecidableEq α] : DecidableEq (List α) := fun a b => decidable_of_iff (alike a b) (by induction a generalizing b <;> cases b <;> simp [alike, *])
@[csimp] theorem list_eq : @instDecidableEqList = @listEq := Subsingleton.elim ..
@[inline] def pairEq {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β] : DecidableEq (α × β) := fun a b => decidable_of_iff (a.1 = b.1 ∧ a.2 = b.2) Prod.ext_iff.symm
@[csimp] theorem pair_eq : @instDecidableEqProd = @pairEq := Subsingleton.elim ..
@[csimp] theorem elem_eq : @List.elem = @among := by funext α _ a l; induction l with | nil => rfl | cons b l ih => rw [List.elem, among, ih]; cases a == b <;> rfl
@[inline] def memTest {α : Type u} [BEq α] [LawfulBEq α] (a : α) (l : List α) : Decidable (a ∈ l) := decidable_of_iff (among a l) (by simp [← elem_eq])
@[csimp] theorem mem_test : @List.instDecidableMemOfLawfulBEq = @memTest := Subsingleton.elim ..
@[inline] def allTest {α : Type u} (p : α → Prop) [DecidablePred p] (l : List α) : Decidable (∀ x, x ∈ l → p x) := decidable_of_iff (l.all (p ·)) (by simp)
@[csimp] theorem all_test : @List.decidableBAll = @allTest := Subsingleton.elim ..
@[inline] def anyTest {α : Type u} (p : α → Prop) [DecidablePred p] (l : List α) : Decidable (∃ x, x ∈ l ∧ p x) := decidable_of_iff (l.any (p ·)) (by simp)
@[csimp] theorem any_test : @List.decidableBEx = @anyTest := Subsingleton.elim ..
@[csimp] theorem perm_eq : @List.isPerm = @shuffled := by
  funext α _ a l
  have (x : α) (l) : minus x l = l.erase x := by induction l <;> simp only [minus, List.erase_cons, List.erase_nil, *]
  induction a generalizing l <;> simp only [List.isPerm, shuffled, ← elem_eq, List.contains, *]
end KL.Quicker
