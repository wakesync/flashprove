-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Copy
namespace Consts
universe u v
def all {α : Type u} (a : Array α) (p : α → Bool) (start := 0) (stop := a.size) : Bool := ((a.toList.take stop).drop start).all p
@[swift] theorem all_eq : @Array.all = @all := by
  funext α a p s t; rw [Bool.eq_iff_iff, Array.all_iff_forall, all, List.all_eq_true]
  simp only [List.mem_iff_getElem?, List.getElem?_drop, List.getElem?_take]
  constructor
  · rintro h x ⟨i, e⟩; split at e; swap; · cases e
    obtain ⟨k, rfl⟩ := List.getElem?_eq_some_iff.1 e; exact h _ k ⟨by omega, ‹_›⟩
  · intro h i k ⟨x, y⟩; exact h _ ⟨i - s, by rw [Nat.add_sub_cancel' x, if_pos y]; simp⟩
theorem nth_eq {α : Type u} (l : List α) (d i) : nth l d i = l.getD i d := by rw [← nth.eq]
noncomputable def getD {α : Type u} (a : Array α) (i : ℕ) (d : α) : α := nth a.toList d i
@[swift] theorem getD_eq : @Array.getD = @getD := by funext α a i d; simp [getD, nth_eq]
noncomputable def listD {α : Type u} (l : List α) (i : ℕ) (d : α) : α := nth l d i
@[swift] theorem listD_eq : @List.getD = @listD := by funext α a i d; exact (nth_eq ..).symm
def foldl {α : Type u} {β : Type v} (f : β → α → β) (init : β) (a : Array α) (start := 0) (stop := a.size) : β := ((a.toList.take stop).drop start).foldl f init
@[swift] theorem foldl_eq : @Array.foldl = @foldl := by
  funext α β f i a s t; rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList]; simp [foldl, List.drop_take]
@[reducible] def append {α : Type u} : Append (Array α) := ⟨fun a b => ⟨a.toList ++ b.toList⟩⟩
@[swift] theorem append_eq : @Array.instAppend = @append := by funext α; exact congrArg Append.mk (funext₂ fun a b => Array.ext' (Array.toList_append ..))
def map {α : Type u} {β : Type v} (f : α → β) (a : Array α) : Array β := ⟨a.toList.map f⟩
@[swift] theorem map_eq : @Array.map = @map := by funext α β f a; exact Array.ext' (Array.toList_map ..)
noncomputable section
@[swift] theorem every_eq : @List.all = @every := every.eq
@[swift] theorem mapped_eq : @List.map = @mapped := mapped.eq
@[swift] theorem summed_eq : @List.sum = @summed := summed.eq
@[swift] theorem folded_eq : @List.foldl = @folded := folded.eq
def testBit (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1
@[swift] theorem testBit_eq : @Nat.testBit = @testBit := by
  funext m n; rw [Bool.eq_iff_iff, testBit, Nat.beq_eq, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  show _ ↔ (m >>> n) &&& 1 = 1; rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
end
end Consts
