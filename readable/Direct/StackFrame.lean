-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A change of one stack. -/
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
variable [Decoding] {i : ℕ} {z : Stack.V}
def _root_.Readable.Oracles.V.put (o : Oracles.V) (i : ℕ) (z : Stack.V) : Oracles.V := { o with stack := o.stack.modify i fun _ => z }
theorem wp_changeStack [Judge] {f Q} (h : Q () (o.put i (f o.stack[i]!), s)) : wp (changeStack.V i f) (o, s) Q := by
  have : o.stack.modify i f = o.stack.modify i fun _ => f o.stack[i]! := Array.ext (by simp) fun j a _ => by
    simp only [Array.getElem_modify]; split
    · subst j; rw [getElem!_pos o.stack i (by simpa using a)]
    · rfl
  exact wp_modifyGet (by simp only [this]; exact h)
theorem inside_of_rows (h : o.stack[i]!.oracle.rows ≠ 0) : i < o.stack.size := by
  by_contra a; rw [getElem!_neg o.stack i a] at h; exact h rfl
variable (inside : i < o.stack.size)
include inside
theorem stack_mem : o.stack[i]! ∈ o.stack := by rw [getElem!_pos o.stack i inside]; exact Array.getElem_mem _
theorem put_at (j : ℕ) : (o.put i z).stack[j]! = if j = i then z else o.stack[j]! := by
  by_cases h : j < o.stack.size
  · simp [Oracles.V.put, h, Array.getElem_modify, eq_comm]
  · rw [if_neg (by omega), getElem!_neg o.stack j h, getElem!_neg _ j (by simpa [Oracles.V.put] using h)]
theorem put_all {p : Stack.V → Prop} : (∀ y ∈ (o.put i z).stack, p y) ↔ p z ∧ ∀ j < o.stack.size, j ≠ i → p o.stack[j]! := by
  have size : (o.put i z).stack.size = o.stack.size := by simp [Oracles.V.put]
  refine ⟨fun h => ⟨?_, fun j a b => ?_⟩, fun h y m => ?_⟩
  · have := h _ (stack_mem (size ▸ inside)); rwa [put_at inside, if_pos rfl] at this
  · simpa only [put_at inside, if_neg b] using h _ (stack_mem (i := j) (size ▸ a))
  · obtain ⟨j, a, rfl⟩ := Array.getElem_of_mem m
    rw [← getElem!_pos, put_at inside]; split; exacts [h.1, h.2 j (size ▸ a) ‹_›]
theorem put_self : o.put i o.stack[i]! = o := by
  unfold Oracles.V.put; congr; refine Array.ext (by simp) fun j a _ => ?_
  simp only [Array.getElem_modify]; split
  · subst j; exact getElem!_pos ..
  · rfl
/-- What the other stacks and openings owe. -/
def Others (μ : Meanings) (o : Oracles.V) (s : State) (i : ℕ) : Prop := (∀ x ∈ o.valued ++ o.folded, x.Valued μ) ∧
  (∀ j < o.stack.size, j ≠ i → o.stack[j]!.Owes μ o.tie) ∧ ∀ z ∈ o.bounded, s.Fixed z.numbers.key → z.Holds μ
theorem put_owes : (o.put i z).Owes μ s ↔ z.Owes μ o.tie ∧ Others μ o s i :=
  ⟨fun h => let a := (put_all inside).1 h.stack; ⟨a.1, h.valued, a.2, h.bounded⟩, fun h => ⟨h.2.1, (put_all inside).2 ⟨h.1, h.2.2.1⟩, h.2.2.2⟩⟩
theorem owes_at : o.Owes μ s ↔ o.stack[i]!.Owes μ o.tie ∧ Others μ o s i := by rw [← put_owes inside, put_self inside]
theorem put_fine (h : o.Fine μ s) (fine : z.Fine μ o.tie s) (tested : z.tested → o.ending) (named : ∀ q ∈ z.promised, q.2.1.key < 2 * s.count) :
    (o.put i z).Fine μ s :=
  { h with stack := ⟨(put_all inside).2 ⟨⟨fine, tested⟩, fun _ a _ => h.stack.1 _ (stack_mem a)⟩, h.stack.2⟩
           named := ⟨h.named.1, (put_all inside).2 ⟨named, fun _ a _ => h.named.2 _ (stack_mem a)⟩⟩ }
variable (same : (z.oracle, z.width, z.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs))
include same
theorem put_later : o.Later μ s μ (o.put i z) s := ⟨.refl, fun _ _ => rfl, Array.ext (by simp [Oracles.V.put]) fun j a _ => by
  simp only [Oracles.V.put, Array.getElem_map, Array.getElem_modify]; split
  · subst j; rwa [getElem!_pos o.stack i inside] at same
  · rfl, fun _ => rfl, fun _ y h => ⟨y, h, rfl, rfl, rfl⟩⟩
theorem put_worth : (o.put i z).worth μ = o.worth μ - o.stack[i]!.worth + z.worth := by
  have a : ((o.put i z).stack.toList.map (·.worth)).sum = (o.stack.toList.map (·.worth)).sum - o.stack[i]!.worth + z.worth := by
    have (l : List Stack.V) (i) (h : i < l.length) : ((l.modify i fun _ => z).map (·.worth)).sum = (l.map (·.worth)).sum - l[i].worth + z.worth := by
      induction l generalizing i with
      | nil => simp at h
      | cons y l ih => cases i; (simp; ring); (simp [ih _ (Nat.lt_of_succ_lt_succ h)]; ring)
    simpa [Oracles.V.put, inside] using this o.stack.toList i inside
  have b : (fun x : RowClaim.V => x.worth (o.put i z).stack[x.place.1]!) = fun x => x.worth o.stack[x.place.1]! := funext fun x => by
    rw [put_at inside]; split; swap; rfl
    subst i; simp only [Prod.mk.injEq] at same
    simp only [RowClaim.V.worth, Stack.V.read, Stack.V.entry, same]
  have d : (fun x : TileClaim.V => x.worth (stackRows (o.put i z).stack[x.place.1]!)) = fun x => x.worth (stackRows o.stack[x.place.1]!) := funext fun x => by
    rw [put_at inside]; split; swap; rfl
    subst i; unfold stackRows; rw [(Prod.mk.inj same).1]
  unfold Oracles.V.worth; rw [a, b, d]; simp only [Oracles.V.put]; ring
theorem put_holds {r} : (o.put i z).Holds μ s r ↔
    s.worth μ + o.worth μ + (r + z.worth - o.stack[i]!.worth) = 0 ∧ z.Owes μ o.tie ∧ Others μ o s i :=
  and_congr (by rw [put_worth inside same]; constructor <;> intro e <;> linear_combination e) (put_owes inside)
omit inside same
theorem later_stack {μ' o' s'} (h : o.Later μ s μ' o' s') (i : ℕ) : o'.stack.size = o.stack.size ∧
    (o'.stack[i]!.oracle, o'.stack[i]!.width, o'.stack[i]!.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs) := by
  have size : o'.stack.size = o.stack.size := by simpa using congrArg (·.size) h.stack
  refine ⟨size, ?_⟩
  by_cases a : i < o.stack.size
  · simpa [a, size] using congrArg (·[i]?) h.stack
  · rw [getElem!_neg o.stack i a, getElem!_neg _ i (size ▸ a)]
theorem foldOf_both (a b f x) : foldOf (a ++ b) f x = foldOf a f x + foldOf b f x := by simp [foldOf]
end Readable.Direct
