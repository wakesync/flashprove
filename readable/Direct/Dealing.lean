-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Counted labels are one to one. -/
import Direct.Paging
import Direct.Logic
import Protocol.Hiding.Labels
noncomputable section
open scoped Classical
namespace Readable
open Direct Finset
variable [Setting]
theorem Chunks.listed (y : Chunks) : ∃ a : ℕ → ℕ, (∀ n < y.bounds.prod, a n < y.room ∧ ∀ m < y.bounds.prod, a n = a m → n = m) ∧
    ∀ first e, Chunks.over.V y first e = ∑ n ∈ range y.bounds.prod, y.liveAt n * e (first + a n) n := by
  obtain ⟨u, inv, all⟩ := overAll_digits y.bounds; obtain ⟨v, inv', -⟩ := overAll_digits (y.bounds.map (2 ^ log2 ·))
  have box n (h : n < y.bounds.prod) : InBox (u n) (y.bounds.map (2 ^ log2 ·)) ∧ digits.V ((u n).zip y.bounds) = n := by
    obtain ⟨l, m, rfl⟩ : ∃ l, InBox l y.bounds ∧ digits.V (l.zip y.bounds) = n := by
      by_contra! no
      have := all fun j _ => if j = n then 1 else 0
      rw [overAll_congr (g := fun _ => 0) fun l m => if_neg (no l m)] at this; simp [h] at this
    rw [inv l m]; exact ⟨List.forall₂_map_right_iff.2 (m.imp fun _ _ k => k.trans_le (Nat.le_pow_clog one_lt_two _)), rfl⟩
  let p (l : List ℕ) := (y.masks.map fun x => maskValue x.1 (l.getD x.2 0)).prod
  refine ⟨fun n => digits.V ((u n).zip (y.bounds.map (2 ^ log2 ·))), fun n h => ⟨digitsV_lt (box n h).1, fun m k e => ?_⟩, fun first e => ?_⟩
  · dsimp only at e; rw [← (box n h).2, ← inv' _ (box n h).1, e, inv' _ (box m k).1, (box m k).2]
  refine (all fun j l => p l * e (first + digits.V (l.zip _)) j).trans (sum_congr rfl fun n m => congrArg (· * _) ?_)
  exact .symm ((all fun j l => p l * if j = n then 1 else 0).trans (by simp [mem_range.1 m]))
variable {x : Paged}
theorem Paged.Hot.labels (h : x.Hot) : ∃ label : ℕ → ℕ, ∀ p < x.pages,
    label p < 2 ^ x.bits ∧ ∀ a < 2 ^ x.bits, x.labelIs p a = if a = label p then 1 else 0 := by
  refine ⟨fun p => Nat.ofBits fun b : Fin x.bits => wordAt x.name (2 * (x.bits * p + b) + 0) = 0, fun p lt => ⟨Nat.ofBits_lt_two_pow _, fun a k => ?_⟩⟩
  rw [labelIs, prod_congr rfl (g := fun b => if a.testBit b = decide (wordAt x.name (2 * (x.bits * p + b) + 0) = 0) then 1 else 0) fun b m => ?_, prod_boole]
  · refine if_congr ⟨fun e => Nat.eq_of_testBit_eq fun b => ?_, fun e b m => by rw [e, Nat.testBit_ofBits_lt _ _ (mem_range.1 m)]⟩ rfl rfl
    by_cases c : b < x.bits; · rw [Nat.testBit_ofBits_lt _ _ c, e b (mem_range.2 c)]
    rw [Nat.testBit_ofBits_ge _ _ (not_lt.1 c), Nat.testBit_lt_two_pow (k.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))]
  obtain ⟨u, v⟩ := h p lt b (mem_range.1 m)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  obtain e | e := Nat.mod_two_eq_zero_or_one (a / 2 ^ b) <;> obtain u | u := u <;> simp_all
/-- The members' addresses lie apart, under the blank one. -/
def Paged.Apart (x : Paged) : Prop := x.blank < 2 ^ x.bits ∧ ∀ i < x.members.length, let y := x.members[i]!
  y.1 + y.2.room ≤ x.blank ∧ ∀ j < x.members.length, let z := x.members[j]!; i = j ∨ y.1 + y.2.room ≤ z.1 ∨ z.1 + z.2.room ≤ y.1
theorem Paged.oneToOne (hot : x.Hot) (counted : x.Counted) (apart : x.Apart) (few : x.pages < prime)
    (bits : ∀ i < x.members.length, ∀ n < x.members[i]!.2.bounds.prod, Bit (x.members[i]!.2.liveAt n)) : x.OneToOne := by
  obtain ⟨label, is⟩ := hot.labels; choose a ha over' using Chunks.listed
  let In (y : ℕ × ℕ) := y.1 < x.members.length ∧ y.2 < x.members[y.1]!.2.bounds.prod
  let A (y : ℕ × ℕ) := x.members[y.1]!.1 + a x.members[y.1]!.2 y.2; let T y := In y ∧ x.members[y.1]!.2.liveAt y.2 = 1
  have low y (m : In y) : A y < x.blank := by have := (apart.2 _ m.1).1; have := (ha _ _ m.2).1; dsimp only [A]; omega
  have inj y z (m : In y) (n : In z) (e : A y = A z) : y = z := by
    have := (ha _ _ m.2).1; have := (ha _ _ n.2).1; obtain ⟨i, _⟩ := y; obtain ⟨j, _⟩ := z
    obtain rfl : i = j := ((apart.2 _ m.1).2 _ n.1).resolve_right (by dsimp only [A] at *; omega)
    exact congrArg _ ((ha _ _ m.2).2 _ n.2 (Nat.add_left_cancel e))
  have count b (lt : b < 2 ^ x.bits) (ne : b ≠ x.blank) : #{p ∈ range x.pages | label p = b} = if ∃ y, T y ∧ A y = b then 1 else 0 := by
    have := counted b lt
    rw [if_neg ne, add_zero, sum_congr rfl fun p m => (is p (mem_range.1 m)).2 b lt, sum_boole, Paged.live.V, ← List.ofFn_getElem_eq_map,
      List.sum_ofFn] at this
    have get (i : Fin _) : x.members[i.1] = x.members[i.1]! := (getElem!_pos ..).symm
    refine CharP.natCast_injOn_Iio Direct.F prime (((card_filter_le ..).trans_eq (card_range _)).trans_lt few) (by split <;> decide) ?_
    simp only [eq_comm (b := b), this, over', get]
    have dead (i : Fin _) n (m : n ∈ range _) (no : ¬(T (i, n) ∧ A (i, n) = b)) : x.members[i.1]!.2.liveAt n * (if b = A (i, n) then 1 else 0) = 0 :=
      (bits i i.2 n (mem_range.1 m)).elim (by rw [·, zero_mul]) fun e => by rw [if_neg fun k => no ⟨⟨⟨i.2, mem_range.1 m⟩, e⟩, k.symm⟩, mul_zero]
    split <;> rename_i c
    · obtain ⟨y, m, rfl⟩ := c
      rw [Fintype.sum_eq_single ⟨y.1, m.1.1⟩ (fun i ne => sum_eq_zero fun n k => dead i n k fun u => ne (Fin.ext (congrArg (·.1) (inj _ _ u.1.1 m.1 u.2)))),
        sum_eq_single_of_mem y.2 (mem_range.2 m.1.2) fun n k ne => dead ⟨_, m.1.1⟩ n k fun u => ne (congrArg (·.2) (inj _ _ u.1.1 m.1 u.2))]
      simp [m.2, A, -List.getElem!_eq_getElem?_getD]
    · exact (sum_eq_zero fun i _ => sum_eq_zero fun n k => dead i n k fun u => c ⟨_, u.1, u.2.symm⟩).trans Nat.cast_zero.symm
  let π p : Option (ℕ × ℕ) := if h : ∃ y, T y ∧ A y = label p then some h.choose else none
  have some p y : π p = some y ↔ T y ∧ A y = label p := by
    dsimp only [π]; split <;> rename_i c
    · have := c.choose_spec
      exact Option.some_inj.trans ⟨fun e => e ▸ this, fun u => inj _ _ this.1.1 u.1.1 (this.2.trans u.2.symm)⟩
    · exact ⟨nofun, fun u => (c ⟨_, u⟩).elim⟩
  have one y (m : T y) := (count _ ((low y m.1).trans apart.1) (low y m.1).ne).trans (if_pos ⟨y, m, rfl⟩)
  refine Classical.epsilon_spec (p := fun y : _ × _ => x.Dealt y.1 y.2) ⟨(label, π), is, fun p lt => ?_, fun p lt q lt' ne e => ?_,
    fun p _ y m => ((some p y).1 m).1.1, fun i lt e => ?_⟩
  · simp only [Option.eq_none_iff_forall_ne_some, Ne, some]
    refine ⟨fun no => by_contra fun ne => ?_, fun e y u => (low y u.1.1).ne (u.2.trans e)⟩
    have := count _ (is p lt).1 ne
    rw [if_neg (not_exists.2 no), card_eq_zero, filter_eq_empty_iff] at this; exact this (mem_range.2 lt) rfl
  · obtain ⟨y, u⟩ := Option.ne_none_iff_exists'.1 ne; have v := (some p y).1 u
    exact card_le_one.1 (one y v.1).le p (by simp [lt, v.2]) q (by
      simpa [lt'] using e.elim (fun e => ((some q y).1 (e.symm.trans u)).2.symm) fun e => e.symm.trans v.2.symm)
  rw [over', sum_congr rfl (g := fun n => ∑ p ∈ range x.pages, if π p = .some (i, n) then e (label p) n else 0) fun n m => ?_, sum_comm]
  · refine sum_congr rfl fun p _ => ?_
    rcases k : π p with _ | ⟨j, n⟩; · simp [k]
    have := ((some ..).1 k).1.1.2
    by_cases c : j = i; · subst c; simp [k, this, -List.getElem!_eq_getElem?_getD]
    simp [k, c]
  by_cases t : T (i, n)
  · rw [t.2, sum_congr rfl (g := fun p => (if label p = A (i, n) then 1 else 0) * e (A (i, n)) n) fun p _ => ?_, ← sum_mul, sum_boole, one _ t, Nat.cast_one]
    simp only [some, t, true_and, eq_comm (a := label p)]; split <;> simp [*]
  · simp [some, t, (bits i lt n (mem_range.1 m)).resolve_right fun e => t ⟨⟨lt, mem_range.1 m⟩, e⟩, -List.getElem!_eq_getElem?_getD]
end Readable
