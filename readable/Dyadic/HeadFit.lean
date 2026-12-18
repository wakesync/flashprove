-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The head's lines and turns are those of KL.Ends.Model. -/
import Dyadic.Fit
import Protocol.Head
namespace Readable.Direct.Dy
set_option linter.unusedSectionVars false
open KL KL.Spec Model Finset Function
variable [M : Bfloat]
abbrev headLines : Axes := embeddingLines
class Headed (E : Ends.Model) : Prop extends Cut E.cut headLines where
  (slots : E.slots = M.slots ∧ 0 < M.slots) (used : E.used = E.vocabulary)
  under : ∀ W e, Ok e → E.under.val W e = if e E.word < E.clear then 1 else 0
instance {n k : ℕ} : Name (axis s!"head_slot{n}" k) "head_slot" := .of_stem "head_slot" (toString n) fun s => by
  have a : "plane".toList = 'p' :: "lane".toList := by decide +kernel
  have b : "head_slot".toList = 'h' :: "ead_slot".toList := by decide +kernel
  have c (l) : ¬"plane".toList <+: "head_slot".toList ++ l := by rw [a, b, List.cons_append, List.cons_prefix_cons]; exact fun h => absurd h.1 (by decide)
  rw [show stem "head_slot" = "head_slot".toList by decide +kernel, stem, String.toList_append, List.find?_cons_of_neg (by simpa only [decide_eq_true_eq] using c _),
    List.find?_cons_of_pos (by exact decide_eq_true (List.prefix_append ..))]
variable (E : Ends.Model) (j : ℕ)
def fewAxis : Axis := let n := E.first (j + 1) - E.first j; axis s!"head_slot{n}" n
instance : Name (fewAxis E j) "head_slot" := by simp only [fewAxis]; infer_instance
variable [X : Fit E] [Z : Headed E]
instance : Stands E.word headLines 44 := ⟨rfl, by
  obtain ⟨-, a, b, c, d, -⟩ := X.cuts.2; have : 0 < E.lines := d ▸ by positivity
  rw [Nat.sub_add_cancel this, ← d, ← Z.part, ← Z.block, ← Z.entry]; simp [headLines, embeddingLines, cutLines, List.extract, Model.lane, axis, mul_assoc]⟩
instance : Stands E.slot [slot] 1 := ⟨rfl, X.rowListed.size _ List.mem_cons_self⟩
/-- Card and row. -/
def seatDict : Dict := [(E.card, X.cardAxes), (E.row, X.rowAxes)]
instance : Listed (seatDict E) [0, 40] ("card" :: spanNames ++ ["pos"]) := have h := X.rowListed
  ⟨by simp [seatDict], ⟨List.cons_sublist_cons.1 h.names.sub, fun a m => h.names.bare a (List.mem_cons_of_mem _ m)⟩,
    fun q m => h.size q (List.mem_cons_of_mem _ m)⟩
theorem rowDict_eq : rowDict E = (E.slot, [slot]) :: seatDict E := rfl
/-- A line of the head at a row of one of the turn's slots. -/
abbrev turnDict : Dict := (E.word, headLines) :: (E.its j, [fewAxis E j]) :: seatDict E
abbrev turnGroups : List Axes := [X.cardAxes, [fewAxis E j], X.rowAxes]
variable {E j}
omit Z in
theorem Fit.prompted : E.prompted = M.terms.prompted := congrArg (·.prompted) X.terms
theorem stands_its (h : j < E.turns) : Stands (E.its j) [fewAxis E j] 43 := ⟨rfl, by
  have := Ends.Model.first_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 h; simp [fewAxis, axis]; omega⟩
theorem seat_perm : (X.cardAxes ++ X.rowAxes).Perm (card :: position) := by
  have := X.axes; rw [X.grouped] at this
  exact List.Perm.cons_inv (a := slot) (List.perm_middle.symm.trans (List.Perm.trans (by simpa [tokens] using this) (.swap ..)))
theorem Spells.turn {D ixs gs} (s : (turnDict E j).tail ⊆ D) (h : Spells D ixs gs) :
    Spells D (.on [E.card] :: .on [E.its j] :: .on [E.row] :: ixs) (turnGroups E j ++ gs) :=
  .one (s (by simp [seatDict])) (.one (s (by simp)) (.one (s (by simp [seatDict])) h))
theorem turns_eq (even : M.terms.prompted.isSome → M.slots % 2 = 0) :
    turns E.atOnce (E.atOnce / 4) = (List.range E.turns).map fun j => (E.first j, fewAxis E j) := by
  have p : E.prompted = M.terms.prompted := congrArg (·.prompted) X.terms
  have f : E.fewer = E.atOnce / 4 := by simp [Ends.Model.fewer, X.plain]
  rw [← f]; clear f
  obtain ⟨s, s0⟩ := Z.slots; have a := X.head.2.2
  by_cases h : M.terms.prompted.isSome
  · have := even h; have v : E.halved := ⟨by omega, a, p ▸ h⟩
    have c : clientSlots = M.slots / 2 := if_pos h
    have two : M.slots / (M.slots / 2) = 2 := Nat.div_eq_of_eq_mul_left (by omega) (by omega)
    have k : 0 < E.cuts (M.slots / 2) := Nat.div_pos (by omega) a
    have e : ceilDiv (M.slots / 2 + E.fewer) E.atOnce = E.cuts (M.slots / 2) := rfl
    simp only [turns, c, Outline.slots, two, Ends.Model.turns, if_pos v, s, e, two_mul, List.range_add, List.map_append,
      List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.append_nil, List.map_map]
    generalize q : E.cuts (M.slots / 2) = n at k
    have first (i) : E.first i = if i < n then (M.slots / 2 + E.fewer) * i / n - E.fewer else
        M.slots / 2 + ((M.slots / 2 + E.fewer) * (i - n) / n - E.fewer) := by
      simp only [Ends.Model.first, if_pos v, s, q, Ends.Model.cutAt]
    congr 1 <;> refine List.map_congr_left fun i m => ?_
    · have m := List.mem_range.1 m
      have : E.first (i + 1) = (M.slots / 2 + E.fewer) * (i + 1) / n - E.fewer := by
        rw [first]; split; · rfl
        obtain rfl : n = i + 1 := by omega
        simp
      simp [fewAxis, this, first i, m]
    · simp [fewAxis, first, add_assoc, Nat.add_sub_add_left]
  · have v : ¬E.halved := fun v => h (p ▸ v.2.2)
    have c : clientSlots = M.slots := if_neg h
    simp [turns, c, Outline.slots, Nat.div_self s0, Ends.Model.turns, if_neg v, s, ceilDiv, Ends.Model.cuts, fewAxis, Ends.Model.first,
      Ends.Model.cutAt]
omit X Z
instance [S : Slotted] : Headed ends where
  toCut := Fit.byCard (E := ends)
  slots := ⟨rfl, S.slots⟩
  used := rfl
  under W e o := by
    obtain ⟨-, a, b, c, d, -⟩ := (Fit.cuts (E := ends)).2; have : 0 < ends.lines := d ▸ by positivity
    exact Ends.Model.under_val (S := ends.alone 1) S.sizes (show e ends.word < ends.lines by have := o ends.word; simp at this; omega)
theorem ends_atOnce : ends.atOnce = max (M.atOnce / positions) 1 := rfl
end Readable.Direct.Dy
