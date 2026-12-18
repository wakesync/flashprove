-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The head's lines and turns are those of KL.Ends.Model. -/
import Direct.Fit
import Protocol.Head
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL KL.Spec Model Finset Function
section
variable [M : Outline] [Lined]
class Topped (E : Ends.Model) : Prop extends Cut E.cut headAxes where
  slots : E.slots = M.slots ∧ 0 < M.slots
  under : ∀ W e, Ok e → E.under.val W e = if e E.word < E.clear then 1 else 0
instance {n k : ℕ} : Name (axis s!"head_slot{n}" k) "head_slot" := .of_stem "head_slot" (toString n) fun s => by
  have a : "plane".toList = 'p' :: "lane".toList := by decide +kernel
  have b : "head_slot".toList = 'h' :: "ead_slot".toList := by decide +kernel
  have c (l) : ¬"plane".toList <+: "head_slot".toList ++ l := by
    rw [a, b, List.cons_append, List.cons_prefix_cons]; exact fun h => absurd h.1 (by decide)
  rw [show stem "head_slot" = "head_slot".toList by decide +kernel, stem, String.toList_append, List.find?_cons_of_neg (by
    simpa only [decide_eq_true_eq] using c _),
    List.find?_cons_of_pos (by exact decide_eq_true (List.prefix_append ..))]
  simp
variable (E : Ends.Model) (j : ℕ)
def fewAxis : Axis := let n := E.first (j + 1) - E.first j; axis s!"head_slot{n}" n
instance : Name (fewAxis E j) "head_slot" := by simp only [fewAxis]; infer_instance
variable [X : EndsFit E] [Z : Topped E]
instance : Stands E.word headAxes 44 := ⟨rfl, by
  obtain ⟨-, a, b, c, d, -⟩ := X.cuts.2; have : 0 < E.lines := d ▸ by positivity
  obtain ⟨_, _, _, _, e, -⟩ := Lined.shape
  rw [Nat.sub_add_cancel this, ← d, ← Z.part, ← Z.block, ← Z.entry]; simp [headAxes, e, List.extract, Model.lane, axis, mul_assoc]⟩
instance : Stands E.slot [slot] 1 := ⟨rfl, X.rowListed.size _ List.mem_cons_self⟩
/-- Card and row. -/
def seatDict : Dict := [(E.card, X.cardAxes), (E.row, X.rowAxes)]
instance : Listed (seatDict E) [0, 40] ("card" :: spanNames ++ ["pos"]) := have h := X.rowListed
  ⟨by simp [seatDict], ⟨List.cons_sublist_cons.1 h.names.sub, fun a m => h.names.bare a (List.mem_cons_of_mem _ m)⟩,
    fun q m => h.size q (List.mem_cons_of_mem _ m)⟩
theorem rowDict_eq : rowDict E = (E.slot, [slot]) :: seatDict E := rfl
/-- A line of the head at a row of one of the turn's slots. -/
abbrev turnDict : Dict := (E.word, headAxes) :: (E.its j, [fewAxis E j]) :: seatDict E
abbrev turnGroups : List Axes := [X.cardAxes, [fewAxis E j], X.rowAxes]
variable {E j}
omit Z in
theorem EndsFit.prompted : E.prompted = M.terms.prompted := congrArg (·.prompted) X.terms
theorem stands_its (h : j < E.turns) : Stands (E.its j) [fewAxis E j] 43 := ⟨rfl, by
  have := Ends.Model.first_lt (Z.slots.1 ▸ Z.slots.2) X.head.2.2 h; simp [fewAxis, axis]; omega⟩
theorem seat_perm : (X.cardAxes ++ X.rowAxes).Perm (card :: position) := by
  have := X.axes; rw [X.grouped] at this
  exact List.Perm.cons_inv (a := slot) (List.perm_middle.symm.trans (List.Perm.trans (by simpa [tokens] using this) (.swap ..)))
theorem Spells.turn {D ixs gs} (s : (turnDict E j).tail ⊆ D) (h : Spells D ixs gs) :
    Spells D (.on [E.card] :: .on [E.its j] :: .on [E.row] :: ixs) (turnGroups E j ++ gs) :=
  .one (s (by simp [seatDict])) (.one (s (by simp)) (.one (s (by simp [seatDict])) h))
theorem turns_fewer (even : M.terms.prompted.isSome → M.slots % 2 = 0) :
    turns E.atOnce E.fewer = (List.range E.turns).map fun j => (E.first j, fewAxis E j) := by
  have p : E.prompted = M.terms.prompted := congrArg (·.prompted) X.terms
  obtain ⟨s, s0⟩ := Z.slots; have a := X.head.2.2
  by_cases h : M.terms.prompted.isSome
  · have := even h; have v : E.halved := ⟨by omega, a, p ▸ h⟩
    have c : clientSlots = M.slots / 2 := if_pos h
    have two : M.slots / (M.slots / 2) = 2 := Nat.div_eq_of_eq_mul_left (by omega) (by omega)
    have k : 0 < E.cuts (M.slots / 2) := Nat.div_pos (by omega) a
    have e : ceilDiv (M.slots / 2 + E.fewer) E.atOnce = E.cuts (M.slots / 2) := by simp [ceilDiv, Ends.Model.cuts]
    simp only [turns, c, two, Ends.Model.turns, if_pos v, s, e, two_mul, List.range_add,
      List.map_append,
      List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.append_nil, List.map_map]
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
    simp [turns, c, Nat.div_self s0, Ends.Model.turns, if_neg v, s, ceilDiv, Ends.Model.cuts, fewAxis,
      Ends.Model.first, Ends.Model.cutAt]
end
variable [M : Model]
class Headed (E : Ends.Model) : Prop extends Topped E where
  (used : E.used = E.vocabulary) (inputs : Readable.volume (features M.settings.code) = E.input.top + 1)
instance namesInputs {K} : Names (features K) ["three", "part", "d0", "d1", "d2", "d3", "d4"] :=
  List.take_append_drop 1 (features K) ▸ inferInstanceAs (Names ((features K).take 1 ++ (features K).drop 1) (_ ++ _))
section
variable {E : Ends.Model} [X : Fit E] [Z : Headed E]
instance : Stands E.input (features M.settings.code) 45 := ⟨rfl, Z.inputs⟩
instance : Stands E.word headLines 44 := inferInstanceAs (Stands E.word headAxes 44)
theorem turns_eq (even : M.terms.prompted.isSome → M.slots % 2 = 0) :
    turns E.atOnce = (List.range E.turns).map fun j => (E.first j, fewAxis E j) :=
  (show E.fewer = 0 by simp [Ends.Model.fewer, X.plain]) ▸ turns_fewer even
end
theorem headed [S : Suits] [Y : Mannered] (used : dims.used = dims.tokens)
    (h : M.settings.width ≤ 24 ∧ 512 ∣ dims.lines ∧ largestDivisor (dims.lines / 256) 20 ≠ 16) : Headed ends := by
  have c : ends.cut = (dims.lines / 512 / largestDivisor (dims.lines / 512) 256, largestDivisor (dims.lines / 512) 256, 16) := by
    have : M.terms.heats = 0 := congrArg (·.heats) Y.manner
    simp only [Ends.Model.cut, ends, Ends.Model.at, this, if_true, Ends.Model.ofTen, h.1, Ten.Dims.cut]
    rw [if_pos ⟨h.2.2, Nat.mod_eq_zero_of_dvd h.2.1⟩]; rfl
  refine { length := rfl, part := c ▸ mul_one _, block := c ▸ mul_one _, entry := c ▸ rfl, lane := rfl, slots :=
    ⟨rfl, S.slots⟩, used, inputs := ?_
           under := fun W e o => ?_ }
  swap
  · have a := Stands.size (v := M.settings.code.axis) (A := (features M.settings.code).take 1)
    have b := Stands.size (v := M.settings.code.column) (A := (features M.settings.code).drop 1)
    rw [← List.take_append_drop 1 (features _), volume_append, a, b]
    show _ = M.settings.code.features * M.settings.code.columns - 1 + 1 - 1 + 1
    have := Ten.Dims.sizes.1
    cases M.settings.code <;> simp [Ten.Coding.features, Ten.Coding.columns] <;> omega
  · obtain ⟨-, a, b, c, d, -⟩ := (Agrees.cuts (E := ends)).2; have : 0 < ends.lines := d ▸ by positivity
    have lt : e ends.word < ends.lines := by have := o ends.word; simp at this; omega
    obtain ⟨k, h | h⟩ := S.sizes; exacts [Ends.Model.under_val (S := ends.alone k) h lt, Ends.Model.under_val h lt]
theorem ends_atOnce [S : Suits] [Y : Mannered] (h : 32 ≤ M.spans) : ends.atOnce = max (23 * 1024 / positions) 1 := by
  have : M.terms.heats = 0 := congrArg (·.heats) Y.manner
  have p : positions = 32 * M.spans := by rw [positions, position_eq]; exact mul_comm M.spans 32
  simp only [ends, Ends.Model.at, Ends.Model.ofTen, Ends.Model.ofPair, this, S.longest, p]
  obtain h | h := h.eq_or_lt
  · simp [← h]
  · simp [h, ← Nat.div_div_eq_div_mul]
end Readable.Direct
