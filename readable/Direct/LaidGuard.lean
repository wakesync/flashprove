-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What the layout reads of the safeguards. -/
import Direct.Laid
import KL.BlockOnto
namespace Readable
open KL Bridge Function Model Finset Klv Allow.GuardRules HashCore.F128
open Ends (Player oneSlot)
section
variable [M : Outline]
attribute [local irreducible] guardLayout

/-- The function's ends have the text's sizes. -/
structure Matches (S : Ends.Model) : Prop where
  (cards : S.cards = 8) (probes : S.body.probes + S.spare = layers + 1) (channels : S.channels = volume channels)
  (lines : S.lines = volume ownedLines) (patterns : S.patterns = M.terms.test.patterns) (manner : S.toManner = M.terms.toManner)
  (vocabulary : S.vocabulary = M.terms.vocabulary)
abbrev guardIn (s : Blocks.Rows) : Spec.Tensors := tensors .guard guardLaid s
/-- The rows of steps on a card, and their length. -/
def stepRows : ℕ := guardLayout.parts[0]!.1
def rowWords : ℕ := guardLayout.parts[0]!.2
theorem entryOf_dense (first rows parts part n cards run c m) : entryOf first rows parts ⟨part, 0, n, c⟩ cards run c m = cellOf first rows parts cards run part (m / (c * n)) (m % (c * n)) := by
  rw [entryOf, Nat.div_div_eq_div_mul, Nat.mod_mul, zero_add, add_comm]
variable (fit : guardFits)
include fit
theorem guard_reads {x} (m : x ∈ guardSpots ++ rawSpots) (s l) (hl : In l (tops x.sizes)) : guardIn s 0 x.name.key l =
    (s (x.kept.entry 8 (2 ^ 20) x.number x.columns.prod (KL.flat (tops x.sizes) l))).valMinAbs := by
  obtain ⟨⟨a, -⟩, ⟨c, -⟩, -⟩ := of_decide_eq_true fit
  have n (x : Spot) (c r) : (x.entry c r).n = x.name := rfl
  have f : guardLaid.find? (·.n = x.name) = some (x.entry 8 (2 ^ 20)) ∧ x.name = ⟨.guard, 0, x.name.key⟩ ∧ x.limb = [] := by
    simp only [guardSpots, rawSpots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> simp [guardLaid, guardSpots, rawSpots, n, c, rawSpot, spot]
  rw [guardIn, tensors, ← f.2.1, Spot.read (List.all_eq_true.1 a x m) f.1, if_pos hl, Spot.cell, f.2.2, Kept.limb_one]
/-- The layout in numbers. -/
theorem guard_form : ∃ columns n c, (guardLayout.first = 0 ∧ guardLayout.parts = [(stepRows, rowWords), (1, columns)] ∧ columns ≤ rowWords) ∧
    (guardLayout.tensors[0]! = ⟨1, 0, (layers + 9) / 8, volume channels⟩ ∧ (layers + 9) / 8 * volume channels ≤ columns) ∧
    (guardLayout.tensors[1]! = ⟨0, 0, n, c⟩ ∧ c = volume guardOracle[1]!.columns ∧ c * n = 64 * M.terms.test.patterns * (volume ownedLines / 8) ∧ 0 < c * n ∧ c * n ≤ stepRows * rowWords) ∧
    rowWords / guardWidth * guardWidth = rowWords ∧ volume guardLines = (layers + 9) / 8 * 8 := by
  obtain ⟨⟨a, -⟩, ⟨c, ⟨m, e⟩⟩, ⟨first, two, one, le⟩, t, -⟩ := of_decide_eq_true fit
  simp only [guardSpots, rawSpots, List.cons_append, List.nil_append, List.all_cons, Bool.and_eq_true, List.forall_mem_cons] at a t
  obtain ⟨x, y, p⟩ := List.length_eq_two.1 two
  have z := (Spot.size a.1).trans (mul_one _); have pos := volume_pos (tops [volume ownedLines, pattern.size, 64])
  have zs := (of_decide_eq_true a.1).1.2
  obtain ⟨-, -, -, ⟨lt, f⟩, -⟩ := of_decide_eq_true a.1; obtain ⟨-, -, ⟨rows, -⟩, -⟩ := of_decide_eq_true a.2.1; obtain ⟨-, -, -, -, -, raw⟩ := of_decide_eq_true a.2.2.1
  obtain ⟨-, -, room⟩ := of_decide_eq_true f
  have lines : volume guardLines = (layers + 9) / 8 * 8 := by simp [volume, guardLines, axis, c, roundUp, ceilDiv]; omega
  have sz (n) (h : n ∈ [volume ownedLines, pattern.size, 64]) : n - 1 + 1 = n := by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 ((congrArg (n ∈ ·) zs).mpr h); exact Nat.sub_add_cancel (volume_pos _)
  simp only [spot, rawSpot] at *
  have r0 := (room guardLayout.tensors[0]! (by simp [show 0 < guardLayout.tensors.length by omega])).2; have r1 := (room guardLayout.tensors[1]! (by simp [lt])).2
  have u : (sizes guardOracle[0]!.rows).prod = volume guardLines := by simp [guardOracle, sizes, volume, probe, axis]
  have v : (sizes guardOracle[0]!.columns).prod = volume channels := rfl
  have raw := (raw (by omega)).2.1
  simp only [tops, List.map, KL.volume_cons, volume_nil, sz _ (.head _), sz _ (.tail _ (.head _))] at z pos
  simp only [guardRows, stepRows, rowWords, p, List.getElem!_cons_zero, List.getElem!_cons_succ, sizes, List.map, axis, List.prod_cons, List.prod_nil, mul_one] at raw one le ⊢
  generalize guardLayout.tensors[0]! = t0, guardLayout.tensors[1]! = t1 at *
  obtain ⟨_, _, n0, _⟩ := t0; obtain ⟨_, _, n, c⟩ := t1; obtain ⟨_, columns⟩ := y
  obtain ⟨⟨rfl, rfl, hc⟩, ⟨rfl, rfl, rfl⟩, -⟩ := t; subst one
  obtain rfl : n0 = (layers + 9) / 8 := by simp only at rows; omega
  simp only [p, Nat.sub_self, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.any_some, decide_eq_true_eq, zero_add, one_mul, max_eq_left le, v] at r0 r1 raw hc z
  have k : c * n = 64 * M.terms.test.patterns * (volume ownedLines / 8) := by
    rw [← hc, e] at z; rw [e, Nat.mul_div_cancel_left _ (by omega)]; change _ * (M.terms.test.patterns * _) = _ at z; linarith
  exact ⟨columns, n, c, ⟨first, rfl, le⟩, ⟨rfl, r0⟩, ⟨rfl, hc, k, by rw [z, ← hc, mul_assoc, mul_comm n] at pos; omega, mul_comm c n ▸ r1⟩, raw.symm, lines⟩
/-- A card's committed rows of steps (0) or words (1), end to end and card after card. -/
def rawAt (s : Blocks.Rows) (i n : ℕ) := s (guardRows.2.entry 8 (2 ^ 20) i rowWords n)
theorem rows_eq : guardRows.2 = ⟨0, 0, guardLayout.rows, [(stepRows, rowWords), (1, rowWords)], [⟨0, 0, stepRows, rowWords⟩, ⟨1, 0, 1, rowWords⟩], none⟩ := by
  obtain ⟨_, _, _, ⟨-, p, le⟩, -⟩ := guard_form fit
  have a : guardLayout.parts[0]! = _ := congrArg (·[0]!) p; have b : guardLayout.parts[1]! = _ := congrArg (·[1]!) p
  simp [guardRows, a, b, le]
theorem raw_spot (key) {i} (h : i < 2) : (rawSpot key i).sizes = [8, [stepRows, 1][i]! * rowWords] ∧ (rawSpot key i).columns.prod = rowWords := by
  obtain ⟨_, _, _, ⟨-, p, le⟩, -, -, e, -⟩ := guard_form fit
  have a : guardLayout.parts[0]! = _ := congrArg (·[0]!) p; have b : guardLayout.parts[1]! = _ := congrArg (·[1]!) p
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp [rawSpot, spot, guardRows, a, b, le, volume, sizes, axis, e, (of_decide_eq_true fit).2.1.1]
theorem raw_columns {i} (h : i < 2) : volume guardRows.1[i]!.columns = rowWords := (raw_spot fit "" h).2
theorem raw_reads {key i n a c} (m : rawSpot key i ∈ rawSpots) (h : i < 2) (e : [stepRows, 1][i]! * rowWords = n) (ha : a < 8) (hc : c < n) (s) :
    guardIn s 0 key [a, c] = (rawAt s i (n * a + c)).valMinAbs := by
  have := guard_reads fit (List.mem_append_right _ m) s [a, c]
  rw [(raw_spot fit key h).1, (raw_spot fit key h).2, e] at this
  simpa [tops, KL.flat, Nat.sub_add_cancel (hc.trans_le' c.zero_le), mul_comm a] using! this (.cons (Nat.le_sub_one_of_lt ha) (.cons (Nat.le_sub_one_of_lt hc) .nil))
theorem word_rows {a c} (ha : a < 8) (hc : c < rowWords) (s) : guardIn s 0 "safeguard/word_rows" [a, c] = (rawAt s 1 (rowWords * a + c)).valMinAbs :=
  raw_reads fit (.tail _ (.head _)) one_lt_two (one_mul _) ha hc s
theorem step_rows {a c} (ha : a < 8) (hc : c < stepRows * rowWords) (s) : guardIn s 0 "safeguard/step_rows" [a, c] = (rawAt s 0 (stepRows * rowWords * a + c)).valMinAbs :=
  raw_reads fit (.head _) two_pos rfl ha hc s
theorem raw_sizes : rawSizes [guardLaid] = (rowWords, stepRows * rowWords) := by
  have a := List.all_eq_true.1 (of_decide_eq_true fit).1.1
  have k {key i} (m : rawSpot key i ∈ rawSpots) (h : i < 2) : KL.volume (KL.tops ((rawSpot key i).groups.getD 1 [])) = [stepRows, 1][i]! * rowWords := by
    have := (of_decide_eq_true (a _ (List.mem_append_right _ m))).1.2.trans (raw_spot fit key h).1
    rw [← List.getD_map (f := fun g => KL.volume (KL.tops g)), this]; rfl
  have n (key i) : (rawSpot key i).name.key = key := rfl
  simpa [rawSizes, rawLength, guardLaid, guardSpots, rawSpots, Spot.entry, spot, n] using And.intro (k (.tail _ (.head _)) one_lt_two) (k (.head _) two_pos)
theorem words_view {i c} (hi : i < (layers + 9) / 8 * 8) (hc : c < volume channels) (s) : let per := (layers + 9) / 8
    guardIn s 0 "safeguard/words" [i, c] = guardIn s 0 "safeguard/word_rows" [i / per, i % per * volume channels + c] := by
  obtain ⟨columns, _, _, ⟨f, p, le⟩, ⟨t, room⟩, -, -, lines⟩ := guard_form fit
  intro per
  have e : volume channels * (i % per) + c < columns := (below (Nat.mod_lt i (by omega)) hc).trans_le room
  rw [mul_comm, word_rows fit (Nat.div_lt_of_lt_mul hi) (e.trans_le le)]
  refine (guard_reads fit (.tail _ (.head _)) s [i, c] (.cons (Nat.le_sub_one_of_lt (lines ▸ hi)) (.cons (Nat.le_sub_one_of_lt hc) .nil))).trans (congrArg (s · |>.valMinAbs) ?_)
  have v : (sizes guardOracle[0]!.columns).prod = volume channels := rfl
  simp [spot, Kept.entry, entryOf, cellOf, rows_eq fit, -List.getElem!_eq_getElem?_getD, v, f, p, t, tops, KL.flat, Nat.sub_add_cancel (hc.trans_le' c.zero_le), mul_comm i, cut_up hc, cut_up (e.trans_le le),
    Nat.mod_one, Nat.mod_eq_of_lt e, Nat.div_eq_of_lt e, Nat.mod_eq_of_lt (e.trans_le le), Nat.div_eq_of_lt (e.trans_le le), per]
theorem steps_view {v p k} (hv : v < volume ownedLines) (hp : p < M.terms.test.patterns) (hk : k < 64) (s) : let m := volume ownedLines / 8
    guardIn s 0 "safeguard/steps" [v, p, k] = guardIn s 0 "safeguard/step_rows" [v / m, 64 * (M.terms.test.patterns * (v % m) + p) + k] := by
  obtain ⟨columns, n, c, ⟨f, parts, le⟩, -, ⟨t, hc, size, -, room⟩, -⟩ := guard_form fit
  obtain ⟨j, d⟩ := (of_decide_eq_true fit).2.1.2
  intro m
  have e : 64 * (M.terms.test.patterns * (v % m) + p) + k < c * n := (below (below (Nat.mod_lt v (by omega)) hp) hk).trans_eq (by rw [size]; ring)
  rw [step_rows fit (Nat.div_lt_of_lt_mul (by omega)) (e.trans_le room)]
  refine (guard_reads fit (.head _) s [v, p, k] (.cons (Nat.le_sub_one_of_lt hv) (.cons (Nat.le_sub_one_of_lt hp) (.cons (Nat.le_sub_one_of_lt hk) .nil)))).trans (congrArg (s · |>.valMinAbs) ?_)
  have : KL.flat (tops [volume ownedLines, pattern.size, 64]) [v, p, k] = c * n * (v / m) + (64 * (M.terms.test.patterns * (v % m) + p) + k) := by
    simp only [tops, List.map, KL.flat, KL.volume_cons, volume_nil, pattern, axis, Nat.sub_add_cancel (hp.trans_le' p.zero_le), size]
    nth_rw 1 [← Nat.div_add_mod v m]; ring
  have u : (sizes guardOracle[1]!.columns).prod = c := hc.symm
  simp only [spot, Kept.entry, rows_eq fit, t, u, this, List.getElem!_cons_zero, entryOf_dense, cut_up e, mul_comm rowWords, cut_up (e.trans_le room), f, parts]; rfl
/-- The raw rows under the names of weights. -/
abbrev rawList (L : Setup) := [Ends.Model.kept "safeguard/word_rows", Ends.Model.kept "safeguard/step_rows"].filterMap fun n => (((Says.Further.widened L).safeguard 0).laid.getD 0 []).find? (·.n = n)
theorem rawList_eq {L : Setup} (hL : L.only .guard = [guardLaid]) : rawList L = rawSpots.reverse.map fun x => Spot.entry { x with name.kind := .weight } 8 (2 ^ 20) := by
  obtain ⟨⟨_, _ | ⟨l, _⟩⟩, _⟩ := L <;> simp only [Layout.only, List.map, reduceCtorEq, List.cons.injEq] at hL
  simp only [rawList, Says.Further.widened, Layout.safeguard, List.map, List.getD_cons_zero, List.filter_append, hL.1, List.map_append, List.find?_append, guardLaid, (of_decide_eq_true fit).2.1.1]
  rfl
theorem raw_onto (pr : (p128 : ℤ) = Spec.prime) {a b} (room : 2 ^ 23 ≤ a + 1 ∧ 8 * guardLayout.rows ≤ b + 1) {L : Setup} (hL : L.only .guard = [guardLaid]) : HoldsAny p128 [a, b] (rawList L) := by
  obtain ⟨⟨f, g⟩, -⟩ := of_decide_eq_true fit
  rw [rawList_eq fit hL]
  exact holdsAny (spots := rawSpots.map fun x => { x with name.kind := .weight }) (rest := []) pr (List.forall_mem_map.2 fun x m => List.all_eq_true.1 f x (List.mem_append_right _ m))
    (by simpa [apart, rawSpots, rawSpot, spot] using g) (List.Perm.swap ..) nofun ⟨by simpa [rawSpots, rawSpot, spot] using room.1, room.2⟩
theorem raw_axes {L : Setup} (hL : L.only .guard = [guardLaid]) : let n := rawSizes (L.only .guard)
    ∀ q ∈ [("safeguard/word_rows", n.1), ("safeguard/step_rows", n.2)], ∃ x ∈ freed (rawList L), x.n = Ends.Model.kept q.1 ∧ KL.tops x.axes = [7, q.2 - 1] := by
  have k {key i} (m : rawSpot key i ∈ rawSpots) (h : i < 2) := (entry_axes (List.all_eq_true.1 (of_decide_eq_true fit).1.1 _ (List.mem_append_right _ m))).trans (congrArg tops (raw_spot fit key h).1)
  rw [hL, raw_sizes fit, rawList_eq fit hL]
  exact List.forall_mem_cons.2 ⟨⟨_, List.mem_filter.2 ⟨.head _, by simp [Spot.entry, rawSpot, spot]⟩, rfl, (k (.tail _ (.head _)) one_lt_two).trans (by simp [tops])⟩,
    List.forall_mem_singleton.2 ⟨_, List.mem_filter.2 ⟨.tail _ (.head _), by simp [Spot.entry, rawSpot, spot]⟩, rfl, k (.head _) two_pos⟩⟩
end
theorem matches_ten [M : Model] (cut : evenlyCut) (v : M.terms.vocabulary = dims.tokens) : Matches ((Ends.Model.ofTen M.settings).at oneSlot M.terms.toManner) :=
  let ⟨a, b, _⟩ := of_decide_eq_true cut; ⟨rfl, rfl, (@Ten.channel_size M.settings.dims).trans a.symm, M.settings.dims.lines_eq.trans b.symm, rfl, rfl, v.symm⟩
theorem matches_every [M : Model] (cut : evenlyCut) (v : M.terms.vocabulary = dims.tokens) (P n) : Matches ((Ends.Model.ofEvery M.settings P n).at oneSlot M.terms.toManner) :=
  let ⟨a, b, c, d, e, f, g⟩ := matches_ten cut v; ⟨a, b, c, d, e, f, g⟩
end Readable
