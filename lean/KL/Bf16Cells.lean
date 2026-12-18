-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Cells.lean: loose settings of one sum name the same cell, and strict ones the same side. -/
import KL.Bf16Same
namespace KL.Bf16.Entry
open Spec Lin Finset
variable {b b' : ℕ → ℤ} {E : Entry} {S : ℚ}

theorem Loose.stored (s : E.shape = .store) (ok : E.ok) (h : E.Loose b S) : ∃ j i, State b 30 7 j ∧ State b 37 7 i ∧ let x := S / (1 / 2 ^ 134 * 16 ^ (8 * j + i)); let c := Store.reading.edge.val b - b 1
    b 28 + b 29 = 1 ∧ 8 * j + i = 63 ∧ (b 1 = 0 ∧ c = 1020 ∧ 1020 ≤ ⌊x⌋ ∨ b 1 = 1 ∧ c = -1021 ∧ ⌊x⌋ < -1020) ∨
    b 28 + b 29 = 0 ∧ ⌊x⌋ = c ∧ (-4096 ≤ c ∧ c < 4096) ∧ (256 ≤ c ∨ c < -256 ∨ 8 * j + i = 0) ∧ (8 * j + i = 63 → -1020 ≤ c ∧ c < 1020) ∧ (E.Strict b S → b 1 = ⌊2 * x⌋ - 2 * c) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Store.reading := by rw [cell, s]; rfl
  have sd : E.cell.side.val b = b 1 := by simp [is, Store.reading]
  rw [is] at c
  have side := c.1 1 (by decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok (sd ▸ side)
  have a1 := p.upper; have a2 := p.lower
  obtain ⟨j, i, hj, hi, cut⟩ := Store.cut c.1 c.2
  have bd : E.boundary b = Store.reading.edge.val b * (1 / 2 ^ 134 * 16 ^ (8 * j + i)) := by
    simp only [boundary, scale, is, show Store.reading.line = 0 from rfl, show Store.reading.edgeUnit = 0 from rfl]; generalize Store.reading.edge.val b = y
    simp only [Store.reading, hj.pick, hi.pick, Lin.val_zero]; push_cast; rw [pow_add, pow_mul, pow_mul]; ring
  refine ⟨j, i, hj, hi, cut.imp ?_ ?_⟩
  · rintro ⟨o, rfl, rfl, u, v⟩
    have x := p.above; have y := p.below
    rw [bd, sd, show Store.reading.edge.val b = 1020 - 2040 * b 1 by omega] at x y
    refine ⟨o, rfl, side.imp (fun k => ⟨k, by omega, ?_⟩) fun k => ⟨k, by omega, ?_⟩⟩
    · rw [Int.le_floor, le_div_iff₀ (by positivity)]; have := x k; rw [k] at this; push_cast at this ⊢; linarith
    · rw [Int.floor_lt, div_lt_iff₀ (by positivity)]; have := y k; rw [k] at this; push_cast at this ⊢; linarith
  rintro ⟨outer, f, hf, -, -, -, d4, d5, d6⟩
  have hh := (of_decide_eq_true ok).2.2.2.2.1 s
  have o : E.cell.outer.val b = 0 := by simpa [is, Store.reading] using outer
  simp only [Entry.rooms, s, List.forall_mem_cons, val_never, val_plane] at rooms
  have rows : ∀ k, ∀ x ∈ ((List.range 7).map (fun i => among 30 7 (· = i)) ++ [plane 36 - E.cell.outer])[k]?, x.val b = if k = j then 1 else 0 := fun k x m => by
    have : k < 8 := by simpa using (List.getElem?_eq_some_iff.1 m).1
    have last : b 36 = _ := hj.2 6 (by omega)
    interval_cases k <;> cases m <;> simp [State.among hj, o, last, @eq_comm _ j]
  have a : (state 30 7 + ((E.high / 8 : ℕ) + 1 : ℤ) * E.cell.outer).val b = j := by simp [State.state hj, o]
  have := hj.1; have := hi.1
  have u1 := under_val a1 a rows (.inl (by simp; omega)) rooms.1
  have u2 := under_val a1 a rows (.inl (by simp; omega)) rooms.2.1
  have u3 := under_val a2 (State.state hi) (fun k x m => by
    obtain ⟨m, rfl⟩ := List.getElem?_eq_some_iff.1 m; simp [State.among hi, eq_comm]) (by simp; omega) rooms.2.2.1
  have u4 := rooms.2.2.2.1
  simp only [val_plane, Lin.val_zero] at u1 u2 u3
  have q := p.cut (sd ▸ side) (level := 8 * j + i) (c := Store.reading.edge.val b - b 1) (x := S) (by rw [u2, u3] at u4; split_ifs at u1 u4 <;> omega) (u := 1 / 2 ^ 134 * 16 ^ (8 * j + i)) (by
    rw [is, zpow_sub₀ two_ne_zero, zpow_mul, ← zpow_natCast 16, zpow_natCast 2, show Store.reading.unit = 134 from rfl]; push_cast; ring) (by rw [bd, sd]; push_cast; ring)
  exact ⟨outer, q.1, by interval_cases f <;> omega, by interval_cases f <;> omega, by omega, sd ▸ q.2⟩
theorem Loose.stores (s : E.shape = .store) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : b' 0 = b 0 ∧ Alike b b' 2 42 ∧ (E.Strict b S → E.Strict b' S → b' 1 = b 1) := by
  obtain ⟨j, i, hj, hi, p⟩ := h.stored s ok
  obtain ⟨j', i', hj', hi', p'⟩ := h'.stored s ok
  have c := h.laid.cell; have c' := h'.laid.cell; rw [cell, s] at c c'
  have := hj.1; have := hi.1; have := hj'.1; have := hi'.1
  have := level_same (x := S) (u := 1 / 2 ^ 134) (k := 8 * j + i) (l := 8 * j' + i') (.inr rfl) rfl rfl (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ : j' = j ∧ i' = i := by omega
  have d := Store.digits c.1 c.2; have d' := Store.digits c'.1 c'.2; have := d.1.spell 0 12; have := d'.1.spell 0 12
  have e : b' 0 = b 0 ∧ spell (Store.digit (Store.bare b')) 0 12 = spell (Store.digit (Store.bare b)) 0 12 := by
    rcases c.1 0 (by decide) with k | k <;> rcases c'.1 0 (by decide) with k' | k' <;> rw [k] at d <;> rw [k'] at d' <;> omega
  exact ⟨e.1, Store.same c.1 c.2 c'.1 c'.2 e.1 ((State.alike hj hj').trans (State.alike hi hi')) fun k hk => alike_of d.1 d'.1 0 12 e.2 le_rfl k k.zero_le hk,
    fun t t' => by simp only [t, t', forall_const] at p p'; omega⟩

theorem Loose.decayed (s : E.shape = .decay) (ok : E.ok) (h : E.Loose b S) {j i} (hj : State b 19 20 j) (hi : State b 39 7 i) (dead : 18 ≤ j → spell b 1 8 = 0 ∧ i = 0 ∧ b 0 = if j = 20 then 1 else 0) :
    let c := ⌊S / (1 / 256)⌋; if j < 18 then E.Cut b S S (1 / 256) (spell b 1 8 + 2 ^ 8 * (8 * j + i)) else if j = 18 then 36864 ≤ c else if j = 19 then 0 ≤ c else c < 0 := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Decay.reading := by rw [cell, s]; rfl
  have side : E.cell.side.val b = b 0 := by simp [is, Decay.reading]
  have bit := side ▸ c.1 0 (by rw [is]; decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok bit
  have z : b 38 = _ := hj.2 19 (by omega)
  have line : E.boundary b = ((2048 * if j < 19 then j else 0) + 256 * i + spell b 1 8 + b 0 - b 38 : ℤ) / 256 := by
    simp [boundary, is, Decay.reading, hj.pick, State.state hi]; norm_num
  have x := p.above; have y := p.below; have := hj.1
  intro c; split_ifs with m m' m''
  · have hh := (of_decide_eq_true ok).2.2.2.2.2.1 s
    simp [Entry.rooms, s, is, Decay.reading, State.among hj, State.among p.upper, show ¬18 ≤ j by omega] at rooms
    exact p.cut bit (level := 0) (by omega) (by rw [is, show Decay.reading.unit = 8 from rfl]; norm_num) (by rw [line, side, z, if_pos (by omega), if_neg (by omega)]; push_cast; ring)
  all_goals obtain ⟨u, rfl, v⟩ := dead (by omega); rw [line, side, u, v, z] at x y
  · subst m'; rw [Int.le_floor]; norm_num at x ⊢; linarith
  · subst m''; rw [Int.le_floor]; norm_num at x ⊢; linarith
  · obtain rfl : j = 20 := by omega
    rw [Int.floor_lt]; norm_num at y ⊢; linarith
theorem Loose.decays (s : E.shape = .decay) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) (m : E.cell.masked.val b' = E.cell.masked.val b) : Alike b b' 1 45 ∧ (E.Strict b S → E.Strict b' S → b' 0 = b 0) := by
  have c := h.laid.cell; have c' := h'.laid.cell; rw [cell, s] at c c'
  obtain ⟨j, i, hj, hi, d, w⟩ := Decay.states c.1 c.2
  obtain ⟨j', i', hj', hi', d', w'⟩ := Decay.states c'.1 c'.2
  have p := h.decayed s ok hj hi d; have p' := h'.decayed s ok hj' hi' d'
  have := hj.1; have := hi.1; have := hj'.1; have := hi'.1; have := c.1.spell 1 8 (by decide); have := c'.1.spell 1 8 (by decide)
  simp only [Cut, cell, s, Shape.reading, Decay.reading, State.among hj, State.among hj', decide_eq_true_eq, val_plane] at m p p'
  obtain ⟨rfl, rfl, e⟩ : j' = j ∧ i' = i ∧ spell b' 1 8 = spell b 1 8 := by split_ifs at p p' <;> omega
  refine ⟨(Alike.trans (n := 18) (fun k a _ => ?_) (State.alike hj hj')).trans (State.alike hi hi'), fun t t' => by simp only [t, t', forall_const] at p p'; split_ifs at p p' <;> omega⟩
  have := List.map_inj_left.1 ((w' 0).trans (e ▸ (w 0).symm)) k (List.mem_range.2 (by omega))
  rwa [if_neg (by omega), if_neg (by omega)] at this

open Gate
/-- A cell's width, and where the cells are counted from. -/
def wide (j i : ℕ) : ℚ := if j < 4 then 1 / 2 ^ 144 * 16 ^ (8 * j + i) else if j < 8 then 1 / 16 * 16 ^ (8 * (j - 4) + i) else if beside (piece j) then 1 / 2 ^ 16 else 1 / 256
set_option synthInstance.maxSize 2000 in
theorem wide_is : ∀ j < 50, ∀ i < 9, (2 : ℚ) ^ (4 * (levels j + (if i < 8 then i else 0 : ℕ)) - 144 : ℤ) = wide j i ∧ (j < 8 → (scales j : ℚ) / 2 ^ 180 * 16 ^ i * 2 ^ 11 = wide j i ∧
    4096 * wide j i ≤ (if j < 4 then 1 / 256 else 2 ^ 132) ∧ (4 ≤ j → 1 / 16 ≤ wide j i)) ∨ ¬(j < 8 ∧ i < 8 ∨ 10 ≤ j ∧ i = 8) := by decide +kernel
set_option exponentiation.threshold 300 in
theorem Loose.gated (s : E.shape = .gate) (ok : E.ok) (h : E.Loose b S) {j i} (F : Facts b j i) : let c := ⌊S / (1 / 256)⌋; let a := (Gate.segment j i).start + spell b 18 10
    if j < 4 then (-1 ≤ c ∧ c ≤ 0) ∧ E.Cut b S S (wide j i) (spell b 2 12 - 4096 * b 14) else if j < 8 then (4097 ≤ c ∧ c ≤ 2 ^ 140) ∧ E.Cut b S (S - 1 / 256) (wide j i) (spell b 2 12)
    else if j = 8 then 2 ^ 140 < c else if j = 9 then c < -25345 else c = a ∧ E.Cut b S S (wide j i) (if beside (piece j) then 256 * a + spell b 2 12 else a) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Gate.reading := by rw [cell, s]; rfl
  rw [is] at c
  obtain ⟨hj, hi, step, sign, small, -, -, low, coarse, fine, offset⟩ := F
  have b0 := c.1 0 (by decide); have b1 := c.1 1 (by decide); have b14 := c.1 14 (by decide); have o := c.1.spell 18 10 (by decide); have l0 := c.1.spell 2 12 (by decide)
  have side : E.cell.side.val b = b 0 + b 1 := by simp [is, reading]
  have bit : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1 := by
    rw [side]; rcases fine with k | k | k; exacts [by have := coarse.1 (.inl (by omega)); omega, by have := coarse.1 (.inr k); omega, by omega]
  obtain ⟨k1, k2, p⟩ := h.placed ok bit
  have := hj.1; have := hi.1; have l2 := p.lower.1
  have fl (m : j ≠ 8 ∧ j ≠ 9) {x u : ℚ} {c : ℤ} := p.cut (x := x) (c := c) (u := u) (level := levels j + if i < 8 then i else 0) bit (by
    have y := h.laid.1.spell E.room 6 (by simp [width, Entry.k1, is, reading])
    simp [Entry.rooms, s, is, reading, level, Gate.is, State.among hj, hj.pick, hi.pick, p.upper.pick, State.state p.lower, m] at rooms
    have : levels j ≤ 63 := by unfold levels; split_ifs <;> omega
    clear * - rooms this y l2; split_ifs at * <;> omega)
  have up := p.above; have down := p.below
  simp only [boundary, scale, is, reading, Gate.low, Gate.high, Gate.is, val_add, val_sub, val_mul, val_plane, val_number, State.among hj, hj.pick, hi.pick, decide_eq_true_eq] at fl up down
  clear p rooms side bit c
  by_cases m : j < 8
  · rw [if_pos m] at step; rw [if_pos (by omega)] at offset
    obtain ⟨w, t⟩ := (wide_is j (by omega) i (by omega)).resolve_right (by omega)
    obtain ⟨t, most, least⟩ := t m
    have pos : 0 < wide j i := w ▸ by positivity
    replace fl := @fun x c => fl (by omega) (x := x) (c := c) (by exact_mod_cast w)
    simp only [starts, m, step, coarse.1 (.inl (by omega)), show spell b 18 10 = 0 by omega, show j < 9 by omega, show j ≠ 8 by omega, if_true, if_false, and_true, true_and, Int.le_floor, Int.floor_le_iff] at fl low ⊢
    by_cases m' : j < 4 <;> simp only [m', ← not_lt (a := j) (b := 4), not_true, not_false_iff, if_true, if_false, forall_const] at fl most least ⊢
    · have f := fl (x := S) (c := spell b 2 12 - 4096 * b 14) (by rw [← t]; push_cast; ring)
      have g := (floor_within (lo := -4096) (hi := 4096) pos f.1).imp (· (by omega)) (· (by omega))
      exact ⟨by push_cast at g ⊢; constructor <;> linarith [g.1, g.2], f⟩
    · have f := fl (x := S - 1 / 256) (c := spell b 2 12) (by rw [← t, sign (by omega)]; push_cast; ring)
      have g := (floor_within (lo := 256) (hi := 4096) pos f.1).imp (· (by rw [if_pos (by omega)] at low; omega)) (· (by omega))
      exact ⟨by push_cast at g ⊢; constructor <;> linarith [g.1, g.2], f⟩
  have t := sign (by omega)
  by_cases m' : j < 10
  · rw [if_neg m, if_pos m'] at step; rw [if_pos m'] at offset
    obtain ⟨z, y, z'⟩ : b 0 = 0 ∧ spell b 2 12 = 0 ∧ spell b 18 10 = 0 := by omega
    subst step
    obtain rfl | rfl : j = 8 ∨ j = 9 := by omega
    · norm_num [starts, scales, z, z', y, t, coarse.1 (.inl (by omega)), Int.lt_floor_iff] at up ⊢; linarith
    · norm_num [starts, scales, z, z', y, t, coarse.2 rfl, Int.floor_lt] at down ⊢; linarith
  rw [if_neg m, if_neg m'] at step
  have mid := ((table j (by omega) (by omega)).2.2 i (by omega) step.1 step.2).2.2.2
  have w := ((wide_is j (by omega) 8 (by omega)).resolve_right (by omega)).1
  simp only [starts, wide, Gate.segment, Piece.segment, m, t, show ¬i < 8 by omega, show ¬j < 4 by omega, show ¬j < 9 by omega, show 10 ≤ j by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, if_false,
    false_and, true_and, and_false, ne_eq, not_false_iff, forall_const, false_or, lt_self_iff_false] at fl low fine coarse w ⊢
  replace fl := @fun x c => fl (x := x) (c := c) (by exact_mod_cast w)
  split_ifs at fl mid ⊢ with q
  · have e : (scales j : ℚ) * (Gate.step i).2 = 2 ^ 153 := by exact_mod_cast mid.2.2
    have f := fl (x := S) (c := 256 * ((piece j).first + 64 * (Gate.step i).1 + spell b 18 10) + spell b 2 12) (by rw [coarse.1 q]; push_cast; linear_combination (-(spell b 2 12 + b 0) / 2 ^ 169 : ℚ) * e)
    have := Int.floor_div_natCast (S / (1 / 2 ^ 16)) 256
    rw [show ⌊S / (1 / 2 ^ 16)⌋ = _ from f.1, show S / _ / _ = S / (1 / 256) by push_cast; ring] at this
    exact ⟨by omega, f⟩
  · have f := fl (x := S) (c := (piece j).first + 64 * (Gate.step i).1 + spell b 18 10) (by rw [(fine.resolve_left q).1, (fine.resolve_left q).2]; push_cast; ring)
    exact ⟨f.1, f⟩
def keys : List (ℕ × ℕ) := (List.range 50 ×ˢ List.range 22).filter fun q => 10 ≤ q.1 ∧ 8 ≤ q.2 ∧ (piece q.1).has (step q.2).1
theorem keys_apart : (keys.map fun q => Gate.segment q.1 q.2).Nodup := by decide +kernel
theorem Loose.keyed (s : E.shape = .gate) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) {j i j' i'} (F : Facts b j i) (F' : Facts b' j' i') : j' = j ∧ i' = i := by
  have c := h.laid.cell.1; have c' := h'.laid.cell.1; rw [cell, s] at c c'
  have p := h.gated s ok F; have p' := h'.gated s ok F'
  have far {b j i} (F : Facts b j i) (m : 10 ≤ j) : (j, i) ∈ keys ∧ Gate.segment j i ∈ segments ∧ let x := (Gate.segment j i).start; let y := x + (Gate.segment j i).length
      x + spell b 18 10 < y ∧ -25345 ≤ x ∧ (y ≤ -1 ∨ 1 ≤ x) ∧ y ≤ 4097 := by
    have st := F.step; have o := F.offset; have := F.upper.1; have := F.lower.1
    rw [if_neg (by omega)] at st o; rw [if_neg (by omega)] at st
    have t := (table j (by omega) m).2.2 i (by omega) st.1 st.2
    exact ⟨by simp [keys, st]; omega, t.1, by simp only [Gate.segment, Piece.segment]; omega, (segments_apart _ t.1).1, t.2.1, t.2.2.1⟩
  have a := fun m => (far F m).2.2; have a' := fun m => (far F' m).2.2; have st := F.step; have st' := F'.step
  have := c.spell 18 10 (by decide); have := c'.spell 18 10 (by decide); have l := F.low; have l' := F'.low
  dsimp only at p p' a a' l l'
  have : j < 4 ∧ j' < 4 ∨ (¬j < 4 ∧ j < 8) ∧ ¬j' < 4 ∧ j' < 8 ∨ j = 8 ∧ j' = 8 ∨ j = 9 ∧ j' = 9 ∨ 10 ≤ j ∧ 10 ≤ j' := by
    clear l l' st st'; generalize ite (beside _ = true) _ _ = x at p; generalize ite (beside _ = true) _ _ = y at p'; split_ifs at p p' <;> omega
  rcases this with ⟨u, v⟩ | ⟨u, v⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, v⟩
  iterate 2
    have := F.small; have := F'.small; have := F.sign; have := F'.sign; have := c 14 (by decide); have := c' 14 (by decide)
    simp only [wide, u, v, if_true, if_false, show j < 8 by omega, show j' < 8 by omega, true_and] at p p' st st' l l'; clear a a'
    have := level_same (.inr rfl) p.2.1 p'.2.1 (by clear l'; split_ifs at l <;> omega) (by clear l; split_ifs at l' <;> omega); omega
  iterate 2 exact ⟨rfl, st'.trans st.symm⟩
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at p p'
  exact Prod.ext_iff.1 (List.inj_on_of_nodup_map keys_apart (far F' v).1 (far F u).1 (((segments_apart _ (far F' v).2.1).2 _ (far F u).2.1).resolve_right (by omega)))
theorem Loose.gates (s : E.shape = .gate) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : Alike b b' 2 96 ∧ (E.Strict b S → E.Strict b' S → Alike b b' 0 2) := by
  have c := h.laid.cell; have c' := h'.laid.cell; rw [cell, s] at c c'
  obtain ⟨j, i, F⟩ := facts c.1 c.2
  obtain ⟨j', i', F'⟩ := facts c'.1 c'.2
  obtain ⟨rfl, rfl⟩ := h.keyed s ok h' F F'
  have p := h.gated s ok F; have p' := h'.gated s ok F'; have f := F.fine; have f' := F'.fine
  simp only [Cut, cell, s, Shape.reading, reading, val_add, val_plane] at p p'
  refine ⟨And.elim (And.elim (F.same F' c.1 c'.1) ·) ?_, fun t t' => F.sides F' ?_⟩ <;> by_cases q : beside (piece j') <;> simp only [q, and_true, Bool.false_eq_true, and_false, false_or, if_true, if_false] at p p' f f'
  iterate 2
    have := c.1.spell 18 10 (by decide); have := c'.1.spell 18 10 (by decide); have := c.1.spell 2 12 (by decide); have := c'.1.spell 2 12 (by decide); have := F.sign; have := F'.sign; have o := F.offset; have o' := F'.offset
    split_ifs at p p' o o' <;> omega
  all_goals
    have := (F.coarse.1 <| .inl ·); have := (F'.coarse.1 <| .inl ·); have := F.coarse.2; have := F'.coarse.2
    simp only [t, t', forall_const] at p p'; split_ifs at p p' <;> omega
end KL.Bf16.Entry
