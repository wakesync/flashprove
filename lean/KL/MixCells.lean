-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixCells.lean: loose squares, sigmoids, signs and floors hold their values, and name one cell. -/
import KL.Bf16Cells
import KL.Bf16Fit
namespace KL.Bf16
open Spec Lin Finset
variable {b b' : ℕ → ℤ} {E : Entry} {S : ℚ} {j i : ℕ}
theorem half_floor (x u : ℚ) : ⌊x / (u / 2)⌋ / 2 = ⌊x / u⌋ := by
  have := Int.floor_div_natCast (x / (u / 2)) 2; rw [show x / (u / 2) / (2 : ℕ) = x / u by push_cast; ring] at this; exact this.symm
namespace Logistic
theorem ends : (knot 0).start = -720897 ∧ (knot 0).width = 1 ∧ (knot most).start = 147456 ∧ (knot most).width = 1 ∧ knots.length = most + 1 ∧ ∀ j < most, (knot (j + 1)).start = (knot j).start + (knot j).width := by decide +kernel
theorem apart {j k} (h : j < k) (l : k ≤ most) : (knot j).start + (knot j).width ≤ (knot k).start := by
  induction k, h using Nat.le_induction with
  | base => exact (ends.2.2.2.2.2 j l).ge
  | succ k _ ih => have := ends.2.2.2.2.2 k l; have := ih (by omega); omega
theorem found {c : ℤ} (l : j ≤ most) (h : (knot j).start ≤ c ∧ c < (knot j).start + (knot j).width) : knots.find? (fun k => c < k.start + k.width) = some (knot j) := by
  have n := ends.2.2.2.2.1
  refine List.find?_eq_some_iff_getElem.2 ⟨decide_eq_true h.2, j, by omega, (List.getD_eq_getElem ..).symm, fun k m => ?_⟩
  have := apart m l; rw [knot, List.getD_eq_getElem _ _ (by omega)] at this; simp; omega
theorem cover {c : ℤ} (h : -720897 ≤ c ∧ c ≤ 147456) : ∃ j ≤ most, (knot j).start ≤ c ∧ c < (knot j).start + (knot j).width := by
  have e := ends
  have (k) (l : k ≤ most) (m : c < (knot k).start + (knot k).width) : ∃ j ≤ most, (knot j).start ≤ c ∧ c < (knot j).start + (knot j).width := by
    induction k with
    | zero => exact ⟨0, l, by omega, m⟩
    | succ k ih => exact if q : _ then ⟨_, l, q, m⟩ else ih (by omega) (by have := e.2.2.2.2.2 k l; omega)
  exact this _ le_rfl (by omega)
/-- Both factors keep their signs, and the parabola rises to at most 1. -/
theorem tame : ∀ j ≤ most, let k := knot j; let w : ℤ := 2 * (k.width - 1); k.halvings ≤ 175 ∧ 0 ≤ k.a ∧ (0 ≤ k.e ∧ 0 ≤ k.b ∨ k.e ≤ 0 ∧ k.a + k.b + 2 * w ≤ 0) ∧ k.e * ((k.a + w) * (k.b + w)) ≤ 2 ^ k.halvings := by decide +kernel
end Logistic
open Logistic in
theorem logistic_is (x) : Grid 175 (logistic x) ∧ 0 ≤ logistic x ∧ logistic x ≤ 1 := by
  obtain ⟨j, l, h⟩ := cover (c := max (-720897) (min ⌊2 ^ 13 * x⌋ 147456)) (by omega)
  simp only [logistic, found l h, Option.elim, Knot.value]
  obtain ⟨p, a, s, t⟩ := tame j l
  generalize max (-720897) _ = c at h ⊢; generalize knot j = k at *
  obtain ⟨m, rfl⟩ := Int.le.dest h.1; obtain ⟨n, hn⟩ := Int.le.dest (show (m : ℤ) ≤ k.width - 1 by omega)
  rw [← hn] at s t; rw [add_sub_cancel_left]
  have z : 0 ≤ k.e * ((k.a + 2 * m) * (k.b + 2 * m)) ∧ 0 ≤ k.e * (k.a + k.b + 4 * m + 2 * n) := s.elim (fun s => have := s.1; have := s.2; ⟨by positivity, by positivity⟩)
    fun s => ⟨mul_nonneg_of_nonpos_of_nonpos s.1 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)), mul_nonneg_of_nonpos_of_nonpos s.1 (by omega)⟩
  have := mul_nonneg z.2 (Int.natCast_nonneg n)
  exact ⟨.mono ⟨k.e * ((k.a + 2 * m) * (k.b + 2 * m)), by push_cast; rfl⟩ p, div_nonneg (by exact_mod_cast z.1) (by positivity), (div_le_one (by positivity)).2 (by exact_mod_cast (show k.e * ((k.a + 2 * m) * (k.b + 2 * m)) ≤ 2 ^ k.halvings by linarith))⟩
theorem logistic_zero : logistic 0 < 1 := by decide +kernel
namespace Entry
theorem Loose.either (s : E.shape = .either) (ok : E.ok) (h : E.Loose b S) : (b 0 = if S < 0 then 1 else 0) ∧ E.zero.val b = if S = 0 then 1 else 0 := by
  have c := h.laid.cell.1 0 (by simp [cell, s, Shape.reading]); have sd : E.cell.side.val b = b 0 := by simp [cell, s, Shape.reading]
  obtain ⟨k1, k2, p⟩ := h.placed ok (sd ▸ c)
  rw [show E.boundary b = 0 by simp [boundary, cell, s, Shape.reading], sub_zero] at p
  exact ⟨c.elim (fun c => by rw [c, if_neg (p.above (sd ▸ c)).not_gt]) fun c => by rw [c, if_pos (p.below (sd ▸ c))], by simp [zero, State.among p.upper, p.zero]⟩
theorem Loose.counted (s : E.shape = .whole) (ok : E.ok) (h : E.Loose b S) : ∃ j, State b 15 3 j ∧ E.Cut b S S (1 / 2) (2 * (spell b 2 13 + if j < 2 then (8192 * j : ℤ) else 8192 * (j - 4)) + b 1) := by
  have c := h.laid.cell; have is : E.cell = Count.reading := by rw [cell, s]; rfl
  have sd : E.cell.side.val b = b 0 := by simp [is, Count.reading]
  have side := sd ▸ c.1 0 (by rw [is]; decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  rw [is] at c
  obtain ⟨j, hj⟩ := hot_state c.1 le_rfl (c.2 _ (.head _))
  exact ⟨j, hj, p.cut side (level := 0) (by have := (of_decide_eq_true ok).2.2.1.2.2.2.1 s; omega) (by rw [is, show Count.reading.unit = 1 from rfl]; norm_num) (by simp [boundary, is, Count.reading, Count.floor, hj.pick]; ring)⟩
theorem Loose.whole (s : E.shape = .whole) (ok : E.ok) (h : E.Loose b S) : Within S 14 ∧ E.cell.size.val b = ⌊S + 1 / 2⌋ ∧ (E.cell.highest.val b = 0 ∧ Within S 13 ∨ E.cell.highest.val b = 1 ∧ ¬Within S 13) := by
  obtain ⟨j, hj, p, -⟩ := h.counted s ok
  have c := h.laid.cell.1; rw [cell, s] at c
  have := c.spell 2 13 (by decide); have := c 1 (by decide); have := hj.1; have x : b 15 = _ := hj.2 0 (by omega); have y : b 16 = _ := hj.2 1 (by omega)
  have w (k : ℕ) := within_floor (x := S) (u := -1) k; have q := half_floor (S + 1 / 2) 1
  rw [show (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 by norm_num, p] at w; rw [add_div, div_self (by norm_num), Int.floor_add_one, p, div_one] at q
  have u : Within S 14 ↔ _ := w 15; have v : Within S 13 ↔ _ := w 14
  simp only [cell, s, Shape.reading, Count.reading, Count.floor, val_add, val_plane, val_number, hj.pick, u, v, ← q, x, y]; omega
theorem Loose.wholes (s : E.shape = .whole) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : Alike b b' 1 17 ∧ (E.Strict b S → E.Strict b' S → b' 0 = b 0) := by
  obtain ⟨j, hj, p, t⟩ := h.counted s ok
  obtain ⟨j', hj', p', t'⟩ := h'.counted s ok
  have c := h.laid.cell.1; have c' := h'.laid.cell.1; rw [← p] at t; rw [← p'] at t'; rw [cell, s] at c c' t t'
  have := c.spell 2 13 (by decide); have := c 1 (by decide); have := hj.1; have := c'.spell 2 13 (by decide); have := c' 1 (by decide); have := hj'.1
  obtain ⟨rfl, x, y⟩ : j' = j ∧ b' 1 = b 1 ∧ spell b' 2 13 = spell b 2 13 := by omega
  exact ⟨(Alike.trans (n := 1) (fun k _ _ => by rwa [show k = 1 by omega]) (alike_of c c' 2 13 y (by decide))).trans (State.alike hj hj'), fun a a' => by simpa [Shape.reading, Count.reading] using (t' a').trans (t a).symm⟩

theorem Loose.squareCut (s : E.shape = .square) (ok : E.ok) (h : E.Loose b S) (F : Square.Facts b i) :
    if b 14 = 1 then S < 0 else if b 15 = 1 then 2 ^ 15 ≤ S else E.Cut b S S (1 / 2 ^ 20 * 16 ^ i) (spell b 1 11) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Square.reading := by rw [cell, s]; rfl
  have sd : E.cell.side.val b = b 0 := by simp [is, Square.reading]
  have side := sd ▸ c.1 0 (by rw [is]; decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  have bd : E.boundary b = (spell b 1 11 + b 0 + 2048 * b 15 - b 14 : ℤ) * (1 / 2 ^ 20 * 16 ^ i) := by
    simp only [boundary, scale, is, Square.reading, F.lower.pick, Lin.val_zero, Lin.val_one, val_add, val_sub, val_mul, val_plane, val_number]; push_cast; ring
  have x := p.above; have y := p.below; have k := F.kind
  rw [bd, sd] at x y
  split_ifs with d g
  · obtain ⟨-, -, u, rfl, v, w⟩ : b 13 = 0 ∧ b 14 = 1 ∧ b 15 = 0 ∧ i = 0 ∧ spell b 1 11 = 0 ∧ b 0 = 1 := by omega
    simpa [d, u, v, w] using y
  · obtain ⟨u, rfl, v, w⟩ : b 14 = 0 ∧ i = 6 ∧ spell b 1 11 = 0 ∧ b 0 = 0 := by omega
    norm_num [g, u, v, w] at x ⊢; exact x
  obtain ⟨u, v⟩ : b 14 = 0 ∧ b 15 = 0 := by omega
  have hh := (of_decide_eq_true ok).2.2.1.2.1 s; have r := F.rows; have := F.lower.1
  simp only [Entry.rooms, s, is, List.forall_mem_cons, val_never, val_plane, u, v, add_zero, if_true, Square.reading, val_add, val_sub, Lin.val_one, State.among p.upper, decide_eq_true_eq] at rooms r
  have u2 := under_val p.lower r.1 r.2 (.inl (show i < 7 by omega)) rooms.2.1; have u1 := rooms.1; have u4 := rooms.2.2.1
  exact p.cut side (level := i) (by rw [← val_plane (b := b), u2] at u4; clear k; split_ifs at u1 u4 <;> omega) (by
    rw [is, zpow_sub₀ two_ne_zero, zpow_mul, ← zpow_natCast 16, zpow_natCast 2, show Square.reading.unit = 20 from rfl]; push_cast; ring) (by rw [bd, sd, u, v]; push_cast; ring)
theorem Loose.square (s : E.shape = .square) (ok : E.ok) (h : E.Loose b S) : E.squared b = square S := by
  have c := h.laid.cell; rw [cell, s] at c
  obtain ⟨i, F⟩ := Square.facts c.1 c.2
  have p := h.squareCut s ok F; have l := c.1.spell 1 11 (by decide)
  rw [show E.squared b = ((2 * spell b 1 11 + 1 + 4094 * b 15 - b 13 - b 14 : ℤ) / 2 * (1 / 2 ^ 20 * 16 ^ i)) ^ 2 by
    simp only [squared, cell, s, Shape.reading, Square.reading, F.lower.pick, Lin.val_one, val_add, val_sub, val_mul, val_plane, val_number]; push_cast
    rw [show (256 : ℚ) = 16 * 16 by norm_num, mul_pow]; ring, Bf16.square]
  congr 1
  have pos : (1 : ℚ) ≤ 16 ^ i := one_le_pow₀ (by norm_num)
  have top : (16 : ℚ) ^ i ≤ 16 ^ 6 := pow_le_pow_right₀ (by norm_num) F.lower.1
  rcases F.kind with ⟨x, y, z, m⟩ | ⟨x, y, z, rfl, m⟩ | ⟨x, y, z, rfl, m, -⟩ | ⟨x, y, z, rfl, m, -⟩ <;> simp only [x, y, z, zero_ne_one, if_true, if_false] at p ⊢
  · have g := (floor_within (lo := 128) (hi := 2048) (by positivity) p.1).imp (· m) (· l.2); have q := half_floor S (1 / 2 ^ 20 * 16 ^ i)
    rw [p.1, show (1 / 2 ^ 20 * 16 ^ i / 2 : ℚ) = 1 / 2 ^ 21 * 16 ^ i by ring] at q
    push_cast at g
    rw [if_neg (by linarith [g.1]), if_neg (by linarith [g.1]), if_pos (by linarith [g.2]), cellWidth_eq (k := i) rfl (by omega), centre, show (2 * (1 / 2 ^ 21 * 16 ^ i) : ℚ) = 1 / 2 ^ 20 * 16 ^ i by ring, p.1]
    push_cast; ring
  · have g := (floor_within (lo := 0) (hi := 128) (by positivity) p.1).imp (· l.1) (· m)
    push_cast at g
    rw [if_neg (by linarith [g.1]), if_pos (by linarith [g.2]), ← p.1, show S / _ = 2 ^ 20 * S by ring]; push_cast; ring
  · simp [p, m]
  · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), m]; norm_num
theorem Loose.squares (s : E.shape = .square) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : Alike b b' 1 21 ∧ (E.Strict b S → E.Strict b' S → b' 0 = b 0) := by
  have c := h.laid.cell; have c' := h'.laid.cell; rw [cell, s] at c c'
  obtain ⟨i, F⟩ := Square.facts c.1 c.2
  obtain ⟨i', F'⟩ := Square.facts c'.1 c'.2
  have key {b i} (h : E.Loose b S) (c : Bits b 22) (F : Square.Facts b i) : let n := ⌊S / (1 / 2 ^ 21 * 16 ^ i)⌋
      b 14 = 1 ∧ ⌊S⌋ < 0 ∨ b 15 = 1 ∧ 2 ^ 15 ≤ ⌊S⌋ ∨ b 14 = 0 ∧ b 15 = 0 ∧ 0 ≤ ⌊S⌋ ∧ ⌊S⌋ < 2 ^ 15 ∧ n / 2 = spell b 1 11 ∧ (E.Strict b S → b 0 = n % 2) := by
    have p := h.squareCut s ok F; have l := c.spell 1 11; have := c 14; have := c 15
    have top : (16 : ℚ) ^ i ≤ 16 ^ 6 := pow_le_pow_right₀ (by norm_num) F.lower.1
    split_ifs at p with x y
    exacts [.inl ⟨x, Int.floor_lt.2 (by exact_mod_cast p)⟩, .inr (.inl ⟨y, Int.le_floor.2 (by exact_mod_cast p)⟩), by
      have g := (floor_within (lo := 0) (hi := 2048) (by positivity) p.1).imp (· l.1) (· l.2); have q := half_floor S (1 / 2 ^ 20 * 16 ^ i); have t := p.2
      rw [show 2 * (S / _) = S / (1 / 2 ^ 20 * 16 ^ i / 2) by ring, show E.cell.side.val b = b 0 by simp [cell, s, Shape.reading, Square.reading]] at t
      rw [p.1] at q; rw [show (1 / 2 ^ 20 * 16 ^ i / 2 : ℚ) = 1 / 2 ^ 21 * 16 ^ i by ring] at q t
      push_cast at g
      exact .inr (.inr ⟨by omega, by omega, Int.floor_nonneg.2 (by linarith [g.1]), Int.floor_lt.2 (by push_cast; linarith [g.2]), q, fun z => by have := t z; omega⟩)]
  have p := key h c.1 F; have p' := key h' c'.1 F'; have k := F.kind; have k' := F'.kind; have := c.1.spell 1 11 (by decide); have := c'.1.spell 1 11 (by decide); have := F.lower.1; have := F'.lower.1
  dsimp only at p p' k k'
  obtain rfl : i' = i := by
    rcases p with p | p | p; iterate 2 omega
    replace p' := (p'.resolve_left (by omega)).resolve_left (by omega)
    exact level_same (x := S) (u := 1 / 2 ^ 21) (k := i) (l := i') (.inr rfl) rfl rfl (by clear k'; omega) (by clear k; omega)
  exact ⟨F.same F' (alike_of c.1 c'.1 1 11 (by omega) (by decide)) (by omega), fun t t' => by simp only [t, t', forall_const] at p p'; omega⟩

open Logistic
theorem Loose.knotted (s : E.shape = .logistic) (ok : E.ok) (h : E.Loose b S) : ∃ j, State b 15 most j ∧ spell b 1 14 < (knot j).width ∧ max (-720897) (min ⌊2 ^ 13 * S⌋ 147456) = (knot j).start + spell b 1 14 ∧
    (E.Strict b S → b 0 = if j = 0 then 1 else if j = most then 0 else ⌊2 * (2 ^ 13 * S)⌋ - 2 * ⌊2 ^ 13 * S⌋) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = reading := by rw [cell, s]; rfl
  have sd : E.cell.side.val b = b 0 := by simp [is, reading]
  have side := sd ▸ c.1 0 (by rw [is]; decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  rw [is] at c
  obtain ⟨j, hj, u, v, w⟩ := facts c.1 c.2
  have bd : E.boundary b = ((knot j).start + spell b 1 14 + b 0 : ℤ) / 2 ^ 13 := by simp [boundary, is, reading, of, hj.pick]
  have x := p.above; have y := p.below; have e := ends; have := c.1.spell 1 14 (Nat.le_add_right ..)
  rw [bd, sd] at x y
  refine ⟨j, hj, w, ?_⟩
  split_ifs with a a'
  · subst a; rw [u rfl, e.1, show spell b 1 14 = 0 by omega] at y ⊢
    have : ⌊2 ^ 13 * S⌋ < -720896 := Int.floor_lt.2 (by have := y rfl; push_cast at this ⊢; linarith)
    exact ⟨by omega, fun _ => rfl⟩
  · subst a'; rw [v rfl, e.2.2.1, show spell b 1 14 = 0 by omega] at x ⊢
    have : 147456 ≤ ⌊2 ^ 13 * S⌋ := Int.le_floor.2 (by have := x rfl; push_cast at this ⊢; linarith)
    exact ⟨by omega, fun _ => rfl⟩
  have hh := (of_decide_eq_true ok).2.2.1.2.2.1 s
  simp [Entry.rooms, s, is, reading, State.among hj, State.among p.upper, a, a'] at rooms
  have q := p.cut side (level := 0) (x := S) (c := (knot j).start + spell b 1 14) (u := 1 / 2 ^ 13) (by omega) (by rw [is, show reading.unit = 13 from rfl]; norm_num) (by rw [bd, sd]; push_cast; ring)
  rw [Cut, show S / _ = 2 ^ 13 * S by ring, sd] at q
  have := apart (Nat.pos_of_ne_zero a) hj.1; have := apart (hj.1.lt_of_ne a') le_rfl
  exact ⟨by omega, q.1 ▸ q.2⟩
theorem Loose.logistic (s : E.shape = .logistic) (ok : E.ok) (h : E.Loose b S) : E.value b = logistic S := by
  obtain ⟨j, hj, w, c, -⟩ := h.knotted s ok
  have := h.laid.cell.1.spell 1 14 (by rw [cell, s]; exact Nat.le_add_right ..)
  simp only [Bf16.logistic, c, found hj.1 (c := (knot j).start + spell b 1 14) (by omega), Option.elim, Knot.value, value, scale, cell, s, Shape.reading, reading, of, hj.pick, val_add, val_mul, val_number, add_sub_cancel_left]
  obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le (tame j hj.1).1
  rw [e, Nat.add_sub_cancel_left, pow_add]; push_cast; field_simp
theorem Loose.logistics (s : E.shape = .logistic) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : Alike b b' 1 (14 + most) ∧ (E.Strict b S → E.Strict b' S → b' 0 = b 0) := by
  obtain ⟨j, hj, w, c, t⟩ := h.knotted s ok
  obtain ⟨j', hj', w', c', t'⟩ := h'.knotted s ok
  have l : 1 + 14 ≤ E.cell.width := by rw [cell, s]; exact Nat.le_add_right ..
  have := h.laid.cell.1.spell 1 14 l; have := h'.laid.cell.1.spell 1 14 l
  obtain rfl : j' = j := by have := (apart (j := j) · hj'.1); have := (apart (j := j') · hj.1); omega
  exact ⟨(alike_of h.laid.cell.1 h'.laid.cell.1 1 14 (by omega) l).trans (State.alike hj hj'), fun a a' => (t' a').trans (t a).symm⟩

theorem Loose.floorCut (s : E.shape = .floor) (ok : E.ok) (h : E.Loose b S) : ∃ j i, State b 30 7 j ∧ State b 37 7 i ∧ 26 ≤ 8 * j + i ∧ (∀ r ∈ Store.reading.rules, r.val (Floor.low b) = 0) ∧
    let u : ℚ := 1 / 2 ^ 134 * 16 ^ (8 * j + i); let c := Store.reading.edge.val b - b 1; let size := Store.reading.size.val b; E.scale b = u ∧ E.boundary b = (c + b 1) * u ∧
    (8 * j + i = 63 ∧ b 28 + b 29 = 1 ∧ (b 1 = 0 ∧ c = 1020 ∧ size = 1020 ∧ 1020 ≤ ⌊S / u⌋ ∨ b 1 = 1 ∧ c = -1021 ∧ size = -1020 ∧ ⌊S / u⌋ < -1020) ∨
      b 28 + b 29 = 0 ∧ E.Cut b S S u c ∧ |S - E.boundary b| < u ∧ ∃ f ≤ 3, Store.Cut c size (if 8 * j + i = 26 then 0 else j) (if 8 * j + i = 26 then 0 else i) f) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Floor.reading := by rw [cell, s]; rfl
  have sd : E.cell.side.val b = b 1 := by simp [is, Floor.reading, Store.reading]
  rw [is] at c
  have side := c.1 1 (by decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok (sd ▸ side)
  have a1 := p.upper; have a2 := p.lower
  obtain ⟨j, i, hj, hi, l, r⟩ := Floor.facts c.1 c.2
  obtain ⟨j', i', hj', hi', cut⟩ := Store.cut (Floor.low_bits c.1) r
  obtain rfl := spelled_same (Floor.low_states hj hi).1 hj' fun _ _ => rfl
  obtain rfl := spelled_same (Floor.low_states hj hi).2 hi' fun _ _ => rfl
  simp only [Floor.low_val Store.reading.edge, Floor.low_val Store.reading.size, Floor.low_at, Nat.reduceLT] at cut
  have sc : E.scale b = 1 / 2 ^ 134 * 16 ^ (8 * j + i) := by simp only [scale, is, Floor.reading, Store.reading, hj.pick, hi.pick]; push_cast; rw [pow_add, pow_mul, pow_mul]; ring
  have bd : E.boundary b = Store.reading.edge.val b * (1 / 2 ^ 134 * 16 ^ (8 * j + i)) := by
    simp only [boundary, sc, is, show Floor.reading.line = 0 from rfl, show Floor.reading.edgeUnit = 0 from rfl, show Floor.reading.edge = Store.reading.edge from rfl, Lin.val_zero]; push_cast; ring
  refine ⟨j, i, hj, hi, l, r, sc, by rw [bd]; push_cast; ring, cut.imp ?_ ?_⟩
  · rintro ⟨o, u', v', u, v⟩
    obtain ⟨rfl, rfl⟩ : j = 7 ∧ i = 7 := by split_ifs at u' v' <;> omega
    have x := p.above; have y := p.below
    rw [bd, sd, show Store.reading.edge.val b = 1020 - 2040 * b 1 by omega] at x y
    refine ⟨rfl, o, side.imp (fun k => ⟨k, by omega, by omega, ?_⟩) fun k => ⟨k, by omega, by omega, ?_⟩⟩
    · rw [Int.le_floor, le_div_iff₀ (by positivity)]; have := x k; rw [k] at this; push_cast at this ⊢; linarith
    · rw [Int.floor_lt, div_lt_iff₀ (by positivity)]; have := y k; rw [k] at this; push_cast at this ⊢; linarith
  rintro ⟨outer, f⟩
  have hh := (of_decide_eq_true ok).2.2.1.2.2.2.2 s
  have o : E.cell.outer.val b = 0 := by simpa [is, Floor.reading, Store.reading] using outer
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
  have lv : (E.high : ℤ) ≤ 8 * k1 + k2 + (8 * j + i) := by rw [u2, u3] at u4; split_ifs at u1 u4 <;> omega
  have un : (2 : ℚ) ^ (4 * (8 * j + i) - E.cell.unit : ℤ) = 1 / 2 ^ 134 * 16 ^ (8 * j + i) := by rw [is, zpow_sub₀ two_ne_zero, zpow_mul, ← zpow_natCast 16, zpow_natCast 2, show Floor.reading.unit = 134 from rfl]; push_cast; ring
  exact ⟨outer, p.cut (sd ▸ side) lv un (by rw [bd, sd]; push_cast; ring), un ▸ p.inside _ lv, f⟩
theorem Loose.floor (s : E.shape = .floor) (ok : E.ok) (h : E.Loose b S) : E.value b = blunt S := by
  obtain ⟨j, i, hj, hi, l, -, sc, -, p⟩ := h.floorCut s ok
  rw [value, sc, cell, s, show Shape.floor.reading.size = Store.reading.size from rfl, show Shape.floor.reading.rate = 1 from rfl, Lin.val_one, Int.cast_one, mul_one, blunt]
  have pos : (16 : ℚ) ^ 26 ≤ 16 ^ (8 * j + i) := pow_le_pow_right₀ (by norm_num) l
  have w (lo hi) := floor_within (x := S) (w := 1 / 2 ^ 134 * 16 ^ (8 * j + i)) (lo := lo) (hi := hi) (by positivity) rfl
  obtain ⟨k, -, ⟨-, -, z, y⟩ | ⟨-, -, z, y⟩⟩ | ⟨-, ⟨c, -⟩, -, f, hf, d1, d2, d3, d4, d5, d6⟩ := p
  · have := (w _ 0).1 y; rw [k] at *; push_cast at this; rw [if_neg fun q => by linarith [q.2], nearest_top (by rw [largest]; linarith), z, largest]; norm_num
  · have := (w 0 _).2 y; rw [k] at *; push_cast at this; rw [if_neg fun q => by linarith [q.1], nearest_bottom (by rw [largest]; linarith), z, largest]; norm_num
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero d1
  rw [hq] at d2 d3 ⊢; rw [← c] at d2 d3 d4 d5 d6
  have := hj.1; have := hi.1; have f0 := two_pow_pos f
  by_cases g : 256 ≤ ⌊S / (1 / 2 ^ 134 * 16 ^ (8 * j + i))⌋ ∨ ⌊S / (1 / 2 ^ 134 * 16 ^ (8 * j + i))⌋ < -256
  · have un : (2 : ℚ) ^ (4 * (8 * j + i) - 134 : ℤ) = 1 / 2 ^ 134 * 16 ^ (8 * j + i) := by rw [zpow_sub₀ two_ne_zero, zpow_mul, ← zpow_natCast 16]; push_cast; ring
    rw [if_neg fun q => g.elim (fun g => by have := (w _ 0).1 g; push_cast at this; linarith [q.2]) fun g => by have := (w 0 _).2 g; push_cast at this; linarith [q.1],
      nearest_cell (u := 4 * (8 * j + i) - 134) (un ▸ (w _ 0).1 le_rfl) (by rw [un]; exact_mod_cast (w 0 _).2 (lt_add_one _)) (by omega) d2 (by linarith) d4 (by rcases d5 with d | d | ⟨-, -, rfl⟩ <;> omega) (by split_ifs at d6 <;> omega), un]
    push_cast; rfl
  obtain ⟨k, rfl⟩ : 8 * j + i = 26 ∧ f = 0 := by split_ifs at d5 <;> omega
  have a := (w (-256) 256).imp (· (by omega)) (· (by omega)); have e := (w (2 * q - 1) (2 * q + 1)).imp (· (by omega)) (· (by omega))
  rw [k] at a e ⊢; push_cast at a e
  rw [if_pos ⟨by linarith [a.1], by linarith [a.2]⟩, Int.floor_eq_iff.2 ⟨show (q : ℚ) ≤ _ by linarith [e.1], by linarith [e.2]⟩]; push_cast; ring
theorem Loose.floors (s : E.shape = .floor) (ok : E.ok) (h : E.Loose b S) (h' : E.Loose b' S) : b' 0 = b 0 ∧ Alike b b' 2 42 ∧ (E.Strict b S → E.Strict b' S → b' 1 = b 1) := by
  have key {b} (h : E.Loose b S) : ∃ j i n, State b 30 7 j ∧ State b 37 7 i ∧ 8 * j + i = 26 + n ∧ (∀ r ∈ Store.reading.rules, r.val (Floor.low b) = 0) ∧ let x := S / (1 / 2 ^ 134 * 16 ^ 26 * 16 ^ n); let c := Store.reading.edge.val b - b 1
      b 28 + b 29 = 1 ∧ n = 37 ∧ (b 1 = 0 ∧ c = 1020 ∧ 1020 ≤ ⌊x⌋ ∨ b 1 = 1 ∧ c = -1021 ∧ ⌊x⌋ < -1020) ∨
      b 28 + b 29 = 0 ∧ ⌊x⌋ = c ∧ (-4096 ≤ c ∧ c < 4096) ∧ (256 ≤ c ∨ c < -256 ∨ n = 0) ∧ (n = 37 → -1020 ≤ c ∧ c < 1020) ∧ (E.Strict b S → b 1 = ⌊2 * x⌋ - 2 * c) := by
    obtain ⟨j, i, hj, hi, l, r, -, -, p⟩ := h.floorCut s ok
    obtain ⟨n, e⟩ := Nat.exists_eq_add_of_le l; have := hj.1; have := hi.1
    rw [e, pow_add, ← mul_assoc] at p
    refine ⟨j, i, n, hj, hi, e, r, p.imp (by omega) fun ⟨o, c, _, f, hf, _, _, _, d4, d5, d6⟩ => ⟨o, c.1, by interval_cases f <;> omega, by interval_cases f <;> split_ifs at d5 <;> omega, by split_ifs at d6 <;> omega, fun t => .trans ?_ (c.2 t)⟩⟩
    simp [cell, s, Shape.reading, Floor.reading, Store.reading]
  obtain ⟨j, i, n, hj, hi, l, r, p⟩ := key h
  obtain ⟨j', i', n', hj', hi', l', r', p'⟩ := key h'
  have c : Bits b 44 := by have := h.laid.cell.1; rwa [cell, s] at this
  have c' : Bits b' 44 := by have := h'.laid.cell.1; rwa [cell, s] at this
  have := hj.1; have := hi.1; have := hj'.1; have := hi'.1
  obtain rfl := level_same (x := S) (u := 1 / 2 ^ 134 * 16 ^ 26) (k := n) (l := n') (.inr rfl) rfl rfl (by omega) (by omega)
  obtain ⟨rfl, rfl⟩ : j' = j ∧ i' = i := by omega
  have d := Store.digits (Floor.low_bits c) r; have d' := Store.digits (Floor.low_bits c') r'; have := d.1.spell 0 12; have := d'.1.spell 0 12
  simp only [Floor.low_val Store.reading.edge, Floor.low_at, Nat.reduceLT] at d d'
  have e : b' 0 = b 0 ∧ spell (Store.digit (Store.bare (Floor.low b'))) 0 12 = spell (Store.digit (Store.bare (Floor.low b))) 0 12 := by
    rcases c 0 (by decide) with k | k <;> rcases c' 0 (by decide) with k' | k' <;> rw [k] at d <;> rw [k'] at d' <;> omega
  exact ⟨e.1, Floor.same c r c' r' e.1 ((State.alike hj hj').trans (State.alike hi hi')) fun k hk => alike_of d.1 d'.1 0 12 e.2 le_rfl k k.zero_le hk,
    fun t t' => by simp only [t, t', forall_const] at p p'; omega⟩
end Entry
end KL.Bf16
