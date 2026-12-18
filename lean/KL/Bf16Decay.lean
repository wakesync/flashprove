-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Decay.lean: a loose score holds its weight. -/
import KL.Bf16Near
namespace KL.Bf16
open Spec Lin Finset
variable {b : ℕ → ℤ} {E : Entry} {S : ℚ}

/-- The cell is c if the boundary is its end on the named side. -/
theorem Entry.Placed.floor {δ x w : ℚ} {k1 k2} {c : ℤ} (p : E.Placed b δ k1 k2) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) (near : |δ| < w) (is : δ = x - (c + E.cell.side.val b) * w) :
    ⌊x / w⌋ = c := by
  have pos := (abs_nonneg _).trans_lt near; rw [abs_lt] at near
  rw [Int.floor_eq_iff, le_div_iff₀ pos, div_lt_iff₀ pos]
  rcases side with s | s
  · have := p.above s; rw [s] at is; push_cast at is; constructor <;> linarith [near.2]
  · have := p.below s; rw [s] at is; push_cast at is; constructor <;> linarith [near.1]
namespace Decay
theorem states (h : Bits b 46) (r : ∀ r ∈ reading.rules, r.val b = 0) : ∃ j i, State b 19 20 j ∧ State b 39 7 i ∧ (18 ≤ j → spell b 1 8 = 0 ∧ i = 0 ∧ b 0 = if j = 20 then 1 else 0) ∧
    ∀ y, (List.range 19).map (fun k => if k = 0 then 1 else b k) = wires (spell b 1 8 + 2 ^ 8 * y) := by
  simp only [reading, List.forall_mem_append, List.forall_mem_cons, gates, List.mapIdx_cons, List.mapIdx_nil] at r
  obtain ⟨⟨j, i, a, c, d, -⟩, g⟩ := r
  obtain ⟨j, hj⟩ := hot_state h (by omega) j
  obtain ⟨i, hi⟩ := hot_state h (by omega) i
  refine ⟨j, i, hj, hi, fun m => ?_, fun y => ?_⟩
  · have x : b 36 = _ := hj.2 17 (by omega); have y : b 37 = _ := hj.2 18 (by omega); have z : b 38 = _ := hj.2 19 (by omega)
    have := h.spell 1 8; have := h.spell 39 7; have := hj.1
    simp [State.among hj, m, x, y, z] at a c d
    exact ⟨by omega, State.zero hi (by omega), by split_ifs at c ⊢ <;> omega⟩
  · have low (k) (m : k < 8) : (spell b 1 8 + 2 ^ 8 * y) / 2 ^ k % 2 = b (1 + k) := (h.bit rfl m).symm
    rw [wires, List.map_congr_left fun k m => low k (List.mem_range.1 m)]
    simp [wired] at g
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := g
    simp [gates, wire, List.range_succ]
    refine ⟨by clear * - g0; omega, by clear * - g0 g1; omega, by clear * - g2; omega, by clear * - g3; omega, by clear * - g4; omega, by clear * - g5; omega, by clear * - g6; omega, by clear * - g7; omega, by clear * - g8; omega, by clear * - g2 g4 g9; omega⟩
end Decay
theorem Entry.Loose.decay (s : E.shape = .decay) (ok : E.ok) (h : E.Loose b S) : let m := E.cell.masked.val b; let t := E.cell.highest.val b
    (m = 1 ∧ E.value b = 0 ∧ t = 0) ∨ (m = 0 ∧ 0 ≤ S ∧ E.value b = decay S ∧ t = if S < 8 then 1 else 0) := by
  have c := h.laid.cell; have rooms := h.laid.rooms
  have is : E.cell = Decay.reading := by rw [cell, s]; rfl
  have side : E.cell.side.val b = b 0 := by simp [is, Decay.reading]
  have bit := side ▸ c.1 0 (by rw [is]; decide)
  obtain ⟨k1, k2, p⟩ := h.placed ok bit
  rw [is] at c
  obtain ⟨j, i, hj, hi, dead, wired⟩ := Decay.states c.1 c.2
  have z : b 38 = _ := hj.2 19 (by omega)
  have line : E.boundary b = ((2048 * if j < 19 then j else 0) + 256 * i + spell b 1 8 + b 0 - b 38 : ℤ) / 256 := by
    simp [boundary, is, Decay.reading, hj.pick, State.state hi]; norm_num
  have sc : E.value b = (if j < 18 then 2 ^ (136 - 8 * j) else 0 : ℤ) / 2 ^ 155 * (2 ^ (7 - i) : ℤ) * Decay.reading.size.val b := by
    simp only [value, scale, is, show Decay.reading.rate = 1 from rfl, Lin.val_one, Int.cast_one, mul_one]; simp only [Decay.reading, hj.pick, hi.pick]
  simp only [is, Decay.reading, State.among hj, decide_eq_true_eq]
  by_cases m : 19 ≤ j
  · exact .inl ⟨if_pos m, by simp [sc, show ¬j < 18 by omega], if_neg (by omega)⟩
  refine .inr ⟨if_neg m, ?_⟩
  by_cases m' : j = 18
  · subst m'
    obtain ⟨u, rfl, v⟩ := dead le_rfl
    have := p.above (side.trans v); rw [line, u, v, z] at this; norm_num at this
    exact ⟨by linarith, by simp [sc, Bf16.decay, this], by simp; linarith⟩
  have hh := (of_decide_eq_true ok).2.2.2.2.2.1 s
  simp [Entry.rooms, s, is, Decay.reading, State.among hj, State.among p.upper, show ¬18 ≤ j by omega] at rooms
  have f := p.floor (x := S) (c := spell b 1 8 + 2 ^ 8 * (8 * j + i)) bit (p.inside 0 (by omega)) (by
    rw [line, side, z, is, if_pos (by omega), if_neg (by omega), show Decay.reading.unit = 8 from rfl]; push_cast; ring)
  rw [is, show S / 2 ^ (4 * 0 - Decay.reading.unit : ℤ) = 256 * S by rw [show Decay.reading.unit = 8 from rfl]; ring] at f
  have := c.1.spell 1 8 (by decide); have := hi.1
  have g : ⌊S⌋ = 8 * j + i := by
    have := Int.floor_div_natCast (256 * S) 256
    rw [f, show 256 * S / (256 : ℕ) = S by push_cast; ring] at this; omega
  have lt (n : ℤ) : S < n ↔ 8 * j + i < n := by rw [← Int.floor_lt, g]
  refine ⟨Int.floor_nonneg.1 (by omega), ?_, if_congr (by have := lt 8; push_cast at this; rw [this]; omega) rfl rfl⟩
  rw [Bf16.decay, if_pos (by exact_mod_cast (lt 144).2 (by omega)), f, ← wired, g, sc, if_pos (by omega), mul_comm, div_eq_mul_inv _ (_ ^ (12 + _ : ℤ))]
  refine congrArg₂ (· * ·) ?_ ?_
  · simp [Decay.reading, wireWeights, Decay.wired, List.range_succ]
  · push_cast; rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_neg]; congr 1; omega
end KL.Bf16
