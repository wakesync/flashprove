-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16Same.lean: loose settings of one sum name the same cell, and strict ones are equal. -/
import KL.Bf16Coded
namespace KL.Bf16
open Spec Lin Finset
variable {b b' : ℕ → ℤ} {E : Entry} {S x : ℚ} {k1 k2 : ℕ}

namespace Entry
/-- In a strict setting the distance is 32 to 512 units of its level. -/
theorem Strict.tight (h : E.Strict b S) (p : E.Placed b (S - E.boundary b) k1 k2) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) : let y := (S - E.boundary b) * (2 ^ E.first * 16 ^ (8 * k1 + k2))
    if k1 = E.tops then k2 = 0 ∧ spell b E.d 9 = 0 else ⌊y⌋ = spell b E.d 9 + 32 - 576 * E.cell.side.val b ∧ (32 ≤ ⌊y⌋ ∧ ⌊y⌋ < 512 ∨ -512 ≤ ⌊y⌋ ∧ ⌊y⌋ < -32) := by
  have bits := h.laid.1; have w : E.d + 16 ≤ E.width := by simp only [width, Entry.k1, room]; omega
  have z := h.laid.2 (never E.zero (E.cell.side + number E.k2 7 + number E.d 9)) (by simp [Entry.rules])
  have d := bits.spell E.d 5; have d' := bits.spell E.k2 7 w; have f := h.phi; have t := h.short; have sp := spell_add (b := b) (first := E.d) 5 4
  have := bits (E.d + 5) (by omega); have := bits (E.d + 5 + 1) (by omega); have := bits (E.d + 5 + 2) (by omega); have := bits (E.d + 5 + 3) (by omega)
  rw [spell_succ 3, spell_succ 2, spell_succ 1, spell_one] at sp
  simp only [Entry.phi, Entry.short, D, B1, B2, zero, val_never, val_add, val_sub, val_mul, val_number, Lin.val_one, State.among p.upper, p.upper.pick, p.lower.pick, decide_eq_true_eq, val_weighed, Pi.one_apply, one_mul,
    sum_range_succ, sum_range_zero, add_zero, Nat.reduceAdd] at f z t sp
  intro y; split_ifs at f z ⊢
  · exact ⟨State.zero p.lower (by omega), by omega⟩
  have : ⌊y⌋ = spell b E.d 9 + 32 - 576 * E.cell.side.val b := by
    rw [Int.floor_eq_iff, show y = (S - E.boundary b) * (2 ^ E.first * (2 ^ (32 * k1) : ℤ) * (16 ^ k2 : ℤ)) by simp only [y]; push_cast; rw [pow_add, pow_mul, pow_mul, mul_assoc (2 ^ E.first : ℚ)]; norm_num]
    push_cast at f ⊢; constructor <;> linarith [f.1, f.2]
  omega
/-- x lies in the cell c of width u, and a strict setting names its nearer end. -/
def Cut (E : Entry) (b : ℕ → ℤ) (S x u : ℚ) (c : ℤ) : Prop := ⌊x / u⌋ = c ∧ (E.Strict b S → E.cell.side.val b = ⌊2 * (x / u)⌋ - 2 * c)
theorem Placed.cut (p : E.Placed b (S - E.boundary b) k1 k2) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) {level c : ℤ} (hl : E.high ≤ 8 * k1 + k2 + level) {u} (hu : 2 ^ (4 * level - E.cell.unit) = u)
    (is : S - E.boundary b = x - (c + E.cell.side.val b) * u) : E.Cut b S x u c := by
  refine ⟨p.floor side (hu ▸ p.inside _ hl) is, fun h => ?_⟩
  have t := h.tight p side; have pos : 0 < u := hu ▸ by positivity
  have q : (0 : ℚ) < 2 ^ E.first * 16 ^ (8 * k1 + k2) := by positivity
  have big : (2 : ℚ) ^ (10 : ℤ) ≤ u * (2 ^ E.first * 16 ^ (8 * k1 + k2)) := by
    rw [← hu, show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ one_le_two (by unfold first; omega)
  have half : -u ≤ 2 * (S - E.boundary b) ∧ 2 * (S - E.boundary b) < u := by
    dsimp only at t; split_ifs at t with c
    · rw [p.zero.1 c]; constructor <;> linarith
    have lo := Int.le_floor.1 (show -512 ≤ _ from t.2.elim (by omega) (·.1)); have hi := Int.floor_lt.1 (show _ < 512 from t.2.elim (·.2) (by omega))
    norm_num at big lo hi
    exact ⟨le_of_mul_le_mul_right (by linarith) q, lt_of_mul_lt_mul_right (by linarith) q.le⟩
  rw [eq_sub_iff_add_eq, eq_comm, Int.floor_eq_iff, ← mul_div_assoc, le_div_iff₀ pos, div_lt_iff₀ pos]
  rcases side with s | s
  · have := p.above s; rw [s] at is ⊢; push_cast at is ⊢; constructor <;> linarith [half.2]
  · have := p.below s; rw [s] at is ⊢; push_cast at is ⊢; constructor <;> linarith [half.1]
end Entry
theorem floor_level {u : ℚ} (k l : ℕ) : ⌊x / (u * 16 ^ (k + l))⌋ = ⌊x / (u * 16 ^ k)⌋ / 16 ^ l := by
  have := Int.floor_div_natCast (x / (u * 16 ^ k)) (16 ^ l); rwa [div_div, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, mul_assoc, ← pow_add] at this
/-- Of the levels at which the cell's number is under 16 a in size, only the least has it from a on. -/
theorem level_same {u : ℚ} {k l : ℕ} {a c d : ℤ} (ha : a = 32 ∨ a = 256) (h : ⌊x / (u * 16 ^ k)⌋ = c) (h' : ⌊x / (u * 16 ^ l)⌋ = d)
    (hc : (-16 * a ≤ c ∧ c < 16 * a ∨ l ≤ k) ∧ (a ≤ c ∨ c < -a ∨ k = 0)) (hd : (-16 * a ≤ d ∧ d < 16 * a ∨ k ≤ l) ∧ (a ≤ d ∨ d < -a ∨ l = 0)) : l = k := by
  wlog m : k < l generalizing k l c d
  · exact (not_lt.1 m).eq_or_lt.elim id fun m => (this h' h hd hc m).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt m
  rw [add_right_comm, floor_level, floor_level, h] at h'
  have p : (1 : ℤ) ≤ 16 ^ n := one_le_pow₀ (by norm_num)
  have := Int.ediv_lt_of_lt_mul (a := c / 16 ^ 1) (b := a) p (by rcases ha with rfl | rfl <;> omega); have := Int.le_ediv_of_mul_le (b := c / 16 ^ 1) (a := -a) p (by rcases ha with rfl | rfl <;> omega)
  omega
/-- Strict settings with the same cell are equal. -/
theorem Entry.Strict.same (ok : E.ok) (h : E.Strict b S) (h' : E.Strict b' S) (c : Alike b b' 0 E.d) (side : E.cell.side.val b = 0 ∨ E.cell.side.val b = 1) : Alike b b' 0 E.width := by
  have f : ∀ f ∈ [E.cell.side, E.cell.line, E.cell.E1, E.cell.E2, E.cell.edge], f.val b' = f.val b := fun f m => c.val f (by
    revert f; unfold d cell; cases E.shape <;> decide +kernel)
  simp only [List.forall_mem_cons] at f
  obtain ⟨k1, k2, p⟩ := h.placed ok side
  obtain ⟨l1, l2, p'⟩ := h'.placed ok (f.1 ▸ side)
  have t := h.tight p side; have t' := h'.tight p' (f.1 ▸ side); have z := p.zero; have z' := p'.zero; have := p.lower.1; have := p'.lower.1
  rw [show E.boundary b' = E.boundary b by simp only [boundary, scale, f]] at t' z'
  obtain ⟨rfl, rfl, d⟩ : l1 = k1 ∧ l2 = k2 ∧ spell b' E.d 9 = spell b E.d 9 := by
    dsimp only at t t'; split_ifs at t t' with u v v; · omega
    · tauto
    · tauto
    have g (m n : ℕ) : (S - E.boundary b) * (2 ^ E.first * 16 ^ (m + n)) / (1 * 16 ^ n) = (S - E.boundary b) * (2 ^ E.first * 16 ^ m) := by rw [pow_add]; field_simp
    have := level_same (.inl rfl) (congrArg _ (g (8 * k1 + k2) (8 * l1 + l2))) (congrArg _ (add_comm (8 * l1 + l2) _ ▸ g (8 * l1 + l2) (8 * k1 + k2))) (by omega) (by omega)
    rw [← this, f.1] at t'; omega
  exact h.laid.formed.same h'.laid.formed c (alike_of h.laid.1 h'.laid.1 _ _ d (by simp only [width, k1, room]; omega)) p.upper p'.upper p.lower p'.lower
end KL.Bf16
