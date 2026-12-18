-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenClamp.lean: a norm's clamp, whose excess may take its sign from the code. -/
import KL.TenDeviceRules
namespace KL.Ten.Norm
open Finset Spec Ints
open Nemotron (Spells)
variable {W : World} {e : Env} {N : Ten.Norm} {t : Cell} {b b' : ℕ → ℤ} {w top first k low : ℕ} {y : ℤ}
def extra (N : Ten.Norm) (b : ℕ → ℤ) (top first : ℕ) : ℤ := if N.unsigned then spell b first (N.excess + 1) - (2 ^ (N.excess + 1) - 1) * (1 - b (top + (N.top - 1))) else signed b first N.excess
theorem val_past : (N.past t top first).val W e = N.extra (t.bits W e) top first := by unfold past extra; split <;> simp
theorem abs_over (h : Bits b w) (hw : top + (N.top - 1) < w ∧ first + N.excess + 1 ≤ w := by omega) : |N.extra b top first| ≤ 2 ^ (N.excess + 1) := by
  unfold extra; split; swap; · exact (abs_signed h).trans (two_pow_le (by omega))
  have := h.spell first (N.excess + 1)
  rcases h _ hw.1 with u | u <;> rw [u, abs_le] <;> omega
theorem over_inj (h : Bits b w) (h' : Bits b' w) (u : spell b' top N.top = spell b top N.top) (hx : N.extra b' top first = N.extra b top first) (h1 : first ≤ k ∧ k < first + N.excess + 1)
    (hw : 0 < N.top ∧ top + N.top ≤ w ∧ first + N.excess + 1 ≤ w := by omega) : b' k = b k := by
  unfold extra at hx; split_ifs at hx; swap; · exact signed_inj h h' hx h1.1 h1.2
  rw [h.inj h' u (k := top + (N.top - 1)) (by omega) (by omega)] at hx
  exact h.inj h' (sub_left_inj.1 hx) h1.1 h1.2
/-- No bit is set, or all are. -/
theorem none_all (h : Bits b w) (f n) (hw : f + n ≤ w := by omega) : let s := ∑ k ∈ range n, b (f + k); (0 ≤ s ∧ s ≤ n) ∧ (s = 0 ↔ spell b f n = 0) ∧ (s = n ↔ spell b f n = 2 ^ n - 1) := by
  have one {b} (h : Bits b w) : ∑ k ∈ range n, b (f + k) = 0 ↔ spell b f n = 0 := ⟨fun z => spell_zeros (zero_of_sum (f := fun k => b (f + k)) (fun k _ => h _ (by omega)) z), fun z => sum_eq_zero fun k m => h.zero z (mem_range.1 m)⟩
  have := one (b := fun k => 1 - b k) fun k m => by have := h k m; dsimp only; omega
  simp only [spell_flip, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
  exact ⟨Bits.sum (b := fun k => b (f + k)) fun k _ => h _ (by omega), one h, by omega⟩
theorem clamps_iff (u : N.unsigned) (h : Bits (t.bits W e) w) (hw : 0 < N.top ∧ top + N.top ≤ w ∧ first + N.excess + 1 ≤ w ∧ N.top ≤ 20 ∧ N.excess ≤ 20) :
    Zero (N.clamps t top first) W e ↔ spell (t.bits W e) top N.top = max 0 (min (spell (t.bits W e) top N.top + N.extra (t.bits W e) top first) (2 ^ N.top - 1)) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hw.1
  have a := none_all h first (N.excess + 1); have c := none_all h top j; have := h.spell first (N.excess + 1); have := h.spell top j
  simp only [clamps, extra, u, if_true, hj, zero_add, Nat.add_sub_cancel, zero_cons, zero_nil, and_true, Ex.val_mul, Ex.val_upTo, Ex.val_sub, Ex.val_add, Cell.val_plane, Ex.val_one, sum_sub_distrib, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul, spell_succ j, pow_succ _ j] at a c ⊢
  rcases h (top + j) (by omega) with v | v <;> rw [v] <;> exact ⟨fun z => by have := never (A := 100) (B := 100) z (by rw [abs_le]; omega) (by rw [abs_le]; omega); omega, fun z => dvd_or (by omega)⟩
theorem clamps_top (h : Bits (t.bits W e) w) (z : Zero (N.clamps t top first) W e) (hw : 0 < N.top ∧ top + N.top ≤ w ∧ first + N.excess + 1 ≤ w ∧ N.top ≤ 20 ∧ N.excess ≤ 20 := by omega) :
    spell (t.bits W e) top N.top = max 0 (min (spell (t.bits W e) top N.top + N.extra (t.bits W e) top first) (2 ^ N.top - 1)) := by
  by_cases u : N.unsigned; · exact (clamps_iff u h hw).1 z
  rw [clamps, if_neg u] at z; rw [extra, if_neg u]; exact clamp_top h z
def spare (N : Ten.Norm) (y : ℤ) (low : ℕ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := let T := held' y low N.top
  if N.unsigned then (N.excess + 1, y / 2 ^ low - T + if T < 2 ^ (N.top - 1) then 2 ^ (N.excess + 1) - 1 else 0) :: l else Ints.excess N.excess y low N.top l
/-- The excess has planes for these upper bits. -/
def takes (N : Ten.Norm) (least most : ℤ) : Prop := (if N.unsigned then 1 - 2 ^ (N.excess + 1) else -2 ^ N.excess) ≤ least ∧ most - (2 ^ N.top - 1) < if N.unsigned then 2 ^ (N.excess + 1) else 2 ^ N.excess
instance {x} : Decidable (N.takes x y) := by unfold takes; infer_instance
theorem clamps_fill {l} (h : ∀ k, Bits (t.bits W e) k) (s : Spells (t.bits W e) first (N.spare y low l)) (hT : spell (t.bits W e) top N.top = held' y low N.top) (r : N.takes (y / 2 ^ low) (y / 2 ^ low))
    (hw : 0 < N.top ∧ N.top ≤ 20 ∧ N.excess ≤ 20 := by omega) : (Zero (N.clamps t top first) W e ∧ clamp y low N.top + 2 ^ low * N.extra (t.bits W e) top first = y) ∧ Spells (t.bits W e) (first + N.excess + 1) l := by
  by_cases u : N.unsigned; swap
  · simp only [spare, takes, clamps, extra, u, Bool.false_eq_true, if_false] at *; exact ⟨clamp_fill s hT r, s.2.2⟩
  simp only [spare, takes, u, if_true] at s r
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hw.1
  have v : N.extra (t.bits W e) top first = y / 2 ^ low - held' y low N.top := by
    have a := s.1; have := (h _).spell top j le_rfl; have := two_pow_pos (N.excess + 1)
    simp only [extra, u, if_true, held', hj, zero_add, Nat.add_sub_cancel, spell_succ j, pow_succ _ j] at a hT r ⊢
    rw [a (by omega) (by omega)]
    rcases h _ (top + j) (Nat.lt_succ_self _) with v | v <;> rw [v] at hT ⊢ <;> omega
  exact ⟨⟨(clamps_iff u (h (top + first + 50)) (by omega)).2 (by rw [v, hT, add_sub_cancel]; rfl), by rw [v, clamp, ← held']; linear_combination Int.mul_ediv_add_emod y (2 ^ low)⟩, s.2⟩
end KL.Ten.Norm
