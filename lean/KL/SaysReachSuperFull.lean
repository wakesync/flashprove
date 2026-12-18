-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysReachSuperFull.lean: what Super's attention keeps of a row with up to 2^17 keys. After SaysFullSuper and SaysEveryKeys. -/
import KL.SaysReachKeys
import KL.SaysFullSuper
import KL.ReachSuperAttend
import KL.SaysReachSuperLow
set_option compiler.extract_closed false
namespace KL.Says.Menu.Distant
open Finset KL.Super
open KL.Super.Hybrid.Far (dropping)
/-- The weight of key j in row t. -/
abbrev weight (t : ℕ) (score : ℕ → ℤ) (j : ℕ) : ℤ := Reached.weight Attention.falling (2 ^ 17) dropping.weight t score j
/-- A row of the first chunk divides finer. -/
def finer (t : ℕ) : ℤ := if t < 8192 then 32 else 1
/-- **Full attention.** Each key's weight follows exp from the row's best score, and the divisor is at least 64, so its rounding down errs by 1/64 at most. -/
def Full (rows : ℕ) : Prop := Reached.IsJoined Attention.falling (2 ^ 17) dropping.weight ∧
  ∀ t < rows, ∀ score, let total := ∑ j ∈ range (t + 1), weight t score j; 0 < total ∧ 64 ≤ 2 ^ 68 / (finer t * total)
def joinOk (_ : Unit) : Bool := (lowOk () && Reached.fallsOk dropping.weights) && (Re.log (.num (dropping.weight 0 / dropping.weight 1))).ball.any fun b : ℚ × ℚ =>
  0 ≤ b.1 - b.2 ∧ b.1 + b.2 ≤ 2 ∧ (List.range 1921).all fun y : ℕ => stepRun ⌊2 ^ 32 * (b.1 - b.2)⌋₊ ⌈2 ^ 32 * (b.1 + b.2)⌉₊ 1920 (Attention.falling 0) (Attention.falling (1024 * y + 1)) y
theorem low_of (h : joinOk ()) : lowOk () := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).1
theorem full (h : joinOk ()) {rows} (le : rows ≤ 2 ^ 17) : Full rows := by
  simp only [joinOk, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨-, g⟩, b, u, z, two, h⟩ := h; have g : Reached.Falls dropping.weight := Reached.falls_of g
  have u := abs_le.1 (Re.ball_ok _ u); simp only [Re.val, Rat.cast_div, Rat.cast_intCast] at u
  have l : 0 < Real.log (dropping.weight 0 / dropping.weight 1) := Real.log_pos (by norm_num [dropping, Ten.Join.weight])
  have two : (b.1 : ℝ) + b.2 ≤ 2 := by exact_mod_cast two
  refine ⟨Reached.joined_at (by norm_num) (by rw [le_div_iff₀ l]; push_cast; linarith [u.2]) g ?_, fun t lt score => ?_⟩
  · rw [show (2 : ℤ) ^ 17 = 128 * (1024 : ℕ) from rfl]
    refine falls_from (N := 1920) (by omega) l ?_ ?_ (by decide +kernel) fun x => falling_run x ▸ h _ (by omega)
    · have := (Rat.cast_le (K := ℝ)).2 (Nat.floor_le (mul_nonneg (by norm_num : (0 : ℚ) ≤ 2 ^ 32) z)); rw [Rat.cast_natCast] at this; exact this.trans (by push_cast; linarith [u.1])
    · have := (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (2 ^ 32 * (b.1 + b.2))); rw [Rat.cast_natCast] at this; exact le_trans (by push_cast; linarith [u.2]) this
  have k := (Reach.Fall.joined_le Hybrid.Far.fall_ok (far := true) (t := t) (S := score) (V := 1) (peak := 0)).1
  simp only [Reached.joined_eq, Pi.one_apply, mul_one, Reach.since, if_true] at k
  intro total; change 2 ^ 22 * 2 ^ 22 ≤ total ∧ total ≤ _ * (2 ^ 22 * 2 ^ 22) at k
  exact ⟨by omega, Int.le_ediv_of_mul_le (by unfold finer; split_ifs <;> omega) (by unfold finer; split_ifs <;> omega)⟩
end KL.Says.Menu.Distant
