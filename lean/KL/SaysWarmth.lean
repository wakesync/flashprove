-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysWarmth.lean: the factor on late queries. Cf. Hugging Face transformers (Copyright 2025 The LLAMA4 and HuggingFace Inc. team; Apache-2.0) for a part. -/
import KL.SaysFixBall
import KL.SaysCurveSilu
namespace KL.Says
/-- The factor of chunk k grows with the logarithm of 1 + k, to the nearest integer. -/
def IsWarmth (slope : ℝ) (n : ℕ) (f : ℕ → ℤ) : Prop := 512 ≤ f 0 ∧ ∀ k < n, f k = round (f 0 * (1 + slope * Real.log (1 + k)))
def warmOk (a : Array ℤ) : Bool := 512 ≤ a.getD 0 0 && (List.range a.size).all fun k =>
  (Re.log (.num (1 + k))).ball.any fun b : ℚ × ℚ => |a.getD k 0 - a.getD 0 0 * (1 + b.1 / 10)| + a.getD 0 0 * b.2 / 10 < 1 / 2
theorem warm_of {a} (h : warmOk a) : IsWarmth (1 / 10) a.size (a.getD · 0) := by
  simp only [warmOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Option.any_eq_true, ← Rat.cast_lt (K := ℝ)] at h
  refine ⟨h.1, fun k m => ?_⟩
  obtain ⟨b, u, v⟩ := h.2 k m
  have p : (0 : ℝ) ≤ a.getD 0 0 := by exact_mod_cast h.1.trans' (by omega)
  have u := abs_le.1 (Re.ball_ok _ u); have := mul_le_mul_of_nonneg_left u.1 p; have := mul_le_mul_of_nonneg_left u.2 p
  simp only [Re.val] at *; push_cast at *
  have v := abs_lt.1 (lt_sub_iff_add_lt.2 v)
  refine round_of_near ?_; rw [abs_lt]; constructor <;> linarith [v.1, v.2]
end KL.Says
