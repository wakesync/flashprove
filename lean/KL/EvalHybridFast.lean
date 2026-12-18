-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalHybridFast.lean: forms in which the scalars of int_hybrid run. -/
import KL.EvalHybridScalars
namespace KL.Eval.Hybrid
@[noinline] def falls : Vec ℤ := vec 1920 fun k => exp (1024 * k + 1)
def fallingStored (x : ℤ) : ℤ := if 1966080 < x then 0 else if 0 < x then falls ((x - 1) / 1024).toNat else exp x
@[csimp] theorem falling_stored : @exp = @fallingStored := by
  funext x; unfold fallingStored
  have s (i : ℕ) (z : 0 < i) (h : i ≤ 16) : (0 :: (List.range 16).map (1 + 2 ^ 17 * ·) : List ℤ).getD i 0 = 131072 * (i : ℤ) - 131071 := by interval_cases i <;> rfl
  split_ifs with a b; rotate_right; · rfl
  · have : pieceOf (0 :: (List.range 16).map (1 + 2 ^ 17 * ·)) x = 16 := Nat.findGreatest_eq (by rw [show _ - 1 = 16 from rfl, s 16 (by omega) le_rfl]; omega)
    simp only [exp, this]; exact zero_mul _
  · obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (x - 1) / 1024 by omega)
    have p (y : ℤ) (h : (y - 1) / 1024 = k) : pieceOf (0 :: (List.range 16).map (1 + 2 ^ 17 * ·)) y = k / 128 + 1 :=
      (Nat.findGreatest_eq_iff (k := 16)).2 ⟨by omega, fun _ => by rw [s _ (by omega) (by omega)]; omega, fun n l m => by rw [s n (by omega) m]; omega⟩
    rw [e]; show _ = exp (1024 * k + 1)
    simp only [exp, p x e, p (1024 * k + 1) (by omega), s (k / 128 + 1) (by omega) (by omega)]
    rw [show (x - (131072 * ((k / 128 + 1 : ℕ) : ℤ) - 131071)) / 2 ^ 10 = (1024 * k + 1 - (131072 * ((k / 128 + 1 : ℕ) : ℤ) - 131071)) / 2 ^ 10 by omega]
end KL.Eval.Hybrid
