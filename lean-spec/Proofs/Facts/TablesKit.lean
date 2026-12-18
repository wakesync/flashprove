-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.TableTest
import Statements.Nearness
import KL.EvalBf16Stored

/-! The parts of the test of tables, and the page's words for nearness from the implementation's. -/

namespace Proofs.Facts
open Statements KL.Eval KL.Says KL.Eval.Int

structure Tested : Prop where
  exps : ∀ s ∈ Finset.Icc 6 40, tailOk ((ExpTable.exp16 s).soft 0) ∧ tailOk ((ExpTable.exp18 s).soft 0)
  shares : ∀ s ∈ Finset.Icc 12 48, ∀ S ∈ [SigmoidTable.sigmoid10 s, .sigmoid11 s], sigmoidOk S.curve.1 S.curve.2 S.outBits
  warm : warmOk (.ofFn fun k : Fin 32 => LogPosition.at ⟨1, 0⟩ k)
  power : tailOk { (default : KL.Ten.Soft) with exp := expCurve, coarse := expCoarse, fine := expFine, cells := none }
  share : sigmoidOk sigmoidCurve sigmoidOutput 11
  super : superOk ()
  walk : walkOk ()
  shorter : shorterOk ()
  tail : fallingTail ()
  far : Menu.Distant.joinOk ()
  chunks : Menu.Chunks.joinOk (KL.Ints.exp16 17)
  mixed : Blend.curvesOk ()

theorem tested (h : testFixedTables () = true) : Tested := by
  simp only [testFixedTables, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, ⟨c, d⟩, e⟩, ⟨⟨f, g⟩, i⟩, j⟩, k, l⟩, m⟩ := h
  exact ⟨fun s u => a s (by have := Finset.mem_Icc.1 u; omega), fun s u => b s (by have := Finset.mem_Icc.1 u; omega), c, d, e, f, g, i, j, k, l, m⟩

theorem nearExp {f} (h : IsExpToTheTail f) : IsNearExp f :=
  let ⟨n, big, ⟨pos, a⟩, b⟩ := h; ⟨pos, n, big, fun x p => le_min ((a x p).trans_eq (by norm_num)) (b x p)⟩

theorem nearSigmoid {k f} (h : IsSigmoid k f) : IsNearSigmoid k f :=
  let ⟨n, big, a⟩ := h; ⟨n, big, fun x => by rw [Real.sigmoid_def, ← one_div, ← neg_div]; exact a x⟩

theorem nearSilu {f} {R : ℤ} (h : IsSilu f R.toNat R.toNat) : IsNearSilu f R := by
  obtain ⟨n, v, big, pos, room, each, means⟩ := h
  have p : 0 ≤ R := by
    by_contra c
    rw [Int.toNat_of_nonpos (by omega)] at room; push_cast at room; linarith
  have e : ((R.toNat : ℕ) : ℝ) = R := by exact_mod_cast Int.toNat_of_nonneg p
  have s : (fun t : ℝ => t * Real.sigmoid t) = KL.Says.silu := funext fun t => by rw [Real.sigmoid_def, KL.Says.silu, div_eq_mul_inv]
  unfold IsNearSilu; rw [s]
  exact ⟨n, v, big, e ▸ room, pos, fun x l => (each x (by rwa [Int.toNat_of_nonneg p])).trans (by gcongr; exact min_le_left ..), means⟩

section
open KL.Bf16 KL.Eval.Bf16.Stored
theorem lower_le_curve {v t : ℚ} (h : v ≤ t) : (lower v : ℝ) ≤ 1 / (1 + Real.exp (-t)) := by
  have e := (expBelow_le v).trans (Real.exp_le_exp.2 (Rat.cast_le.2 h))
  rw [lower, Rat.mkRat_eq_div]
  generalize expBelow v = n at e
  have e := mul_le_mul_of_nonneg_right e (Real.exp_pos (-t)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

theorem curve_le_upper {v t : ℚ} (h : t ≤ v) : 1 / (1 + Real.exp (-t)) ≤ (upper v : ℝ) := by
  have e := (expBelow_le (-v)).trans (Real.exp_le_exp.2 (Rat.cast_le.2 (neg_le_neg h)))
  rw [upper, Rat.mkRat_eq_div]
  generalize expBelow (-v) = n at e
  push_cast at e ⊢
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

def stepsNear (high : ℚ) : List (ℤ × ℕ) → Bool
  | [] => high ≤ 1 / 128
  | s :: rest => decide (topValue [s] ≤ lower (s.1 / 2 ^ 20) + 1 / 128 ∧ high ≤ topValue [s] + 1 / 128) &&
      stepsNear (upper (s.1 / 2 ^ 20)) rest

theorem steps_near (t : ℚ) (steps high) (ok : stepsNear high steps = true) (top : 1 / (1 + Real.exp (-t)) ≤ (high : ℝ)) :
    |(((steps.find? fun s : ℤ × ℕ => s.1 ≤ 2 ^ 20 * t).elim 0 (coded ·.2 / 2 ^ 133) : ℚ) : ℝ) -
      1 / (1 + Real.exp (-t))| ≤ 1 / 128 := by
  induction steps generalizing high with
  | nil =>
    have a := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true ok)
    have pos : 0 < 1 / (1 + Real.exp (-t)) := by positivity
    rw [List.find?_nil, Option.elim_none, abs_le]; push_cast at a ⊢; constructor <;> linarith
  | cons s rest ih =>
    rw [stepsNear, Bool.and_eq_true] at ok
    by_cases c : (s.1 : ℚ) ≤ 2 ^ 20 * t
    · rw [List.find?_cons_of_pos (by simpa using c)]
      show |(topValue [s] : ℝ) - _| ≤ _
      have low := lower_le_curve (v := s.1 / 2 ^ 20) (t := t) (by linarith)
      obtain ⟨a, b⟩ := (of_decide_eq_true ok.1).imp (Rat.cast_le (K := ℝ)).2 (Rat.cast_le (K := ℝ)).2
      push_cast at a b; rw [abs_le]; constructor <;> linarith
    · rw [List.find?_cons_of_neg (by simpa using c)]
      exact ih _ ok.2 (curve_le_upper (by linarith))

theorem near_ok : stepsNear 1 sigmoidSteps.reverse = true := by decide +kernel

theorem sigmoid_near (t : ℚ) : |KL.Bf16.sigmoid t - 1 / (1 + Real.exp (-t))| ≤ 1 / 128 :=
  steps_near t _ _ near_ok (by simpa using curve_le_one _)
end

end Proofs.Facts
