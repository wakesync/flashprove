-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.TableTest
import Statements.Nearness
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

def Goal.integerTablesAreNear : Prop :=
  ∀
    (passes : testFixedTables () = true),
    ((∀ s ∈ Icc 6 40, IsNearExp (Int.ExpTable.exp16 s).at ∧
      IsNearExp (Int.ExpTable.exp18 s).at) ∧ IsNearExp General.exp) ∧
    ((∀ s ∈ Icc 12 48,
      IsNearSigmoid 10 (Int.SigmoidTable.sigmoid10 s).at ∧
      IsNearSigmoid 11 (Int.SigmoidTable.sigmoid11 s).at) ∧
      IsNearSigmoid 11 General.sigmoid) ∧
    ∀ (T : Int.LogPosition) t, let k := (t + T.offset) / T.floor
      k < 32 → T.at t =
        ⌊2 ^ 11 * (1 + Real.log (1 + k) / 10) + 1 / 2⌋

def Goal.hybridTablesAreNear : Prop :=
  ∀
    (passes : testFixedTables () = true),
    (IsNearExp Hybrid.exp ∧ IsNearSigmoid 30 Hybrid.sigmoid.value) ∧
    (∀ high, ∀ C ∈ [Hybrid.siluX high, Hybrid.siluZ high, Hybrid.siluBC],
      ∀ last ∈ C.pieces.getLast?,
        IsNearSilu C.value (2 ^ C.k * (last.start + 2 ^ C.h) - 1)) ∧
    (∀ k ∈ [12, 13], ∃ n v : ℝ, 64 ≤ n ∧ n ≤ 2 ^ k ∧ 0 < v ∧
      ∀ x : ℤ, x ≤ 255 * 2 ^ k →
        |Hybrid.relu2 k (k - 7) x / v - (max x 0 / n) ^ 2| ≤
          1 / 3 + |x / n| / 16) ∧
    (∃ n : ℝ, 64 ≤ n ∧ 100 * n ≤ 2 ^ 25 - 1 ∧ ∀ x : ℤ, x < 2 ^ 25 →
      let s := Real.log (1 + Real.exp (x / n))
      |2 ^ (Hybrid.logSoftplus.value x / 2 ^ 22 : ℝ) - s| ≤
        s / 32 + 1 / 2 ^ 16) ∧
    ∀ (extended : Bool) (x : ℤ),
      let p : ℝ := 2 ^ (x / 2 ^ 22 : ℝ)
      (x < 6 * 2 ^ 22 →
        |Hybrid.exp2Decay.valueInScan extended x / 2 ^ 26 - p| ≤
          p / 64 + 1 / 2 ^ if extended then 22 else 16) ∧
      (extended → x < 18 * 2 ^ 22 →
        |Hybrid.exp2Weight.valueInScan extended x / 2 ^ 17 - p| ≤
          p / 64 + 1 / 2 ^ 11)

def Goal.bf16TablesAreNear : Prop :=
  ∀ (x : ℚ),
    |Bf16.sigmoid x - Real.sigmoid x| ≤ 1 / 128 ∧
    ((0 ≤ x → x < 144 → Bf16.exp2Neg x * (2 : ℝ) ^ (x : ℝ) ∈
      Set.Icc 0.99636 1.003744) ∧
    (x < 168 → Bf16.exp2NegBin ⌊256 * x⌋ * (2 : ℝ) ^ (x : ℝ) ∈
      Set.Icc 0.998 1.002)) ∧
    (let y : ℝ := x * Real.sigmoid x
    if x < -25345 / 256 then Bf16.silu x = 0 else
      x ≤ 2 ^ 132 → 1 / 2 ^ 136 < |x| → |Bf16.silu x - y| ≤
        (if -8 ≤ x then 0.0134 else 0.091) * |y|) ∧
    (x < 2 ^ 15 → ∃ y, Bf16.relu2 x = y ^ 2 ∧
      |y - max x 0| ≤ |x| / 256 + 1 / 2 ^ 20) ∧
    (testFixedTables () = true →
      |Bf16.sigmoidLut x - Real.sigmoid x| ≤ 1 / 128 ∧
      (x < 2 ^ 15 → let s := Real.log (1 + 2 ^ (x : ℝ))
        |2 ^ (Bf16.logSoftplus x / 2 ^ 20 : ℝ) - s| ≤ s / 32 + 1 / 2 ^ 16) ∧
      ∀ P b sign, (P, b, sign) ∈ [(Bf16.exp2Bits18, 18, 1),
          (Bf16.exp2Bits13, 13, 1), (Bf16.exp2NegBits14, 14, -1),
          (Bf16.exp2NegBits12, 12, (-1 : ℝ))] →
        ∀ z : ℤ,
          let y : ℝ := 2 ^ (sign * (z % 2 ^ 20 : ℤ) / 2 ^ 20)
          |Bf16.hornerFraction P z / 2 ^ b - y| ≤ y / 64)

end Statements
