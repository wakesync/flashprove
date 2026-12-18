-- Copyright 2026 Anthropic PBC. Cf. Hugging Face transformers (Copyright 2025 The LLAMA4 and HuggingFace Inc. team; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Statements.Nearness
import Proofs.Facts.Tables
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **The fixed tables of int_transformer and int_general approximate exact functions.** Let the test of the fixed tables pass (`TestingTools`).
The tables exp16 and exp18 at shifts from $6$ to $40$ (`KL.Eval.Int.ExpTable.at`) and the exponential of int_general (`KL.Eval.General.exp`) are exponential approximations (`IsNearExp`).
The tables sigmoid10 and sigmoid11 at shifts from $12$ to $48$ (`KL.Eval.Int.SigmoidTable.at`) are, respectively, $10$-bit and $11$-bit sigmoid approximations (`IsNearSigmoid`). The sigmoid of int_general (`KL.Eval.General.sigmoid`) is an $11$-bit sigmoid approximation.
Take an attention temperature with floor $n$ and offset $o$ and a position $t$, and let $k = \lfloor (t + o) / n \rfloor$, which is $0$ for $n = 0$. If $k < 32$, the temperature factor $\nu_t$ (`KL.Eval.Int.LogPosition.at`) is the integer nearest to $2^{11} (1 + \ln(1 + k) / 10)$. -/
theorem integerTablesAreNear
    (passes : testingTools.fixedTablesPass () = true) :
    ((∀ s ∈ Icc 6 40, IsNearExp (Int.ExpTable.exp16 s).at ∧
      IsNearExp (Int.ExpTable.exp18 s).at) ∧ IsNearExp General.exp) ∧
    ((∀ s ∈ Icc 12 48,
      IsNearSigmoid 10 (Int.SigmoidTable.sigmoid10 s).at ∧
      IsNearSigmoid 11 (Int.SigmoidTable.sigmoid11 s).at) ∧
      IsNearSigmoid 11 General.sigmoid) ∧
    ∀ (T : Int.LogPosition) t, let k := (t + T.offset) / T.floor
      k < 32 → T.at t =
        ⌊2 ^ 11 * (1 + Real.log (1 + k) / 10) + 1 / 2⌋ := by
  with_reducible_and_instances exact @Proved.integerTablesAreNear passes

/-! **The fixed tables of int_hybrid approximate exact functions.** Let the test of the fixed tables pass (`TestingTools`).
The function $\exp^-$ (`KL.Eval.Hybrid.exp`) is an exponential approximation (`IsNearExp`), and $\operatorname{sigmoid}$ (`KL.Eval.Hybrid.sigmoid`) is a $30$-bit sigmoid approximation (`IsNearSigmoid`).
Take any of the five SiLU tables (`KL.Eval.Hybrid.siluX`, `KL.Eval.Hybrid.siluX`, `KL.Eval.Hybrid.siluX`), with $k$ and $M$ as in the definition of its value (`KL.Eval.Hybrid.Silu.value`). As a function on the integers, this value is a SiLU approximation up to $2^k M - 1$ (`IsNearSilu`).
Let $k \in \{12, 13\}$, and let $f = \operatorname{relu2}_{k, k - 7}$ (`KL.Eval.Hybrid.relu2`). There are real numbers $n \in [64, 2^k]$ and $v > 0$ such that, for all integers $x \le 255 \cdot 2^k$,
$$\big| f(x) / v - (\max(x, 0) / n)^2 \big| \le 1/3 + |x / n| / 16.$$
Let $f = \operatorname{logsoftplus}$ (`KL.Eval.Hybrid.sigmoid`). There is a real number $n$ with $64 \le n \le (2^{25} - 1)/100$ such that, for all integers $x < 2^{25}$ and $s = \ln(1 + e^{x/n})$,
$$\big| 2^{f(x)/2^{22}} - s \big| \le s/32 + 2^{-16}.$$
Take a scan mode (standard or extended scan) and an integer $x$, and let $y = x / 2^{22}$. Let $g$ and $g'$ be the values in this scan mode (`KL.Eval.Hybrid.Exp2.value`) of the decay table and the weight table (`KL.Eval.Hybrid.exp2Decay`, `KL.Eval.Hybrid.exp2Decay`).

- If $y < 6$, then $|g(x) / 2^{26} - 2^y| \le 2^y / 64 + 2^{-16}$. In the extended scan this holds with $2^{-22}$ in place of $2^{-16}$.
- If $y < 18$ and the scan is extended, then $|g'(x) / 2^{17} - 2^y| \le 2^y / 64 + 2^{-11}$. -/
theorem hybridTablesAreNear
    (passes : testingTools.fixedTablesPass () = true) :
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
          p / 64 + 1 / 2 ^ 11) := by
  with_reducible_and_instances exact @Proved.hybridTablesAreNear passes

/-! **The fixed functions of bf16 approximate exact functions.** Let $x$ be a rational number.
The rounded sigmoid of $x$ (`KL.Eval.Bf16.sigmoid`) is within $2^{-7}$ of $1 / (1 + e^{-x})$.
Take the functions $D$ and $\tilde D$ (`KL.Eval.Bf16.exp2Neg`, `KL.Eval.Bf16.exp2NegBin`).

- If $0 \le x < 144$, then $0.99636 \le 2^x D(x) \le 1.003744$.
- If $x < 168$, then $0.998 \le 2^x \tilde D(\lfloor 256 x \rfloor) \le 1.002$.
Let $z = \operatorname{silu}(x)$ (`KL.Eval.Bf16.silu`), and let $y = x / (1 + e^{-x})$.

- If $x < -25345/256$, then $z = 0$.
- If $-25345/256 \le x < -8$, then $|z - y| \le 0.091 \, |y|$.
- If $-8 \le x \le 2^{132}$ and $|x| > 2^{-136}$, then $|z - y| \le 0.0134 \, |y|$.
If $x < 2^{15}$, then $\operatorname{relu2}(x)$ (`KL.Eval.Bf16.relu2`) is the square of a rational number within $|x| / 256 + 2^{-20}$ of $\max(x, 0)$.
Let the test of the fixed tables pass (`TestingTools`).

- The tabulated sigmoid of $x$ (`KL.Eval.Bf16.sigmoidLut`) is within $2^{-7}$ of $1 / (1 + e^{-x})$.
- Let $l = \operatorname{logstep}(x)$ (`KL.Eval.Bf16.logSoftplus`) and $s = \ln(1 + 2^x)$. If $x < 2^{15}$, then $|2^{l / 2^{20}} - s| \le s / 32 + 2^{-16}$.
- Let $P^{\pm}_b$ be one of $P^+_{18}$ (`KL.Eval.Bf16.exp2Bits18`), $P^+_{13}$, $P^-_{14}$ and $P^-_{12}$. Take an integer $z$ and $f = (z \bmod 2^{20}) / 2^{20}$. Then $P^{\pm}_b(z) / 2^b$ (`KL.Eval.Bf16.PiecewisePolynomial`) is within $2^{\pm f} / 64$ of $2^{\pm f}$. -/
theorem bf16TablesAreNear (x : ℚ) :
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
    (testingTools.fixedTablesPass () = true →
      |Bf16.sigmoidLut x - Real.sigmoid x| ≤ 1 / 128 ∧
      (x < 2 ^ 15 → let s := Real.log (1 + 2 ^ (x : ℝ))
        |2 ^ (Bf16.logSoftplus x / 2 ^ 20 : ℝ) - s| ≤ s / 32 + 1 / 2 ^ 16) ∧
      ∀ P b sign, (P, b, sign) ∈ [(Bf16.exp2Bits18, 18, 1),
          (Bf16.exp2Bits13, 13, 1), (Bf16.exp2NegBits14, 14, -1),
          (Bf16.exp2NegBits12, 12, (-1 : ℝ))] →
        ∀ z : ℤ,
          let y : ℝ := 2 ^ (sign * (z % 2 ^ 20 : ℤ) / 2 ^ 20)
          |Bf16.hornerFraction P z / 2 ^ b - y| ≤ y / 64) := by
  with_reducible_and_instances exact @Proved.bf16TablesAreNear x

end Statements
