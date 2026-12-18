-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Statements.Nearness
import Proofs.Facts.Blockwise
import Proofs.Facts.Softmax
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **A softmax over at most 8192 positions loses little on positions of low weight.** Let $f$ be an exponential approximation (`IsNearExp`). There is a real number $n \ge 64$ with the following property. Take $t < 8192$ and integer attention scores $s_0, \dots, s_t$ with maximum $s$ (`KL.Eval.largest`). Let $p_j = f(s - s_j)$ have the sum $P$, and let $y_j = e^{(s_j - s)/n}$ have the sum $Y$.
Then $P / f(0)$ is within $Y / 3 + 1/8$ of $Y$.
The $y_j$ with $p_j \le 0$ add up to at most $3/16$.
If $\sigma \ge 18 \cdot 8192 \, f(0)$ is an integer, then $\lfloor \sigma / P \rfloor \ge 16$. -/
theorem softmaxLosesLittle (f : ℤ → ℤ) (near : IsNearExp f) :
    ∃ n : ℝ, 64 ≤ n ∧ ∀ t < 8192, ∀ score : ℕ → ℤ,
      let s := largest score t
      let p (j : ℕ) : ℤ := f (s - score j)
      let P := ∑ j ∈ range (t + 1), p j
      let y (j : ℕ) := Real.exp ((score j - s : ℤ) / n)
      let Y := ∑ j ∈ range (t + 1), y j
      |P / f 0 - Y| ≤ Y / 3 + 1 / 8 ∧
      ∑ j ∈ range (t + 1) with p j ≤ 0, y j ≤ 3 / 16 ∧
      ∀ σ, 18 * 8192 * f 0 ≤ σ → 16 ≤ σ / P := by
  with_reducible_and_instances exact @Proved.softmaxLosesLittle f near

/-! **The blockwise softmax of int_hybrid loses little up to 2^17 positions.** Let the test of the fixed tables pass (`TestingTools`). Take a position $t < 2^{17}$ and integer attention scores $s_j$.
Let $p_j$ be the weights of $s_0, \dots, s_t$ under the blockwise softmax with the numbers that the bounds allow (`KL.Eval.Hybrid.Blockwise`, `KL.Eval.Hybrid.Block.InBounds`). Let $G = 2^{44}$, $\rho = 1877004 / 2^{22}$ and $\nu = 2^{17} / \ln(1 / \rho)$. Let $s$ be the largest of these attention scores, and $y_j = e^{(s_j - s) / \nu}$ for $j \le t$. Let $Y_0$ be the sum of the $y_j$ with $p_j = 0$, and $Y_1$ the sum of the others. Then the following holds.

- $|p_j / G - y_j| \le y_j / 15 + 1 / 2000 + 2^{-21}$ for all $j \le t$.
- $Y_0 \le 65\, Y_1 / (2^9 \rho) + (t + 1) / 2^{21}$.
- $\lfloor 2^{68} / \sum_{j \le t} p_j \rfloor \ge 64$. -/
theorem blockwiseSoftmaxLosesLittle
    (passes : testingTools.fixedTablesPass () = true)
    (t : ℕ) (within : t < 2 ^ 17) (score : Vec ℤ) :
    let p := Hybrid.Blockwise.weights ⟨8192, 2048, 22, 5⟩ score t
    let ρ : ℝ := 1877004 / 2 ^ 22
    let ν := 2 ^ 17 / Real.log (1 / ρ)
    let y j := Real.exp ((score j - largest score t : ℤ) / ν)
    let seen := range (t + 1)
    (∀ j ≤ t, |p j / 2 ^ 44 - y j| ≤ y j / 15 + 1 / 2000 + 1 / 2 ^ 21) ∧
    ∑ j ∈ seen with p j = 0, y j ≤ 65 / (2 ^ 9 * ρ) *
      ∑ j ∈ seen with p j ≠ 0, y j + (t + 1) / 2 ^ 21 ∧
    64 ≤ 2 ^ 68 / ∑ j ∈ seen, p j := by
  with_reducible_and_instances exact @Proved.blockwiseSoftmaxLosesLittle passes t within score

end Statements
