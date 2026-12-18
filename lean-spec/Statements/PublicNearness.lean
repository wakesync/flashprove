-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Nearness
import KL.EvalTransformer
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **Piecewise SiLU approximations.** A function $f$ on the integers is a _piecewise SiLU approximation up to $R$_ if it is a SiLU approximation up to $R$ (`IsNearSilu`), and the following holds for some real numbers $n$, $v$, $\sigma$ and $\gamma$. The input unit $64 \le n \le 2 R / 7$ and the output unit $v > 0$ may be other than there. The _least interval length_ is $\sigma \le n / 2$, and the _additive tolerance_ $\gamma > 0$ is at most $\sigma / 4$ and $R / 4096$. Below, $|x|$ and $|y|$ are at most $R$.
$f(x) / v$ is within $1/8$ and within $(|x| / 16 + \sigma / 32 + \gamma) / n$ of $\operatorname{silu}(x / n)$.
Each $x$ has an interval $[a_x, b_x]$ of length at least $\sigma$ with $0 \le a_x \le |x| \le b_x$. Let $d = (f(x) - f(y)) / v$ and $\varepsilon = (\sigma / 16 + 4 \gamma) / n$. Let $x$ and $y$ be both negative or both nonnegative.
If $a_x < |y| < b_x$, then $a_y = a_x$. If $a_y < a_x$, then $b_y = a_x$ or $b_y + \sigma \le a_x$.
If $a_y = a_x$, then $d$ is within $(1/15 + \sigma / 2n) |x - y| / n + \varepsilon$ of $s (x - y) / n$, where $s$ is the derivative of $\operatorname{silu}$ at $\pm a_x / n$, on the side of $x$.
If $b_y = a_x$, then $|d| \le (2 |x - y| + (b_y - a_y) / 8) / n + \varepsilon$. -/
def IsCloseToSilu (f : ℤ → ℤ) (R : ℕ) : Prop :=
  let silu (t : ℝ) : ℝ := t * Real.sigmoid t
  IsNearSilu f R ∧ ∃ (n v σ γ : ℝ) (a b : ℤ → ℝ),
    (64 ≤ n ∧ 7 * n ≤ 2 * R ∧ 0 < v) ∧
    (0 < γ ∧ 4 * γ ≤ σ ∧ 4096 * γ ≤ R ∧ 2 * σ ≤ n) ∧
    ∀ x : ℤ, |x| ≤ R →
      |f x / v - silu (x / n)| ≤
        min (1 / 8) ((|x| / 16 + σ / 32 + γ) / n) ∧
      (0 ≤ a x ∧ a x ≤ |x| ∧ |x| ≤ b x ∧ a x + σ ≤ b x) ∧
      ∀ y : ℤ, |y| ≤ R →
        let d : ℝ := (f x - f y) / v
        let ε := (σ / 16 + 4 * γ) / n
        (x < 0 ↔ y < 0) →
          ((a x < |y| → |y| < b x → a y = a x) ∧
            (a y < a x → b y = a x ∨ b y + σ ≤ a x)) ∧
          (a y = a x →
            let s := deriv silu ((if x < 0 then -a x else a x) / n)
            |d - s * ((x - y) / n)| ≤
              (1 / 15 + σ / n / 2) * (|x - y| / n) + ε) ∧
          (b y = a x →
            |d| ≤ (2 * |x - y| + (b y - a y) / 8) / n + ε)

/-! **SiLU-faithful gates.** The gate of an MLP with weights (`KL.Eval.Int.MLP.apply`) is _SiLU-faithful_ on a byte vector $F$ if the following holds for each neuron $n$ and its neuron group $j = \lfloor n / 128 \rfloor$, where $R$ is the bound on the sums of its coded linear map (`KL.Eval.Int.CodedLinear`). The function $x \mapsto \varphi_j(\sigma^g_j x)$ is a piecewise SiLU approximation up to $R$ (`IsCloseToSilu`), and $|(W^g F)_n| \le R$. -/
def FollowsSilu (M : Int.MLP) (W : Int.MLPWeights) (F : Vec ℤ) : Prop :=
  ∀ n < M.hidden,
    let j := n / 128
    let activation (x : ℤ) := M.act.at j (M.gateScale.getD j 0 * x)
    IsCloseToSilu activation M.gateUp.maxSum ∧
    |dot F.size F (W.gate n)| ≤ M.gateUp.maxSum

/-! **Attention with bounded lost softmax weight.** An attention block (`KL.Eval.Int.Attention.mix`) _has bounded lost softmax weight_ at context length $c$ if the following holds. The table $T$ of its softmax is an exponential approximation (`IsNearExp`), and each attention head's scale $\sigma_h$, which is $\sigma^{pv}_h$ there, is at least $18 \cdot 8192 \, T(0)$.
Take a position $t < c$, which attends to $m + 1$ positions. If the blockwise case of the softmax doesn't apply (`KL.Eval.Int.Softmax.weights`), then $m < 8192$.
Let it apply, with blocks of $n$ positions, rescaling factors $G_0, G_1, \dots$, and $\Delta = 2^{k + 1}$ for the shift $k$ of $T$. Let $\rho = G_1 / G_0$ and $\nu = \Delta / \ln(1 / \rho)$. Then $G_0 \ge 2^{22}$, $1/4 \le \rho \le 3/4$ and $\nu \ge 64$. Take integer attention scores $s_0, \dots, s_m$ with maximum $s$, their softmax weights $p_j$ with sum $P$, and $f$ extra bits, and let $y_j = e^{(s_j - s) / \nu}$.
Each $p_j$ is nonnegative, and $p_j / (G_0 T(0))$ is within $y_j / 15 + 1/2000 + 1 / G_0$ of $y_j$.
The $y_j$ with $p_j = 0$ add up to at most $65 \, n \, Y / (2^{22} \rho) + (m + 1) / G_0$, where $Y$ is the sum of the others.
For each head, $\lfloor (2^{f + 1} \sigma_h + P) / (2 P) \rfloor \ge 16$. -/
def HasBoundedLostWeight (A : Int.Attention) (c : ℕ) : Prop :=
  let T := A.softmax.curve.at
  let σ (h : ℕ) := A.pvScale.getD h 0
  (IsNearExp T ∧ ∀ h < A.heads, 18 * 8192 * T 0 ≤ σ h) ∧
  ∀ t < c,
    let m := t - A.mask.elim 0 (t - t % ·)
    let Applies (B : Int.Blockwise) := B.chunk ≤ t ∧ B.block ≤ m
    ((∀ B ∈ A.softmax.blockwise, ¬ Applies B) → m < 8192) ∧
    ∀ B ∈ A.softmax.blockwise, Applies B →
      let G (e : ℕ) : ℝ := B.rescaleFactors.getD e 0
      let ρ := G 1 / G 0
      let ν := 2 ^ (A.softmax.curve.shift + 1) / Real.log (1 / ρ)
      (2 ^ 22 ≤ G 0 ∧ 1 / 4 ≤ ρ ∧ ρ ≤ 3 / 4 ∧ 64 ≤ ν) ∧
      ∀ score : Vec ℤ,
        let (p, f) := A.softmax.weights t m score
        let y j := Real.exp ((score j - largest score m : ℤ) / ν)
        let seen := range (m + 1)
        let P := ∑ j ∈ seen, p j
        (∀ j ≤ m, 0 ≤ p j ∧ |p j / (G 0 * T 0) - y j| ≤
          y j / 15 + 1 / 2000 + 1 / G 0) ∧
        ∑ j ∈ seen with p j = 0, y j ≤ 65 * B.block / (2 ^ 22 * ρ) *
          ∑ j ∈ seen with p j ≠ 0, y j + (m + 1) / G 0 ∧
        ∀ h < A.heads, 16 ≤ (2 ^ (f + 1) * σ h + P) / (2 * P)

end Statements
