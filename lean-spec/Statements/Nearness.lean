-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalInt
set_option autoImplicit false
noncomputable section
open Finset KL.Eval
open scoped Classical
namespace Statements

/-! **Exponential approximations.** A function $f$ on the integers is an _exponential approximation_ if $f(0) > 0$ and the following holds for some real number $n \ge 64$, the _input unit_. For all integers $x \ge 0$, with $y = e^{-x/n}$, $|f(x) / f(0) - y|$ is at most $y / 16 + 2^{-12}$ and at most $y / 3 + 2^{-16}$. -/
def IsNearExp (f : ℤ → ℤ) : Prop :=
  0 < f 0 ∧ ∃ n : ℝ, 64 ≤ n ∧ ∀ x : ℤ, 0 ≤ x →
    let y := Real.exp (-x / n)
    |f x / f 0 - y| ≤ min (y / 16 + 1 / 2 ^ 12) (y / 3 + 1 / 2 ^ 16)

/-! **Sigmoid approximations.** A function $f$ on the integers is a _$k$-bit sigmoid approximation_ if, for some real number $n \ge 64$ and all integers $x$, $f(x) / 2^k$ is within $2^{-7}$ of $1 / (1 + e^{-x/n})$. -/
def IsNearSigmoid (k : ℕ) (f : ℤ → ℤ) : Prop :=
  ∃ n : ℝ, 64 ≤ n ∧ ∀ x : ℤ,
    |f x / 2 ^ k - Real.sigmoid (x / n)| ≤ 1 / 128

/-! **SiLU approximations.** Let $\operatorname{silu}(t) = t / (1 + e^{-t})$. A function $f$ on the integers is a _SiLU approximation up to $R$_ if the following holds for some real numbers $n$ and $v$, the _input unit_ and the _output unit_, with $64 \le n \le 2R/7$ and $v > 0$.
For all integers $x$ with $|x| \le R$, $f(x) / v$ is within $1/8$ of $\operatorname{silu}(x / n)$.
Let $m(a)$ be the mean of $f(\lfloor n t \rfloor) / v - \operatorname{silu}(t)$ over $t = a + (2k - 63)/128$ with $0 \le k < 64$. For $a = 1$ and $a = 3$, $|m(a) + m(-a)| / 2 \le 1/40$ and $|m(a) - m(-a)| / 2 \le 1/64$. Moreover, $|m(1) + m(-1) - m(3)/4 - 3 m(-3)/4| \le 1/36$. -/
def IsNearSilu (f : ℤ → ℤ) (R : ℤ) : Prop :=
  let silu (t : ℝ) : ℝ := t * Real.sigmoid t
  ∃ n v : ℝ, 64 ≤ n ∧ 7 * n ≤ 2 * R ∧ 0 < v ∧
    (∀ x : ℤ, |x| ≤ R → |f x / v - silu (x / n)| ≤ 1 / 8) ∧
    let error (t : ℝ) : ℝ := f ⌊n * t⌋ / v - silu t
    let m (a : ℝ) : ℝ :=
      (∑ k ∈ range 64, error (a + (2 * k - 63) / 128)) / 64
    (∀ a ∈ [1, 3], |m a + m (-a)| / 2 ≤ 1 / 40 ∧
      |m a - m (-a)| / 2 ≤ 1 / 64) ∧
    |m 1 + m (-1) - m 3 / 4 - 3 * m (-3) / 4| ≤ 1 / 36

end Statements
