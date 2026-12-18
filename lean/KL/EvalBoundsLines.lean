-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsLines.lean: integer ranges, gauges, radii, and bounds on activations and normalizations. -/
import KL.EvalBits
import KL.EvalTables

namespace KL.Eval
open Finset

/-! **Signed integers.** For $b \in \mathbb{N}$, the set $\mathrm{int}(b)$ consists of the integers $x$ with $-2^{b'} \le x < 2^{b'}$, where $b' = \max(b - 1, 0)$. -/
def IsSigned (b : ℕ) (x : ℤ) : Prop := -2 ^ (b - 1) ≤ x ∧ x < 2 ^ (b - 1)

/-! **Unsigned integers.** For $b \in \mathbb{N}$, the set $\mathrm{uint}(b)$ consists of the integers $x$ with $0 \le x < 2^b$. -/
def IsUnsigned (b : ℕ) (x : ℤ) : Prop := 0 ≤ x ∧ x < 2 ^ b

/-! **Inner products under a gauge.** A _gauge_ is a list $G$ of $b$ lists of integers, read as a $b \times b$ matrix in which a missing entry is $0$. For a vector $x$ and $n$ channels, let $(G x)_{ac} = \sum_{j < b} G_{aj}\, x_{n j + c}$. The _inner product under_ $G$ is
$$\langle u, v \rangle_G = \sum_{a < b} \sum_{c < n} (G u)_{ac}\, (G v)_{ac}.$$ -/
def gaugedInner (G : List (List ℤ)) (n : ℕ) (u v : ℕ → ℤ) : ℤ :=
  let mixed (x : ℕ → ℤ) (a c : ℕ) : ℤ :=
    ∑ j ∈ range G.length, (G.getD a []).getD j 0 * x (n * j + c)
  ∑ a ∈ range G.length, ∑ c ∈ range n, mixed u a c * mixed v a c

/-! **The gauge of the two-byte code.** The _gauge of the two-byte code_ (`twoByteCode`) is listed. -/
def gaugeOfTwo : List (List ℤ) := [[96, 128], [320, -256]]

/-! **The gauge of the three-byte code.** The _gauge of the three-byte code_ (`threeByteCode`) is listed. -/
def gaugeOfThree : List (List ℤ) :=
  [[96, 96, 112], [64, -64, 0], [128, 128, -192]]

/-! **Certified radius of a matrix.** Let matrices be indexed by the pairs $(j, i)$ with $j < 2$ and $i < 64$. An integer matrix $A$ _has the certified radius_ $r \in \mathbb{Z}$ if there is an integer matrix $R$ with entries in $[-2^{40}, 3 \cdot 2^{40})$ such that each entry of
$$(r^2 - 2048\, r) I - A - R R^T$$
has absolute value at most $16 r$. -/
def HasRadius (A : ℕ × ℕ → ℕ × ℕ → ℤ) (r : ℤ) : Prop :=
  let head := range 2 ×ˢ range 64
  ∃ R : ℕ × ℕ → ℕ × ℕ → ℤ, ∀ x ∈ head, ∀ y ∈ head,
    (-2 ^ 40 ≤ R x y ∧ R x y < 3 * 2 ^ 40) ∧
    |(if x = y then r ^ 2 - 2048 * r else 0) - A x y -
      ∑ z ∈ head, R x z * R y z| ≤ 16 * r

/-! **The bound on coded inner products.** Let $S_{\max} = 7900000$. -/
abbrev maxSum : ℤ := 7900000

/-! **Bounds of an activation function.** A $3 \times 43$ matrix $c$ of coefficients and a gate scale $a$ are _in bounds_ for $M \in \mathbb{Z}$ if the following holds. Let $\phi$ be the activation function of $c$ (`piecewiseBits`) with the fixed steps (`fixedSteps`), and $f_1$ that of the matrix with rows $0$, $0$ and $c_1$. Let $z = 85 \cdot 2^{15}$.
The entries of $c$ lie in $\mathrm{int}(25)$ (`IsSigned`), and $43 \sum_k c_{jk}^2$ is at most $2^{38}$, $2^{20}$ and $2^{52}$ for $j = 0, 1, 2$. The number $a$ is a positive divisor of $96$ with $a \le 16$. Also $0 \le M$ and $M S_{\max} < 2^{45}$ (`maxSum`).
There are $u \in \mathrm{int}(22)$, $w \in \mathrm{uint}(22)$ and $N \in \mathrm{uint}(27)$ (`IsUnsigned`) with the properties below.
For all $k < 27$, we have $0 \le c_{0, k + 1}$, $c_{0, k + 1} w \le 2^k$, $c_{1, k + 1} = 0$ and $c_{2, k + 1} = u\, c_{0, k + 1}$.
For each listed $s$ and $x = \pm 2^{15} s$, both $|\phi(x)|$ and $|\phi(x - 1)|$ are at most $M$. Further, $1 \le (N + 1) w - (a S_{\max} - z) \le 2^{28}$, and
$$|\phi(z) + (f_1(z) + u) N| \le M, \qquad |\phi(-z - 1) - (f_1(-z - 1) + u) N| \le M.$$ -/
def ActivationFits (c : ℕ → ℕ → ℤ) (a M : ℤ) : Prop :=
  let φ := piecewiseBits fixedSteps ⟨3, fun j => ⟨43, c j⟩⟩
  let f₁ := piecewiseBits fixedSteps
    ⟨3, fun j => ⟨43, if j = 2 then c 1 else 0⟩⟩
  let z : ℤ := 85 * 2 ^ 15
  (∀ j < 3, (∀ k < 43, IsSigned 25 (c j k)) ∧
    43 * ∑ k ∈ range 43, c j k ^ 2 ≤ 2 ^ [38, 20, 52].getD j 0) ∧
  (0 < a ∧ a ≤ 16 ∧ a ∣ 96 ∧ 0 ≤ M ∧ M * maxSum < 2 ^ 45) ∧
  ∃ u w N, (IsSigned 22 u ∧ IsUnsigned 22 w ∧ IsUnsigned 27 N) ∧
  (∀ k < 27, 0 ≤ c 0 (k + 1) ∧ c 0 (k + 1) * w ≤ 2 ^ k ∧
    c 1 (k + 1) = 0 ∧ c 2 (k + 1) = u * c 0 (k + 1)) ∧
  (∀ s ∈ [(0 : ℤ), 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 21, 29, 37, 45,
    53, 69, 85], ∀ x ∈ [2 ^ 15 * s, -2 ^ 15 * s],
    |φ x| ≤ M ∧ |φ (x - 1)| ≤ M) ∧
  (N + 1) * w - (a * maxSum - z) ∈ Set.Icc 1 (2 ^ 28) ∧
  |φ z + (f₁ z + u) * N| ≤ M ∧
  |φ (-z - 1) - (f₁ (-z - 1) + u) * N| ≤ M

/-! **Lengths that a normalization takes.** Integers $\epsilon$ and $g$ _take_ the length $\ell \in \mathbb{Z}$ under limits $(e, b, c) \in \mathbb{Z} \times \mathbb{N} \times \mathbb{N}$ if $\epsilon \in \mathrm{uint}(90)$ (`IsUnsigned`), $g \in \mathrm{uint}(44)$, $e^2 \le \epsilon$, and some $L \in \mathrm{uint}(b)$ satisfies
$$\ell^2 + \epsilon < L^2, \qquad g L < 2^{32} (2^c - 1).$$ -/
def NormTakes (ε g e : ℤ) (b c : ℕ) (ℓ : ℤ) : Prop :=
  IsUnsigned 90 ε ∧ IsUnsigned 44 g ∧ e ^ 2 ≤ ε ∧ ∃ L, IsUnsigned b L ∧
    ℓ ^ 2 + ε < L ^ 2 ∧ g * L < 2 ^ 32 * (2 ^ c - 1)

end KL.Eval
