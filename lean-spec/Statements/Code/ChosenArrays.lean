-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.VerifierDescription
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **All but a few places.** A property holds at _all but $e$ of $n$ places_ if it fails for at most $e$ numbers below $n$. -/
def AllBut (e n : ℕ) (property : ℕ → Prop) : Prop :=
  Nat.count (¬ property ·) n ≤ e

/-! **Decoding an oracle.** Let arrays $f$, $z$ and $a$ be an oracle, two points and the answers at them. Row $r$ of the _decoded matrix_ consists of the coefficients of a polynomial $w$ of given length, which is chosen (`chosen`) by these conditions.

- $w(z_j) = a(j, r)$ at both points, where the terms of the columns that the code skips are left out.
- $w(x_i) = f(i, r)$ at all but $e$ of the first $n$ points $x_i$ of the code (`codePoint`).

The column is the first index, and the row the second. -/
def decodedRows (σ : Arrays Scalar) (O : KL.Word) : List ℕ → Scalar :=
  within [O.code.len - 1, O.rows - 1] fun l =>
    let r := l.getD 1 0
    let Fits (w : ℕ → Scalar) : Prop :=
      let value first x := ∑ k ∈ Finset.Ico first O.code.len, w k * x ^ k
      (∀ j < 2, σ O.ans [j, r] = value O.code.skip (σ O.z [j])) ∧
        AllBut O.code.e O.code.n fun i =>
          σ O.f [i, r] = value 0 (codePoint i)
    (chosen Fits).elim 0 fun w => w (l.headD 0)

/-! **Decoding a binary oracle.** Here the oracle $f$ has $2^b$ rows of 64-bit words, and the $m + 1$ points $z$ and the answers $a$ are elements of $\mathbb{E}$ (`binaryView`). Linear combinations $w_r$ of a given number of the first functions of the novel basis (`novelBasis`) are chosen (`chosen`) for all rows $r$ at once, with each coefficient given by two 64-bit words (`binaryElement`).
- $w_r(z_j) = a(2^b j + r)$ for all rows and points, where the terms that the code skips are left out.
- At all but $e$ of the first $n$ points $x_i$ of the binary code (`binaryPoint`), $w_r(x_i) = f(i, r)$ for all rows.
The array has 64-bit word $h$ of coefficient $k$ of $w_r$ at $(k, r, h)$. -/
def decodedBinary (σ : Arrays Scalar) (O : KL.Root) : List ℕ → Scalar :=
  let E := binaryView σ
  let Fits (w : ℕ → ℕ → KL.Ef) : Prop :=
    let value first r x := ∑ k ∈ Finset.Ico first O.code.len,
      binaryElement ((w k r).c0.v.toNat + 2 ^ 64 * (w k r).c1.v.toNat) *
        novelBasis k x
    (∀ j ≤ O.more, ∀ r < 2 ^ O.bits,
      E (8 * O.ans + 2) [2 ^ O.bits * j + r] =
        value O.code.skip r (E (8 * O.z + 2) [j])) ∧
    AllBut O.code.e O.code.n fun i => ∀ r < 2 ^ O.bits,
      E (8 * O.f + 1) [i, r] = value 0 r (binaryPoint i)
  within [O.code.len - 1, 2 ^ O.bits - 1, 1] fun l =>
    (chosen Fits).elim 0 fun w =>
      let x := w (l.headD 0) (l.getD 1 0)
      (if l.getD 2 0 = 0 then x.c0 else x.c1).v.toNat

/-! **Decoding a folded oracle.** Here each symbol of the oracle $f$ has $16$ 64-bit words, and there are seven points $z$ and answers $a$ in $\mathbb{E}$ (`binaryView`). One polynomial $w$ of given length is chosen (`chosen`), with 64-bit words as coefficients (`wordElement`).
- $w(z_j) = a(j)$ at all points, where the terms that the code skips are left out.
- For at least a given number of the $i < n$, $w(\alpha^j x) = f(i, j)$ for all $j < 16$. Here $\alpha$ is the generator of $\mathbb{B}$ (`WordField`), and $x$ is point $2^{31} + (i \bmod 2^{31})$ of the binary code (`binaryPoint`).
The array has coefficient $2k + h$ at $(k, h)$. -/
def decodedFolded (σ : Arrays Scalar) (O : KL.Folded) :
    List ℕ → Scalar :=
  let E := binaryView σ
  let Fits (w : ℕ → HashCore.Bf) : Prop :=
    let value first x := ∑ k ∈ Finset.Ico first O.code.len,
      binaryElement (w k).v.toNat * x ^ k
    (∀ k ≥ O.code.len, (w k).v = 0) ∧
    (∀ j < 7, E (8 * O.ans + 2) [j] =
      value O.code.skip (E (8 * O.z + 2) [j])) ∧
    O.code.agree ≤ O.code.n.count fun i => ∀ j < 16,
      E (8 * O.f + 1) [i, j] =
        value 0 (E 5 [] ^ j * binaryPoint (2 ^ 31 + i % 2 ^ 31))
  within [O.code.len / 2 - 1, 1] fun l =>
    (chosen Fits).elim 0 fun w => (w (2 * l.headD 0 + l.getD 1 0)).v.toNat

/-! **A nearby array with given sums.** Let $K$, $y$ and $r$ be arrays, and let $l$ run over a shape. An array $x$ _has the sums_ if $\sum_{i < n} x(i, l)\, K(i, t) = y(t, l)$ for all $l$ and all $t < m$. The _nearby array_ is $r$ if $r$ has the sums. Otherwise it is chosen (`chosen`) so that it has the sums and, at all but $e$ of the $n$ places $i$, agrees with $r$ at every $(i, l)$. -/
def nearbyArray (σ : Arrays Scalar) (N : KL.Near) : List ℕ → Scalar :=
  let HasSums (x : List ℕ → Scalar) : Prop :=
    ∀ t < N.m, ∀ l ∈ indicesWithin N.rows, σ N.y (t :: l) =
      ∑ i ∈ Finset.range N.n, x (i :: l) * σ N.K [i, t]
  within ((N.n - 1) :: N.rows) <| if HasSums (σ N.r) then σ N.r else
    (chosen fun x => HasSums x ∧ AllBut N.e N.n fun i =>
      ∀ l ∈ indicesWithin N.rows, x (i :: l) = σ N.r (i :: l)).getD 0

/-! **Solving at a place.** Let some variables be _parameters_, and number their assignments in order (`flatIndex`). An array _solves_ a condition _at place $i$_ if the following holds when it is put under a given number, for some choice of the listed _inner_ arrays. The condition holds at every assignment $e$ with $e(v) \le \mathrm{top}(v)$ whose restriction to the parameters has number $i$. -/
def SolvesAt (σ : Arrays Scalar) (id : ℕ) (inner : List ℕ)
    (parameters : List KL.Var) (i : ℕ) (x : List ℕ → Scalar)
    (condition : Arrays Scalar → (KL.Var → ℕ) → Prop) : Prop :=
  ∃ τ : Arrays Scalar, τ id = x ∧ (∀ j ∉ id :: inner, τ j = σ j) ∧
    ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
      flatIndex (parameters.map (·.top))
        (parameters.map e) = i → condition τ e

/-! **Solved arrays.** The entries of a _solved array_ with first index $i$ are those of an array that is chosen (`chosen`) to solve the following condition at place $i$. Some listed terms have the value $0$ (`valueOfTerms`), and the values of others are integers in listed ranges. -/
def solvedArray (σ : Arrays Scalar) (T : KL.Table) : List ℕ → Scalar :=
  within (((T.ps.map (·.top + 1)).prod - 1) :: T.rows.map (·.top))
    fun l => (chosen fun x =>
      SolvesAt σ T.T T.inner T.ps (l.headD 0) x fun τ e =>
        (∀ terms ∈ T.rules, valueOfTerms τ 0 terms e = 0) ∧
        ∀ w ∈ T.wholes, ∃ n : ℤ, w.2.1 ≤ n ∧ n ≤ w.2.2 ∧
          valueOfTerms τ 0 w.1 e = n).elim 0 (· l)

/-! **Meeting requirements.** A set of _requirements_ says that some terms have the value $0$, and that the values of others over the rationals (`integerView`) lie in intervals. There are three sets: a common, a strict and a loose one. An array $x$ _meets_ a set at place $i$ if $(j, l) \mapsto x(l)$ solves it and the common one at this place (`SolvesAt`). -/
def MeetsRequirements (σ : Arrays Scalar) (T : KL.Chart) (R : KL.Ruled)
    (i : ℕ) (x : List ℕ → Scalar) : Prop :=
  let Hold (R : KL.Ruled) (τ : Arrays Scalar) (e : KL.Var → ℕ) :=
    (∀ terms ∈ R.plain, valueOfTerms τ 0 terms e = 0) ∧
    ∀ I ∈ R.exact,
      let x : ℚ := valueOfTerms (integerView τ 2⁻¹) 0 I.terms e
      I.lo ≤ x ∧ (x < I.hi ∨ I.shut ∧ x = I.hi)
  SolvesAt σ T.T T.inner T.ps i (x ·.tail) fun τ e =>
    Hold T.own τ e ∧ Hold R τ e

/-! **Solutions of equations and inequalities.** Here listed arrays are renumbered by their places in the list, and all others are $0$. For each $i$, an array $x$ is chosen (`chosen`) that meets the strict requirements at place $i$ (`MeetsRequirements`) or, if there is none, the loose ones. The entry at $(i, l)$ is $x(l)$. -/
def bestSolvedArray (σ : Arrays Scalar) (T : KL.Chart)
    (numbers : List ℕ) : List ℕ → Scalar :=
  let solution (R : KL.Ruled) (i : ℕ) :=
    chosen (MeetsRequirements (numbers[·]?.elim 0 σ) T R i)
  within (((T.ps.map (·.top + 1)).prod - 1) :: T.rows.map (·.top))
    fun l => ((solution T.more (l.headD 0)).or
      (solution T.loose (l.headD 0))).elim 0 (· l.tail)

end Statements
