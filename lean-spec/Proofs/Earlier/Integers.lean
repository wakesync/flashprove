-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Integers
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Rounded quotients.** For $x \in \mathbb{Z}$ and a _shift_ $k \ge 1$, the _rounded quotient_ is $\operatorname{round}_k(x) = \lfloor x / 2^k + 1/2 \rfloor$. For $k = 0$ it is $x + 1$.

In all the language models, a quotient by $0$, the square root of a negative number and a missing entry of a list count as $0$. In the integer models, $\lfloor a / b \rfloor$ with $b < 0$ stands for $\lceil a / b \rceil$. -/
def rounded (x : ℤ) (k : ℕ) : ℤ := (x + 2 ^ (k - 1)) / 2 ^ k

/-! **Bits.** _Bit_ $i$ of $x \in \mathbb{Z}$ is $\lfloor x / 2^i \rfloor \bmod 2$. -/
def bitOf (x : ℤ) (i : ℕ) : ℤ := x / 2 ^ i % 2

/-! **Sums over bits.** The _sum over the bits_ of $x$ with factors $a_0, a_1, \dots$ is $\sum_i a_i \cdot (\text{bit } i \text{ of } x)$. -/
def onBits (factors : List ℤ) (x : ℤ) : ℤ :=
  (factors.mapIdx fun i a => a * bitOf x i).sum

/-! **Clamping the high bits.** Write $y = 2^k q + r$ with $0 \le r < 2^k$. _Clamping_ $y$ gives
$$\operatorname{clamp}_{k,n}(y) = 2^k \max(0, \min(q, 2^n - 1)) + r.$$ -/
def clamped (y : ℤ) (k n : ℕ) : ℤ :=
  y % 2 ^ k + 2 ^ k * max 0 (min (y / 2 ^ k) (2 ^ n - 1))

/-! **Values of curves.** The _value_ of a curve (`KL.Ints.Curve`) at $x$ is that of a given form, its _output_. The value of a form is its constant plus the sum of its planes times their factors. With $y = x + o$, the planes have these values:

- a bit is this bit of $y$ (`bitOf`);
- the marks above and below are the indicators of $y \ge 2^n$ and of $y < 0$;
- a gate is half the value of its form, rounded down, where all but earlier gates count as $0$. -/
def curveValue (C : KL.Ints.Curve) (output : KL.Ints.Form)
    (x : ℤ) : ℤ :=
  let y := x + C.offset
  let sum (gates : List ℤ) (f : KL.Ints.Form) : ℤ :=
    f.1 + (f.2.map fun (plane, factor) => factor * match plane with
      | .low i => bitOf y i
      | .above => if 2 ^ C.low ≤ y then 1 else 0
      | .below => if y < 0 then 1 else 0
      | .gate i => gates.getD i 0).sum
  sum (C.gates.foldl (fun gates f => gates ++ [sum gates f / 2]) []) output

/-! **Values of curves in cells.** Take a curve in cells (`KL.Ints.Cells`). Write $x - 1 = 2^c u + r$ with $0 \le r < 2^c$, and let there be $m$ units. If $\max(u, 0) < m$, let $\kappa$ and $a$ be the code and the offset of this unit, and let $p = r + 2^c a$. Otherwise let $\kappa = 0$ and $p = x - 1 - 2^c m$.

Let $z = \lfloor p / 2^{\max(c - 6, 0)} \rfloor$. Each gate adds its constant to its sum over the bits of $z$ (`onBits`) and halves the result, rounding down. Let $v$ list the lowest $b$ bits of $\kappa$, the indicator of $x = 0$, and these halves. The _value_ at $x$ is the product of two numbers:

- the sum over the bits of $\kappa$ with the coarse factors;
- the constant, plus the sum over the bits of $z$ with the low factors, plus the inner product of $v$ with the high factors. -/
def cellsValue (C : KL.Ints.Cells) (x : ℤ) : ℤ :=
  let unit := C.units[((x - 1) / 2 ^ C.cell).toNat]?
  let code : ℤ := unit.elim 0 (·.1)
  let place : ℤ := unit.elim (x - 1 - 2 ^ C.cell * C.units.length)
    fun u => (x - 1) % 2 ^ C.cell + 2 ^ C.cell * u.2
  let z := place / 2 ^ (C.cell - 6)
  let upper : List ℤ := (List.range C.lengths.length).map (bitOf code) ++
    (if x = 0 then 1 else 0) ::
      C.gates.map fun g => (g.1 + onBits g.2 z) / 2
  onBits C.coarse code * (C.one + onBits C.low z +
    (List.zipWith (· * ·) C.high upper).sum)

/-! **Decays.** A _decay_ is a curve with two outputs (`curveValue`), or a curve in cells (`KL.Ints.Cells`). Informally, it stands for $e^{-x}$ in the softmax of attention, up to units. -/
inductive Decay where
  | curve (curve : KL.Ints.Curve) (coarse fine : KL.Ints.Form)
  | cells (cells : KL.Ints.Cells)

/-! **Values of decays.** The _value_ of a decay at $x$ is the product of its two outputs at $x$, or the value of its curve in cells at $x$ (`cellsValue`). -/
def Decay.value : Decay → ℤ → ℤ
  | .curve C coarse fine, x =>
      curveValue C coarse x * curveValue C fine x
  | .cells C, x => cellsValue C x

/-! **Attention.** Let $f : \mathbb{Z} \to \mathbb{Z}$, and let each position $j \le t$ have a _score_ $s_j$ and a _value_ $v_j$. Let $p_j = f(\max_i s_i - s_j)$ and $P = \sum_j p_j$. The _attention_ at $t$ under $f$, with _scale_ $\sigma$, _offset_ $\varepsilon$ and shift $k$, is the rounded quotient (`rounded`)
$$\operatorname{round}_k\Big( \Big\lfloor \frac{2 \sigma + \varepsilon P}{2 P} \Big\rfloor \sum_{j \le t} p_j v_j \Big).$$ -/
def attend (weight : ℤ → ℤ) (scale ε : ℤ) (k : ℕ)
    (score value : ℕ → ℤ) (t : ℕ) : ℤ :=
  let p (j : ℕ) : ℤ := weight (largestOf (t + 1) score - score j)
  let P := ∑ j ∈ Finset.range (t + 1), p j
  rounded ((2 * scale + ε * P) / (2 * P) *
    ∑ j ∈ Finset.range (t + 1), p j * value j) k

/-! **Normalizations.** A _normalization_ consists, in this order, of a target $T$, an integer $\epsilon$, a least length $L_0$, a gain $g$, a width $n$, and numbers $b$, $s$, $h$, $d$ and $\ell$ of bits. -/
structure Norm where
  (target epsilon floor gain : ℤ)
  (width bits shift top dropped lower : ℕ)

/-! **Rows.** A _row_ consists of a _code_ and a _value_ for each _channel_ $c \in \mathbb{N}$, and one _carry_. All are integers. Informally, a row stands for the vector of its values times its carry. -/
structure Row where
  (code value : ℕ → ℤ)
  carry : ℤ

/-! **The length of a vector under a normalization.** With the numbers of a normalization (`Norm`), the _length_ of a vector $V$ of integers is
$$L = \max\Big( \Big\lfloor \sqrt{\epsilon + \textstyle\sum_{c < n} V_c^2} \Big\rfloor + 1,\; L_0 \Big).$$ -/
def Norm.length (N : Norm) (V : ℕ → ℤ) : ℤ :=
  max (Int.sqrt
    (∑ c ∈ Finset.range N.width, V c * V c + N.epsilon) + 1) N.floor

/-! **Scaled entries.** Its _scaled entries_ are $y_c = \big\lfloor \lfloor T / L \rfloor V_c / 2^s \big\rfloor + 2^{b - d - 1} + 2^{2 - d}$. -/
def Norm.scaled (N : Norm) (V : ℕ → ℤ) (c : ℕ) : ℤ :=
  N.target / N.length V * V c / 2 ^ N.shift +
    2 ^ (N.bits - N.dropped - 1) + 2 ^ (2 - N.dropped)

/-! **Normalizing a vector.** Informally, a normalization (`Norm`) scales a vector $V$ of integers to a fixed length. Let $L$ be the length of $V$ (`Norm.length`) and $y_c$ its scaled entries (`Norm.scaled`). _Normalizing_ $V$ gives the row (`Row`) with

- the codes $\kappa_c = 2^d \operatorname{clamp}_{b - d - h,\, h}(y_c)$ (`clamped`);
- the values $\lfloor (2 \kappa_c - 2^b - 8) / 2^d \rfloor + 1$;
- the carry $\min(\operatorname{round}_{32}(g L),\, 2^{24 - \ell} - 1)$ (`rounded`).

Here and in the scaled entries, a negative exponent or subscript counts as $0$. -/
def Norm.row (N : Norm) (V : ℕ → ℤ) : Row :=
  let code (c : ℕ) : ℤ := 2 ^ N.dropped *
    clamped (N.scaled V c) (N.bits - N.dropped - N.top) N.top
  { code
    value := fun c =>
      (2 * code c - 2 ^ N.bits - 8) / 2 ^ N.dropped + 1
    carry :=
      min (rounded (N.gain * N.length V) 32) (2 ^ (24 - N.lower) - 1) }

/-! **Stages and step bits.** A _stage_ is a pair $(n, s)$ of natural numbers. A list of stages _takes steps_ off $z \in \mathbb{Z}$ as follows. Each stage in turn sets $m = \min(\lfloor z / 2^s \rfloor, 2^n - 1)$ and replaces $z$ by $z - 2^s m$. The result consists of the _step bits_, which are bits $0, \dots, n - 1$ of each $m$, and what is left of $z$. -/
def takeSteps : (stages : List (ℕ × ℕ)) → ℤ → List ℤ × ℤ
  | [], z => ([], z)
  | (n, s) :: stages, z =>
    let taken := min (z / 2 ^ s) (2 ^ n - 1)
    let (bits, left) := takeSteps stages (z - 2 ^ s * taken)
    ((List.range n).map (bitOf taken) ++ bits, left)

/-! **Codings.** A _coding_ consists of a number of bits, a number $m$ of columns and a list of _features_. A feature is a list of _terms_, each with a constant and a list of factors. Informally, a coding replaces the entries of a vector by smaller numbers before a matrix is applied. -/
structure Coding where
  (bits columns : ℕ)
  features : List (List (ℤ × List ℤ))

/-! **Features of a vector.** Let $n$ be a vector of integers. In column $c$, term $i$ of a feature is its constant plus its sum over the bits of $n_{mi + c}$ (`onBits`). _Feature_ $j$ _of_ $n$ in column $c$ is the sum $F_{jc}$ of its terms. -/
def Coding.feature (K : Coding) (n : ℕ → ℤ) (j c : ℕ) : ℤ :=
  ((K.features.getD j []).mapIdx fun i f =>
    f.1 + onBits f.2 (n (K.columns * i + c))).sum

/-! **Coded products.** The _coded product_ of $n$ with weights $w$ is $\sum_j \sum_{c < m} F_{jc}\, w_{jc}$, where $j$ runs over the features. -/
def Coding.product (K : Coding) (n : ℕ → ℤ)
    (weights : (feature column : ℕ) → ℤ) : ℤ :=
  ∑ j ∈ Finset.range K.features.length,
    ∑ c ∈ Finset.range K.columns, K.feature n j c * weights j c

end Statements
