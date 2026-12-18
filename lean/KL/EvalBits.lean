-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBits.lean: bytes, bit curves, step bits and rotation tables of the integer schemes. -/
import KL.EvalIntFast
import KL.Ints

namespace KL.Eval
open Finset

/-! **The first maximum.** The _first maximum_ of $f(0), \dots, f(n)$ is the least index $i \le n$ with $f(i) = \max_{j \le n} f(j)$. -/
def firstMaximum (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let best := firstMaximum f n
    if f best < f (n + 1) then n + 1 else best

/-! **Bytes of integers.** Take a byte code (`Ints.Code`) with $b$ pairs, where pair $j$ has a constant $a_j$ and factors $a_{j0}, a_{j1}, \dots$. The _bytes_ of integers $n_0, \dots, n_{d-1}$ form the vector of length $b d$ whose entry $j d + c$, for $c < d$, is the constant plus a sum over bits (`onBits`):
$$a_j + \sum_i a_{ji} \cdot (\text{bit } i \text{ of } n_c).$$ -/
def bytesOf (code : Ints.Code) (d : ℕ) (n : ℕ → ℤ) : Vec ℤ :=
  vec (code.length * d) fun k =>
    let (constant, factors) := code.getD (k / d) default
    constant + onBits factors (n (k % d))

/-! **Values of bit curves.** Take a bit curve with $k$ low bits, offset $o$ and gates $G_i$ (`Ints.Curve`). The value of a form (`Ints.Form`) is its constant plus the sum of its factors times the values of its planes. At $x \in \mathbb{Z}$, with $y = x + o$, the planes have these values:

- low $i$ is bit $i$ of $y$ (`bitOf`);
- above is $1$ if $y \ge 2^k$, below is $1$ if $y < 0$, and each is $0$ otherwise;
- gate $i$ is half the value of $G_i$, rounded down, where gate $j$ counts as $0$ for $j \ge i$; a missing gate counts as $0$.

The _value_ of the curve at $x$ under an _output form_ is the value of that form. -/
def curveAt (C : Ints.Curve) (output : Ints.Form) (x : ℤ) : ℤ :=
  let y := x + C.offset
  let sum (gates : Array ℤ) (f : Ints.Form) : ℤ :=
    let (constant, terms) := f
    constant + (terms.map fun (plane, factor) => factor * match plane with
      | .low i => bitOf y i
      | .above => if 2 ^ C.low ≤ y then 1 else 0
      | .below => if y < 0 then 1 else 0
      | .gate i => gates.getD i 0).sum
  sum (C.gates.foldl (fun gates f => gates.push (sum gates f / 2)) #[]) output

/-! **Taking steps.** A list of pairs $(n, s)$ of natural numbers _takes steps_ off $z \in \mathbb{Z}$. Each pair in turn sets $m = \min(\lfloor z / 2^s \rfloor, 2^n - 1)$ and replaces $z$ by $z - 2^s m$. The result is the concatenated list of bits $0, \dots, n - 1$ of each $m$, and the _remainder_, the last value of $z$. -/
def takeSteps : List (ℕ × ℕ) → ℤ → List ℤ × ℤ
  | [], z => ([], z)
  | (n, s) :: steps, z =>
    let taken := min (z / 2 ^ s) (2 ^ n - 1)
    let (bits, left) := takeSteps steps (z - 2 ^ s * taken)
    ((List.range n).map (bitOf taken) ++ bits, left)

/-! **Step bits.** Let a list of pairs and $k \in \mathbb{N}$ be given. For $x \ge 0$, take steps off $x$ (`takeSteps`). The _step bits_ of $x$ are bits $0, \dots, k - 1$ of the remainder, then $0$, then the bits of the steps. For $x < 0$, they are $1 - b$ for the step bits $b$ of $-1 - x$. -/
def stepBits (steps : List (ℕ × ℕ)) (low : ℕ) (x : ℤ) : List ℤ :=
  let (bits, left) := takeSteps steps (if x < 0 then -1 - x else x)
  let planes := (List.range low).map (bitOf left) ++ 0 :: bits
  if x < 0 then planes.map (1 - ·) else planes

/-! **The activation function piecewise_bits.** Let a list of pairs and a matrix $C$ of coefficients with three rows be given. Let $b_0 = 1$, and let $b_1, b_2, \dots$ be the step bits of $x$ (`stepBits`) for this list and $k = 27$. With $F_j = \sum_i C_{ji}\, b_i$, the _activation function_ has at $x$ the value
$$F_0 F_1 + F_2.$$ -/
def piecewiseBits (steps : List (ℕ × ℕ)) (coefs : Mat ℤ) (x : ℤ) : ℤ :=
  let planes := (1 :: stepBits steps 27 x).toArray
  let form (f : ℕ) := dot planes.size (planes.getD · 0) (coefs f)
  form 0 * form 1 + form 2

/-! **Rounded complex products.** Pairs of integers are read as complex numbers. The _rounded product_ $\operatorname{round}_k(a b)$ rounds the real and the imaginary part of $a b$ (`round`). -/
def roundedProduct (k : ℕ) (a b : ℤ × ℤ) : ℤ × ℤ :=
  let (re, im) := a
  let (re', im') := b
  (round (re * re' - im * im') k, round (re * im' + im * re') k)

/-! **Rotation tables by recurrence.** Let the _rotation_ $z$ be a pair of integers and the _amplitude_ $a$ an integer. With rounded products (`roundedProduct`), let
$$B_{u+1} = \operatorname{round}_{46}(B_u z), \qquad A_0 = a, \qquad A_{s+1} = \operatorname{round}_{46}(A_s B_{32}),$$
where $B_0 = 2^{46}$ if $z \ne 0$ and $B_0 = 0$ otherwise. At position $32 s + u$ with $u < 32$, the _rotation table_ has the pair $(\cos, \sin) = \operatorname{round}_{77}(A_s B_u)$. -/
def angles (positions : ℕ) (z : ℤ × ℤ) (amplitude : ℤ) : Vec (ℤ × ℤ) :=
  let B := scan 33 (if z = 0 then 0 else (2 ^ 46, 0)) fun _ b =>
    roundedProduct 46 b z
  let A := scan (positions / 32 + 1) (amplitude, 0) fun _ a =>
    roundedProduct 46 a (B 32)
  vec positions fun t => roundedProduct 77 (A (t / 32)) (B (t % 32))

/-! **Written matrices.** An $n \times m$ matrix is written as the list of its $n$ written rows (`array`). -/
def array₂ (n m : ℕ) (v : Mat ℤ) : Dsl.Value :=
  .list ((List.range n).map fun i => array m (v i))

/-! **Written arrays of three axes.** An $n \times m \times k$ array is written as the list of its $n$ written matrices. -/
def array₃ (n m k : ℕ) (v : Cube ℤ) : Dsl.Value :=
  .list ((List.range n).map fun i => array₂ m k (v i))

end KL.Eval
