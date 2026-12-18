-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalInt.lean: conventions of the integer schemes: rounding shifts, bits, clamps and written arrays. -/
import KL.EvalCore

namespace KL.Eval
open Dsl (Value)

/-! **Conventions of the integer schemes.** - For integers $a$ and $b$, the quotient $\lfloor a / b \rfloor$ is read as $0$ if $b = 0$, and as $\lceil a / b \rceil$ if $b < 0$. Also $a \bmod 0 = a$.
- A difference of natural numbers stops at $0$. The root $\lfloor \sqrt{a} \rfloor$ of a negative number is $0$.
- Indices start at $0$. An entry past the end of a list is $0$, and a formula for the entries of a vector also holds past its length.
- Row $i$ of a matrix $W$ is $W_i$. With the inner product $\langle \cdot, \cdot \rangle$, let $(W x)_i = \langle W_i, x \rangle$ and $\|x\|^2 = \langle x, x \rangle$.
- A function of an integer acts on each entry of a vector. -/

/-! **Rounding shifts.** For $x \in \mathbb{Z}$ and $k \in \mathbb{N}$, the _rounding shift_ is
$$\operatorname{round}_k(x) = \lfloor (x + \lfloor 2^k / 2 \rfloor) / 2^k \rfloor.$$ -/
def round (x : ℤ) (k : ℕ) : ℤ := (x + 2 ^ k / 2) / 2 ^ k

/-! **Bits.** _Bit_ $i$ of $x \in \mathbb{Z}$ is $\lfloor x / 2^i \rfloor \bmod 2$. -/
def bitOf (x : ℤ) (i : ℕ) : ℤ := x / 2 ^ i % 2

/-! **Sums over bits.** The _sum over the bits_ of $x \in \mathbb{Z}$ with a list of factors $a_0, a_1, \dots$ is $\sum_i a_i \cdot (\text{bit } i \text{ of } x)$ (`bitOf`). -/
def onBits (factors : List ℤ) (x : ℤ) : ℤ :=
  (factors.mapIdx fun i a => a * bitOf x i).sum

/-! **Clamped high bits.** Let $k, n \in \mathbb{N}$, and write $y \in \mathbb{Z}$ as $2^k q + r$ with $0 \le r < 2^k$. Then
$$\operatorname{clamp}_{k, n}(y) = 2^k \max(0, \min(q, 2^n - 1)) + r.$$ -/
def clampHigh (y : ℤ) (k n : ℕ) : ℤ :=
  2 ^ k * max 0 (min (y / 2 ^ k) (2 ^ n - 1)) + y % 2 ^ k

/-! **Maxima.** For $f : \mathbb{N} \to \mathbb{Z}$ and $n \in \mathbb{N}$, this is $\max(f(0), \dots, f(n))$. -/
def largest (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | n + 1 => max (largest f n) (f (n + 1))

/-! **Written arrays.** An array of $n$ integers is written as the list $[v_0, \dots, v_{n - 1}]$. -/
def array (n : ℕ) (v : ℕ → ℤ) : Value :=
  .list ((List.range n).map (.int <| v ·))

/-! **Written number formats.** A number format such as `int(12)` is written as its name with the one field `width`. -/
def format (name : String) (width : ℕ) : Value :=
  .node name [("width", .int width)]

/-! **Written used tokens.** Let $n$ tokens of the vocabulary be used. The field `used_tokens` is written as `all` if these are all tokens, else as $n$ if they are the first $n$, and else as `private`. -/
def usedTokens (vocab : ℕ) (unused : ℕ → Bool) : Value :=
  let n := (List.range vocab).countP (!unused ·)
  if n = vocab then .word "all"
  else if ∀ v < n, ¬unused v then .int n else .secret

end KL.Eval
