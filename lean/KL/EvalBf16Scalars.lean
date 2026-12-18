-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16Scalars.lean: roundings and scalar functions of bf16. -/
import KL.EvalKit

namespace KL.Eval.Bf16

/-! **Roundings.** Let $x$ lie in a field with a linear order and a floor function, such as $\mathbb{Q}$ or $\mathbb{R}$, and let $b, e \in \mathbb{Z}$. Rounding $x$ to $b + 1$ significant bits and to a multiple of $2^{-e}$ gives $\operatorname{round}_{b, e}(0) = 0$, and otherwise
$$\operatorname{round}_{b, e}(x) = \lfloor x / \delta + 1/2 \rfloor\, \delta, \qquad \delta = 2^{\max(\lfloor \log_2 |x| \rfloor - b,\; -e)}.$$
For $x \in \mathbb{Q}$, let $\operatorname{bf}(x) = \operatorname{round}_{7, 133}(\max(-m, \min(x, m)))$, where $m = 255 \cdot 2^{120}$.
For $x \in \mathbb{R}$, let $\operatorname{r}_{16}(x) = \operatorname{round}_{15, 52}(x)$. -/
def roundTo {K : Type} [Field K] [LinearOrder K] [FloorRing K]
    (b e : ℤ) (x : K) : ℚ :=
  let δ : ℚ := 2 ^ max (Int.log 2 |x| - b) (-e)
  ⌊x / δ + 1 / 2⌋ * δ
def roundBf16 (x : ℚ) : ℚ :=
  roundTo 7 133 (max (-(255 * 2 ^ 120)) (min x (255 * 2 ^ 120)))
noncomputable def round16 (x : ℝ) : ℚ := roundTo 15 52 x

/-! **Rounding to integers.** For $x \in \mathbb{Q}$, let $\lfloor x \rceil$ be the nearest integer, with ties away from $0$. -/
def roundHalfAway (x : ℚ) : ℤ :=
  if 0 ≤ x then ⌊x + 1 / 2⌋ else -⌊-x + 1 / 2⌋

/-! **Square root of a ratio.** Let $\operatorname{sqrtratio}(n, s)$ be $\sqrt{n / s}$, rounded down to a multiple of $2^{-148}$ and then down to $14$ significant bits. It is $0$ if $s = 0$ or $n / s < 0$. -/
def sqrtRatio (n s : ℚ) : ℚ :=
  let root := ⌊2 ^ 296 * n / s⌋.toNat.sqrt
  let step := 2 ^ (root.size - 14)  -- size: the number of binary digits
  (root / step * step : ℕ) / 2 ^ 148

/-! **Powers of one half.** Informally, $D(x)$ approximates $2^{-x}$. For $x \ge 144$, let $D(x) = 0$. For $x < 144$, form a list of bits, indexed from $0$. It starts with $1$ and the $8$ binary digits of $\lfloor 256 x \rfloor \bmod 256$, lowest first, and goes on with $10$ _majorities_. Each is the value of at least two of three listed earlier bits, where the index $-1 - i$ stands for the negation of bit $i$. Then $D(x)$ is the inner product of the list with the listed factors, divided by $2^{12 + \lfloor x \rfloor}$. -/
def exp2Neg (x : ℚ) : ℚ :=
  let majorities : List (List ℤ) :=
    [[0, 7, 8], [5, 6, 9], [0, 5, 8], [0, 6, 8], [0, 6, 7],
     [0, -6, -8], [0, 4, 8], [0, 3, 8], [0, 4, 7], [0, 11, 13]]
  let factors : List ℤ :=
    [4099, -8, -15, -25, -45, -109, -189, -405, -848, -164, -9, -39,
     -81, -39, -17, -23, -14, -15, -24]
  let bit (bits : List ℤ) (i : ℤ) : ℤ :=
    if 0 ≤ i then bits.getD i.toNat 0 else 1 - bits.getD (-1 - i).toNat 0
  let bits := majorities.foldl
    (fun bits three => bits ++ [(three.map (bit bits)).sum / 2])
    (1 :: (List.range 8).map fun i => ⌊256 * x⌋ / 2 ^ i % 2)
  if x < 144 then (factors.zipWith (· * ·) bits).sum / 2 ^ (12 + ⌊x⌋)
  else 0

/-! **Powers of one half at midpoints.** Informally, $\tilde D(y)$ approximates $2^{-(y + 1/2) / 256}$. Write the integer $y$ as $256 a + i$ with $0 \le i < 256$. If $a < 168$, let
$$\tilde D(y) = 2^{-12 - a} \big\lfloor 2^{12 - (i + 1/2) / 256} + 1/2 \big\rfloor,$$
and otherwise let $\tilde D(y) = 0$. -/
noncomputable def exp2NegBin (y : ℤ) : ℚ :=
  let a := y / 256
  let i : ℝ := (y % 256 : ℤ)
  if a < 168 then
    2 ^ (-12 - a) * ⌊(2 : ℝ) ^ (12 - (i + 1 / 2) / 256) + 1 / 2⌋
  else 0

/-! **Rounded sigmoid.** Let $\operatorname{sigmoid}(x) = \operatorname{round}_{7, 133}\big(1 / (1 + e^{-\operatorname{bf}(x)})\big)$ (`Bf16.roundTo`). -/
noncomputable def sigmoid (x : ℚ) : ℚ :=
  roundTo 7 133 (Real.sigmoid (roundBf16 x))

/-! **Bins and midpoints.** Let $\operatorname{mid}_\delta(x) = (\lfloor x / \delta \rfloor + 1/2)\, \delta$.
For $u > 0$, let $\operatorname{binwidth}_u(x)$ be the least $\delta \in \{u, 16 u, 16^2 u, \dots\}$ with $-2^{12} \le x / \delta < 2^{12}$. -/
def midpoint (δ x : ℚ) : ℚ := (⌊x / δ⌋ + 1 / 2) * δ
def binWidth (u x : ℚ) : ℚ :=
  let n := ⌊x / u⌋
  u * 16 ^ (((max n (-1 - n)).toNat.size - 9) / 4)

/-! **Sigmoid factor of the sigmoid linear unit.** Informally, $\operatorname{slope}(k)$ approximates $1 / (1 + e^{-k/256})$ in absolute error, for $k \le 4096$ other than $-1$ and $0$. An entry $(a, n, m, r, s, h)$ of the second table gives $m$ intervals of length $64 n$, one for each $q = 0, n, \dots, (m - 1) n$. The interval starts at $k_0 = 64 (a + q) - 1$ if $a < 0$, and at $k_0 = 64 (a + q) + 1$ otherwise. On it,
$$\operatorname{slope}(k) = \big(r + ((k - k_0) \bmod 512)\big)\, \frac{s f_q}{2^{h + 6}},$$
where the first table lists the pairs $(q, f_q)$. Outside all intervals, $\operatorname{slope}(k) = 0$. -/
def siluSlope (k : ℤ) : ℚ :=
  let factors : List (ℕ × ℕ) :=
    [(0, 64), (1, 82), (2, 105), (3, 134), (4, 172), (6, 284),
     (8, 468), (10, 768), (12, 1264), (14, 2080), (16, 3456),
     (20, 9344), (24, 25600), (28, 69632)]
  let entries : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    [(-396, 4, 8, 149, 115, 157), (-364, 4, 8, 148, 84, 145),
     (-332, 4, 8, 149, 122, 134), (-300, 4, 8, 151, 88, 122),
     (-268, 4, 8, 151, 64, 110), (-236, 4, 8, 149, 94, 99),
     (-204, 4, 8, 150, 68, 87), (-172, 4, 8, 150, 99, 76),
     (-140, 2, 9, 198, 116, 65), (-122, 2, 9, 197, 82, 58),
     (-104, 2, 9, 198, 115, 52), (-86, 2, 9, 197, 81, 45),
     (-68, 2, 9, 197, 114, 39), (-50, 2, 9, 198, 80, 32),
     (-32, 1, 5, 227, 99, 26), (-27, 1, 5, 228, 86, 24),
     (-22, 1, 5, 227, 75, 22), (-17, 1, 4, 232, 126, 21),
     (-13, 1, 1, 237, 82, 19), (-12, 1, 1, 240, 103, 19),
     (-11, 1, 1, 245, 64, 18), (-10, 1, 1, 250, 79, 18),
     (-9, 1, 1, 256, 97, 18), (-8, 1, 1, 266, 117, 18),
     (-7, 1, 1, 276, 70, 17), (-6, 1, 1, 290, 82, 17),
     (-5, 1, 1, 310, 94, 17), (-4, 1, 1, 332, 106, 17),
     (-3, 1, 1, 362, 116, 17), (-2, 2, 1, 384, 64, 16),
     (0, 2, 1, 513, 64, 16), (2, 2, 1, 739, 111, 17),
     (4, 2, 1, 1081, 89, 17), (6, 2, 1, 1654, 65, 17),
     (8, 4, 1, 3183, 73, 18), (12, 8, 1, 12741, 79, 20),
     (20, 16, 1, 165582, 101, 24), (36, 16, 1, 261881, 64, 24),
     (52, 8, 1, 261888, 64, 24), (60, 4, 1, 262016, 64, 24)]
  let intervals := entries.flatMap fun (a, n, m, r, s, h) =>
    (factors.filter fun (q, _) => q % n = 0 ∧ q < n * m).map fun (q, f) =>
      (64 * a + (if a < 0 then -1 else 1) + 64 * (q : ℤ), 64 * n,
        r, s * f, h + 6)
  match intervals.find? fun (k₀, length, _) => k₀ ≤ k ∧ k < k₀ + length with
  | none => 0
  | some (k₀, _, r, factor, shift) =>
    (r + (k - k₀) % 512 : ℤ) * factor / 2 ^ shift

/-! **Sigmoid linear unit.** Informally, $\operatorname{silu}(x)$ approximates $x / (1 + e^{-x})$ for $x < 2^{132}$. Let $k = \lfloor 256 x \rfloor$. Then $\operatorname{silu}(x)$ is given, with `Bf16.midpoint` and `Bf16.siluSlope`, by the first case that applies:
- if $-2^{-136} \le x < 2^{-136}$, it is $(\lfloor 2^{144} x \rfloor + \mathbf{1}_{x < 0}) / 2^{145}$;
- if $k = -1$ or $k = 0$, it is $\operatorname{mid}_\delta(x) / 2$ with $\delta = \operatorname{binwidth}_{2^{-144}}(x)$;
- if $k \le 4096$, it is $\operatorname{mid}_\delta(x)\, \operatorname{slope}(k)$, with $\delta = 2^{-16}$ for $-129 \le k \le 128$ and $\delta = 2^{-8}$ for other $k$;
- if $y = x - 2^{-8}$ is less than $2^{132}$, it is $\operatorname{mid}_\delta(y)$ with $\delta = \operatorname{binwidth}_{2^{-4}}(y)$;
- otherwise it is $2^{132}$. -/
def silu (x : ℚ) : ℚ :=
  let k := ⌊256 * x⌋
  if -1 ≤ 2 ^ 136 * x ∧ 2 ^ 136 * x < 1 then
    (⌊2 ^ 144 * x⌋ + if x < 0 then 1 else 0) / 2 ^ 145
  else if k = -1 ∨ k = 0 then midpoint (binWidth (1 / 2 ^ 144) x) x / 2
  else if k ≤ 4096 then
    midpoint (if -129 ≤ k ∧ k ≤ 128 then 1 / 2 ^ 16 else 1 / 2 ^ 8) x *
      siluSlope k
  else
    let y := x - 1 / 256
    if y < 2 ^ 132 then midpoint (binWidth (1 / 16) y) y else 2 ^ 132

end KL.Eval.Bf16
