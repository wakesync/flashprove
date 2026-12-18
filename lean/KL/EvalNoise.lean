-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalNoise.lean: the Gumbel noise of a seed, in integers. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part. -/
import Mathlib
import ThirdParty.BLAKE2.Eval

namespace KL.Eval

/-! **Noise numbers.** Let $k$ be a key. The _noise number_ of a position $t$ and a token $u$ is a number below $2^{32}$. Let $N$ be the number whose digits in base $256$, the lowest first, are the bytes of the BLAKE2b digest (`blake2b`) of the string of

- $k \bmod 2^{256}$ in 32 bytes,
- $t \bmod 2^{32}$ in 4 bytes,
- $\lfloor u / 16 \rfloor \bmod 2^{32}$ in 4 bytes, and
- the byte 64,

each with its lowest byte first. The noise number is the digit of $N$ in base $2^{32}$ at the power $u \bmod 16$. -/
def noiseNumber (key position token : ℕ) : ℕ :=
  let bytes (length n : ℕ) : List UInt8 :=
    (List.range length).map fun i => (n >>> (8 * i)).toUInt8
  let digest := blake2b (bytes 32 key ++ bytes 4 position ++
    bytes 4 (token / 16) ++ [64])
  Nat.ofDigits 256 (digest.map UInt8.toNat)
    / 2 ^ (32 * (token % 16)) % 2 ^ 32

/-! **Rounding to 24 binary digits.** Let $y \in \mathbb{N}$. Then $\operatorname{rd}(y)$ is $y$ rounded to 24 significant binary digits. If two values are equally near, the one whose 24th digit is 0 is taken. -/
def roundTo24Bits (y : ℕ) : ℕ :=
  let unit := 2 ^ (y.size - 24)
  if unit < 2 * (y % unit) ∨
      (unit = 2 * (y % unit) ∧ y / unit % 2 = 1)
    then (y / unit + 1) * unit
    else y / unit * unit

/-! **Digits of a binary logarithm.** Let $n, m, q \in \mathbb{N}$. The number $\beta_n(m, q)$ appends $n$ binary digits to $q$. It is defined by $\beta_0(m, q) = q$ and
$$\beta_{n+1}(m, q) = \beta_n\big(\lfloor m^2 / 2^{63 + \delta} \rfloor,\; 2q + \delta\big), \qquad \delta = \lfloor m^2 / 2^{127} \rfloor.$$ -/
def logarithmBits : ℕ → ℕ → ℕ → ℕ
  | 0, _, found => found
  | n + 1, mantissa, found =>
    let bit := mantissa ^ 2 / 2 ^ 127
    logarithmBits n (mantissa ^ 2 / 2 ^ (63 + bit)) (2 * found + bit)

/-! **Integer logarithm.** Let $k, y \in \mathbb{N}$, and let $n$ be one less than the number of binary digits of $y$. The _integer logarithm_ $\lambda_k(y)$, informally $2^{48} \ln(2^k / y)$, is (`logarithmBits`)
$$\lambda_k(y) = \left\lfloor \frac{195103586505167 \cdot \big(2^{48} k - (2^{48} n + \beta_{48}(2^{63 - n} y, 0))\big)}{2^{48}} \right\rfloor.$$
In all of this, a negative difference is replaced by 0. -/
def logarithmBelow (k y : ℕ) : ℕ :=
  let n := y.size - 1
  195103586505167 *
      (k * 2 ^ 48 - (n * 2 ^ 48 + logarithmBits 48 (y * 2 ^ (63 - n)) 0))
    / 2 ^ 48

/-! **Integer Gumbel function.** Let $n \in \mathbb{N}$, and let $q = \max\big(\operatorname{rd}(\operatorname{rd}(n) (2^{24} - 1)),\, 2^{24} - 1\big)$ (`roundTo24Bits`). The _integer Gumbel function_, informally $2^{48} \big(5 \ln 2 - \ln(-\ln(1 - n / 2^{31}))\big)$, is
$$\gamma(n) = \begin{cases} \lambda_{60}(q) & \text{if } q < 2^{39}, \\ \lambda_{53}\big(\lambda_{55}(2^{55} - q)\big) & \text{otherwise,} \end{cases}$$
with integer logarithms (`logarithmBelow`), and with $2^{55} - q$ replaced by 0 if it is negative. -/
def gumbel (x : ℕ) : ℕ :=
  let q := max (roundTo24Bits (roundTo24Bits x * (2 ^ 24 - 1)))
    (2 ^ 24 - 1)
  if q < 2 ^ 39 then logarithmBelow 60 q
  else logarithmBelow 53 (logarithmBelow 55 (2 ^ 55 - q))

/-! **The noise of a number.** The _noise of a number_ $N$ is computed as follows.

1. Let $n = N$ if $N < 2^{31}$, and $n = 2^{32} - 1 - N$ otherwise.
2. Let $\sigma(k) = k$ if $n < 2^{30}$, and $\sigma(k) = 2^{31} - 1 - k$ otherwise.
3. The numbers that agree with $\sigma(n)$ in its first 11 binary digits, and have as many digits, form an interval $[a_0, a_1]$. If $\sigma(n)$ has at most 11 digits, $a_0 = a_1 = \sigma(n)$.
4. The result is $\big\lfloor \big(\gamma(\sigma(a_0)) + \gamma(\sigma(a_1))\big) / 2^{39} \big\rfloor$ (`gumbel`). -/
def noiseOfNumber (number : ℕ) : ℕ :=
  let x := if number < 2 ^ 31 then number else 2 ^ 32 - 1 - number
  let fromEnd (k : ℕ) : ℕ := if x < 2 ^ 30 then k else 2 ^ 31 - 1 - k
  let unit := 2 ^ ((fromEnd x).size - 11)
  let least := fromEnd x / unit * unit
  (gumbel (fromEnd least) + gumbel (fromEnd (least + unit - 1))) / 2 ^ 39

/-! **Noise.** The _noise_ at a position $t$ and a token $u$, under a seed $\kappa$ and a temperature $\tau$, is $\lfloor m \tau / 256 \rfloor$. Here $m$ is the noise (`noiseOfNumber`) of the noise number of $t$ and $u$ under the key $\kappa$ (`noiseNumber`). Informally, it is Gumbel noise plus $5 \ln 2$, at temperature $\tau / 256$, in units of $2^{-10}$. -/
def noiseAt (seed temperature position token : ℕ) : ℕ :=
  noiseOfNumber (noiseNumber seed position token) * temperature / 256

end KL.Eval
