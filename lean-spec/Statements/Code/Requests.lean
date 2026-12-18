-- Copyright 2026 Anthropic PBC. Cf. vLLM and Triton (Copyright contributors to the vLLM project; Copyright 2018-2020 Philippe Tillet; Copyright 2020-2022 OpenAI; Apache-2.0, MIT) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Requests
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Noise numbers.** Let $k$ be a key. The _noise number_ of a position $t$ and a token $u$ is a number below $2^{32}$. Let $N$ be the number (`number`) of the BLAKE2b digest (`KL.Eval.blake2b`) of the string of

- $k \bmod 2^{256}$ in 32 bytes,
- $t \bmod 2^{32}$ in 4 bytes,
- $\lfloor u / 16 \rfloor \bmod 2^{32}$ in 4 bytes, and
- the byte 64,

each with its lowest byte first. The noise number is the digit of $N$ in base $2^{32}$ at the power $u \bmod 16$. -/
def noiseNumber (key position token : ℕ) : ℕ :=
  number (KL.Eval.blake2b (littleEndian 32 key ++ littleEndian 4 position ++
      littleEndian 4 (token / 16) ++ [64]))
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

/-! **Integer logarithm.** Let $k, y \in \mathbb{N}$, and let $n$ be one less than the number of binary digits of $y$. The _integer logarithm_ $\lambda_k(y)$, informally $2^{48} \ln(2^k / y)$, is
$$\lambda_k(y) = \left\lfloor \frac{195103586505167 \cdot \big(2^{48} k - (2^{48} n + \beta_{48}(2^{63 - n} y, 0))\big)}{2^{48}} \right\rfloor.$$
In all of this, a negative difference is replaced by 0. -/
def logarithmBelow (k y : ℕ) : ℕ :=
  let n := y.size - 1
  195103586505167 *
      (k * 2 ^ 48 - (n * 2 ^ 48 + logarithmBits 48 (y * 2 ^ (63 - n)) 0))
    / 2 ^ 48

/-! **Integer Gumbel function.** Let $n \in \mathbb{N}$, and let $q = \max\big(\operatorname{rd}(\operatorname{rd}(n) (2^{24} - 1)),\, 2^{24} - 1\big)$. The _integer Gumbel function_, informally $2^{48} \big(5 \ln 2 - \ln(-\ln(1 - n / 2^{31}))\big)$, is
$$\gamma(n) = \begin{cases} \lambda_{60}(q) & \text{if } q < 2^{39}, \\ \lambda_{53}\big(\lambda_{55}(2^{55} - q)\big) & \text{otherwise,} \end{cases}$$
with $2^{55} - q$ replaced by 0 if it is negative. -/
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

/-! **Noise.** The _noise_ at a position $t$ and a token $u$, under a seed $\kappa$ and a temperature $\tau$, is $\lfloor m \tau / 256 \rfloor$. Here $m$ is the noise of the noise number of $t$ and $u$ under the key $\kappa$. Informally, it is Gumbel noise at temperature $\tau / 256$, in units of $2^{-10}$. -/
def noiseAt (seed temperature position token : ℕ) : ℕ :=
  noiseOfNumber (noiseNumber seed position token) * temperature / 256

/-! **Logits.** _Logits_ $\lambda$ give an integer for each list of tokens and each next token. -/
abbrev Logits : Type := List Token → Token → ℤ

/-! **First maximum.** The _first maximum_ of a function below $n$ is the least number below $n$ at which it is largest there, or $0$ if $n = 0$. -/
def firstMaximum (n : ℕ) (value : ℕ → ℤ) : ℕ :=
  ((List.range n).argmax value).getD 0  -- the first, among ties

/-! **Largest value.** The _largest value_ of a function below $n$ is its value at its first maximum (`firstMaximum`). -/
def largestOf (n : ℕ) (value : ℕ → ℤ) : ℤ :=
  value (firstMaximum n value)

/-! **The drawn token.** Let the tokens be $0, \dots, n - 1$, and let $x$ be a prompt without its score (`request`), with $m$ tokens. After $x$, the logits $\lambda$ _draw_ the first maximum of the sum of the logits after these tokens and the noise at position $\max(m - 1, 0)$ (`noiseAt`). -/
def drawnToken (n : ℕ) (logits : Logits) (prompt : List Token) :
    Token :=
  let r := request (0 :: prompt) []
  firstMaximum n fun u => logits r.text u +
    noiseAt r.seed r.temperature (r.text.length - 1) u

/-! **Gaps.** Let $\lambda$ be logits (`Logits`) and $r$ a decoded request (`DecodedRequest`). The _gap_ at position $t$ measures how far the token $a$ at position $t + 1$ of the text of $r$ is from the token that $\lambda$ draws there. Let $\ell(u)$ be the sum of the logit of $u$ after the tokens at positions $0, \dots, t$ and the noise at $t$ and $u$ (`noiseAt`). The gap is the largest value (`largestOf`), over all tokens $u$, of
$$\ell(u) - \ell(a) + [u < a],$$
where $[u < a]$ is $1$ if $u < a$ and $0$ otherwise. A missing token counts as $0$. Informally, a gap of $1024$ is one nat. The notion of a gap is from DiFR (Karvonen et al., arXiv:2511.20621). -/
def gap (n : ℕ) (logits : Logits) (r : DecodedRequest) (t : ℕ) : ℤ :=
  let ℓ (u : ℕ) : ℤ := logits (r.text.take (t + 1)) u +
    noiseAt r.seed r.temperature t u
  let a := r.text.getD (t + 1) 0
  let lead (u : ℕ) : ℤ := ℓ u - ℓ a + if u < a then 1 else 0
  largestOf n lead

/-! **Score conditions on gaps.** Let $r$ be a decoded request (`DecodedRequest`), and let $G$, $K$ and $\beta$ be the numbers of its score for its output (`scoreNumbers`). Gaps (`gap`), one for each position, _meet the score_ if the following conditions hold. The first two concern the positions before each token of the output.

- The sum of $\min(\text{gap}, 2816)$ is at most $G$.
- At most $K$ gaps exceed $2816$.
- If $\beta = 1$, the gap before the last token is less than $512$. -/
def DecodedRequest.MeetsScore (r : DecodedRequest) (gap : ℕ → ℤ) : Prop :=
  let (G, K, β) :=
    scoreNumbers r.score (r.text.length - r.promptLength)
  let judged :=
    Finset.Ico (r.promptLength - 1) (r.text.length - 1)
  ∑ t ∈ judged, min (gap t) 2816 ≤ G ∧
    (judged.filter fun t => 2816 < gap t).card ≤ K ∧
    (β = 1 → gap (r.text.length - 2) < 512)

end Statements
