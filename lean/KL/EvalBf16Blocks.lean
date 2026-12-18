-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16Blocks.lean: normalization, positions, attention, perceptrons and mixtures in bf16, with their written forms. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. Hugging Face transformers (Copyright 2025 The LLAMA4 and HuggingFace Inc. team; Apache-2.0) for a part. Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Team; Apache-2.0) for a part. -/
import KL.EvalCore
import KL.EvalBf16Stored

namespace KL.Eval.Bf16
open Finset
open Dsl (Value Decimal)

/-! **Linear maps.** For a matrix $W$ with $m$ rows and $n$ columns, $W x$ has the entries $\sum_{c < n} x_c W_{rc}$ for $r < m$. -/
def linear (m n : ℕ) (W : Mat ℚ) (x : Vec ℚ) : Vec ℚ :=
  vec m fun r => dotQ n x (W r)

/-! **Root-mean-square normalization.** An `RMSNorm` has a natural number $\text{eps}$, possibly a natural number $\text{dim}$, and a vector $\lambda$ of gains.
An _input_ consists of a vector $x$, a number $\rho$ (`invRms`) and a _normalized vector_ $y$ (`normed`).
Let $x$ have $d$ entries, and let $n = \text{dim} / 2^{64}$, or $n = d$ without $\text{dim}$. _Normalizing_ $x$ gives the input $(x, \rho, y)$ with $y_c = x_c\, \rho\, \lambda_c$ and (`Bf16.sqrtRatio`)
$$\rho = \operatorname{sqrtratio}\Big(n,\; \sum_{c < d} x_c^2 + \text{eps} / 2^{64}\Big).$$ -/
structure RMSNorm where
  eps : ℕ
  dim : Option ℕ
  gain : Vec ℚ
structure Input where
  x : Vec ℚ
  invRms : ℚ
  normed : Vec ℚ
def RMSNorm.apply (N : RMSNorm) (d : ℕ) (x : Vec ℚ) : Input :=
  let n : ℚ := match N.dim with | none => d | some dim => dim / 2 ^ 64
  let ρ := sqrtRatio n (dotQ d x x + N.eps / 2 ^ 64)
  ⟨x, ρ, vec d fun c => x c * ρ * N.gain c⟩

/-! **Rotary tables.** A _rotary table_ is a matrix (`Vec`) of pairs of rational numbers, indexed by a position $t$ and an index $i$.
The table of a function $f$ has the context as its length. It has the pair $f(t, i)$ for $t$ less than the context and $i < 64$, and $(0, 0)$ elsewhere. -/
abbrev RotaryTable : Type := Mat (ℚ × ℚ)
def table (context : ℕ) (f : ℕ → ℕ → ℚ × ℚ) : RotaryTable :=
  mat context 64 fun t i => if t < context ∧ i < 64 then f t i else 0

/-! **Rounded rotation and scaling.** Let $y$ have $128$ entries. _Rotating_ $y$ by pairs $(a_i, b_i)$ replaces $(y_{2i}, y_{2i+1})$ by (`Bf16.roundTo`)
$$\big(\operatorname{bf}(a_i y_{2i} - b_i y_{2i+1}),\; \operatorname{bf}(b_i y_{2i} + a_i y_{2i+1})\big).$$ -/
def rotate (pairs : Vec (ℚ × ℚ)) (y : Vec ℚ) : Vec ℚ :=
  vec 128 fun c =>
    let (a, b) := pairs (c / 2)
    roundBf16 (if c % 2 = 0 then y c * a - y (c + 1) * b
      else y (c - 1) * b + y c * a)

/-! **Position encodings.** A rotary position embedding (`RoPE`) has a decimal base `theta` (`Dsl.Decimal`), possibly a period, and possibly the scaling `llama3`. The latter has a factor, a low and a high frequency factor, all decimals, and an original context.
A _temperature_ (`log_position`) has a decimal $\text{scale}$, natural numbers $\text{floor}$ and $\text{offset}$, and a _rounding_, which is `joint` or `apart`.
A _position encoding_ is one of the following: no rotation, possibly with a temperature; a `RoPE`; or two explicit rotary tables (`Bf16.RotaryTable`), for queries and for keys, which a spec leaves private. -/
structure Llama3 where
  (factor low_freq_factor high_freq_factor : Decimal)
  original_context : ℕ
structure RoPE where
  theta : Decimal
  scaling : Option Llama3
  period : Option ℕ
inductive Rounding | joint | apart deriving DecidableEq
structure LogPosition where
  scale : Decimal
  (floor offset : ℕ)
  rounding : Rounding
inductive Position
  | none (temperature : Option LogPosition)
  | rope (rope : RoPE)
  | secret (q k : RotaryTable)

/-! **Values of decimals.** The value of a decimal (`Dsl.Decimal`) is the product of its sign, its mantissa and its power of ten. -/
noncomputable def decimalValue (x : Decimal) : ℝ :=
  ((if x.negative then -1 else 1) * x.mantissa * 10 ^ x.exponent : ℚ)

/-! **Frequencies of RoPE.** Let $\theta$ be the base of a `RoPE` (`Bf16.Position`, `Bf16.decimalValue`), and let $f = \theta^{-2 i / 128}$. (For $\theta \le 0$ the power is the real part of the principal value, and $0^0 = 1$, $0^x = 0$ for $x \ne 0$.) Without a scaling, the _frequency_ of index $i$ is $f$.
Under `llama3` with factor $k$, low and high frequency factors $\ell$ and $h$, and original context $n$, let $a = (h - f n / (2 \pi)) / \max(h - \ell, 10^{-9})$. The frequency is
$$f \big(1 + \min(\max(a, 0), 1)\, (1 / k - 1)\big).$$ -/
noncomputable def RoPE.frequency (R : RoPE) (i : ℕ) : ℝ :=
  let f := decimalValue R.theta ^ (-(2 * i : ℕ) / (128 : ℕ) : ℝ)
  match R.scaling with
  | none => f
  | some s =>
    let k := decimalValue s.factor
    let ℓ := decimalValue s.low_freq_factor
    let h := decimalValue s.high_freq_factor
    let a := (h - f * s.original_context / (2 * Real.pi)) /
      max (h - ℓ) (1 / 10 ^ 9)
    f * (1 + min (max a 0) 1 * (1 / k - 1))

/-! **Rotary tables of a position encoding.** For a context, a position encoding (`Bf16.Position`) gives a rotary table for queries and one for keys (`Bf16.RotaryTable`). Let $\gamma = 8 / (\ln 2 \cdot \sqrt{128})$, and let $\operatorname{r}_{16}$ round to sixteen bits (`Bf16.roundTo`).
Explicit tables give themselves.
For a `RoPE`, let $\varphi = \bar t f_i$, where $f_i$ is the frequency (`Bf16.RoPE.frequency`) and $\bar t$ is $t$ modulo the period, or $t$ without one. The pair at $(t, i)$ is $(\operatorname{r}_{16}(\gamma \cos \varphi), \operatorname{r}_{16}(\gamma \sin \varphi))$ for queries and $(\operatorname{r}_{16}(\cos \varphi), \operatorname{r}_{16}(\sin \varphi))$ for keys.
Without rotation, the pair is $(s_t, 0)$ for queries and $(1, 0)$ for keys. Without a temperature, $s_t = \operatorname{r}_{16}(\gamma)$. With one, let
$$\tau = 1 + \text{scale} \cdot \ln\big(1 + \lfloor (t + \text{offset}) / \text{floor} \rfloor\big).$$
Then $s_t$ is $\operatorname{r}_{16}(\gamma) \operatorname{r}_{16}(\tau)$ if the rounding is `apart`, and $\operatorname{r}_{16}(\gamma \tau)$ if it is `joint`. -/
open Real in
noncomputable def Position.rotaryTables (context : ℕ) :
    Position → RotaryTable × RotaryTable
  | .secret q k => (q, k)
  | .rope R =>
    let times (a : ℝ) := table context fun t i =>
      let φ := (R.period.elim t (t % ·) : ℕ) * R.frequency i
      (round16 (a * cos φ), round16 (a * sin φ))
    (times (8 / log 2 / √128), times 1)
  | .none temperature =>
    let γ := 8 / log 2 / √128
    let s (t : ℕ) : ℚ := match temperature with
      | Option.none => round16 γ
      | some T =>
        let τ := 1 + decimalValue T.scale *
          log (1 + ((t + T.offset) / T.floor : ℕ))
        if T.rounding = .apart then round16 γ * round16 τ
        else round16 (γ * τ)
    (table context fun t _ => (s t, 0), table context fun _ _ => (1, 0))

/-! **Rules for softmax.** There are two rules for softmax. Each maps a query $q$ and keys $k_0, \dots, k_n$ with $128$ entries to _attention weights_ $p_0, \dots, p_n$ and a _normalizer_ $\nu$.
Under `exact_scores`, let $s_j = \langle q, k_j \rangle / 8$ and $m = 8 \lceil \max_j s_j / 8 \rceil$. Then $p_j = D(m - s_j)$ (`Bf16.exp2Neg`) and $\nu = \lfloor 2^{38} / \sum_j p_j \rfloor / 2^{38}$.
Under `rounded_scores`, let $s_j = \sum_c \lfloor 2^{12} q_c k_{jc} \rceil$ (`Bf16.roundHalfAway`), and for an integer $m$ let (`Bf16.exp2NegBin`)
$$p_j(m) = \tilde D\big(\lfloor (2^{18} m - s_j) / 128 \rfloor\big).$$
With $m_0 = \lceil \max_j s_j / 2^{18} \rceil$, let $m$ be the least of $m_0, \dots, m_0 + 20$ with $\sum_j p_j(m) \le 1$, or $m_0 + 21$ if there is none. Then $p_j = p_j(m)$ and $\nu = \lfloor 2^{24} / \sum_j p_j \rfloor / 2^{24}$. -/
inductive Softmax | exact_scores | rounded_scores deriving DecidableEq
def softmaxExact (n : ℕ) (q : Vec ℚ) (k : ℕ → Vec ℚ) : Vec ℚ × ℚ :=
  let s := vec (n + 1) fun j => dotQ 128 q (k j) / 8
  let m : ℚ := 8 * ⌈(range (n + 1)).sup' nonempty_range_add_one s / 8⌉
  let p := vec (n + 1) fun j => exp2Neg (m - s j)
  (p, ⌊2 ^ 38 / total (n + 1) p⌋ / 2 ^ 38)
def softmaxRounded (n : ℕ) (q : Vec ℚ) (k : ℕ → Vec ℚ) : Vec ℚ × ℚ :=
  let s := vec (n + 1) fun j =>
    total 128 fun c => roundHalfAway (2 ^ 12 * (q c * k j c))
  let weight (m : ℤ) (j : ℕ) := exp2NegBin ((2 ^ 18 * m - s j) / 128)
  let m₀ := -(-(range (n + 1)).sup' nonempty_range_add_one s / 2 ^ 18)
  let m := m₀ + (List.range 21).findIdx fun i : ℕ =>
    total (n + 1) (weight (m₀ + i)) ≤ 1
  let p := vec (n + 1) (weight m)
  (p, ⌊2 ^ 24 / total (n + 1) p⌋ / 2 ^ 24)

/-! **Attention in bf16.** An `Attention` has $H$ query heads and $K$ key-value heads, a position encoding (`Bf16.Position`), possibly a length of _chunks_, and possibly an explicit map from query heads to key-value heads. Its weights are matrices $W^q_h$, $W^k_g$ and $W^v_g$ of size $128 \times d$ for $h < H$ and $g < K$, and a vector $W^o_{ch}$ with $128$ entries for each $c < d$ and $h < H$. -/
structure Attention where
  (heads kv_heads : ℕ)
  pos : Position
  mask : Option ℕ          -- causal, or chunked(n)
  kv_map : Option (Vec ℕ)  -- grouped, or explicit
  (q k v o : Cube ℚ)

/-! **The output of attention.** Take an `Attention` (`Bf16.Attention`), rotary tables for queries and keys (`Bf16.RotaryTable`), a rule for softmax, and inputs with normalized vectors $y_t$ (`Bf16.RMSNorm`). The key $k_{tg}$ is $W^k_g y_t$ (`Bf16.linear`), rotated by the keys' pairs at $t$ (`Bf16.rotate`). The value $v_{tg}$ is $\operatorname{bf}(W^v_g y_t)$, where $\operatorname{bf}$ (`Bf16.roundTo`) acts on each entry.
Position $t$ attends to the positions $t_0, \dots, t$, where $t_0 = t - (t \bmod \text{chunk})$ with chunks of length $\text{chunk}$, and $t_0 = 0$ without. Query head $h$ reads the key-value head $g$ that the map gives, or $g = \lfloor h / \lfloor H / K \rfloor \rfloor$ without a map. Its query is $W^q_h y_t$, rotated by the queries' pairs at $t$. Softmax (`Bf16.Softmax`) of the query and the keys $k_{t_0 + j,\, g}$ gives $p_j$ and $\nu$, and the head's output is
$$u_h = \operatorname{bf}\Big(\nu \sum_{j \le t - t_0} p_j\, v_{t_0 + j,\, g}\Big).$$
Entry $c < d$ of the output at $t$ is $\sum_{h < H} \langle u_h, W^o_{ch} \rangle$. -/
def Attention.apply (A : Attention) (tables : RotaryTable × RotaryTable)
    (softmax : Softmax) (d : ℕ) (X : Vec Input) : Mat ℚ :=
  let (queryTable, keyTable) := tables
  let project (W : Cube ℚ) (t h : ℕ) := linear 128 d (W h) (X t).normed
  let k := rows X.size fun t => vec A.kv_heads fun g =>
    rotate (keyTable t) (project A.k t g)
  let v := rows X.size fun t => vec A.kv_heads fun g =>
    let y := project A.v t g
    vec 128 fun c => roundBf16 (y c)
  rows X.size fun t =>
    let t₀ := A.mask.elim 0 fun chunk => t - t % chunk
    let u : Mat ℚ := vec A.heads fun h =>
      let g := A.kv_map.elim (h / (A.heads / A.kv_heads)) (· h)
      let (p, ν) :=
        (if softmax = .rounded_scores then softmaxRounded else softmaxExact)
          (t - t₀) (rotate (queryTable t) (project A.q t h))
          fun j => k (t₀ + j) g
      vec 128 fun c => roundBf16
        (ν * dotQ (t - t₀ + 1) p fun j => v (t₀ + j) g c)
    vec d fun c => total A.heads fun h => dotQ 128 (u h) (A.o c h)

/-! **Gated multilayer perceptrons.** An `MLP` has a hidden size $n$, matrices $W^{\text{gate}}$ and $W^{\text{up}}$ of size $n \times d$, and a matrix $W^{\text{down}}$ of size $d \times n$.
It maps a vector $y$ to $W^{\text{down}} a$ (`Bf16.linear`), where (`Bf16.roundTo`, `Bf16.silu`)
$$a_i = \operatorname{bf}\big(\operatorname{silu}((W^{\text{gate}} y)_i)\, (W^{\text{up}} y)_i\big).$$ -/
structure MLP where
  hidden : ℕ
  (gate up down : Mat ℚ)
def MLP.apply (M : MLP) (d : ℕ) (y : Vec ℚ) : Vec ℚ :=
  let gate := linear M.hidden d M.gate y
  let up := linear M.hidden d M.up y
  linear d M.hidden M.down
    (vec M.hidden fun i => roundBf16 (silu (gate i) * up i))

/-! **Single-expert mixtures.** A _single-expert mixture_ is one form of `MoE`, a mixture of experts. It has a number of experts, a matrix $W^{\text{router}}$ with a row of $d$ entries for each, and a shared `MLP` (`Bf16.MLP`). Each expert is an `MLP`, and all have one hidden size. The field `normalize` is `unit` or `none`.
For a vector $y$, let $\ell = W^{\text{router}} y$ (`Bf16.linear`), and let $e$ be the first expert with the largest $\ell_e$. Let $w = 1$ under `normalize = unit`, and otherwise $w = \operatorname{sigmoid}(\ell_e)$ (`Bf16.sigmoid`). The output is the sum of the outputs of the shared `MLP` at $y$ and of expert $e$ at $w y$. -/
structure MoE where
  (experts hidden : ℕ)
  normalize : Bool  -- unit, or none
  router : Mat ℚ
  (gate up down : Cube ℚ)
  shared : MLP
def MoE.apply (E : MoE) (d : ℕ) (y : Vec ℚ) : Vec ℚ :=
  let ℓ := linear E.experts d E.router y
  let e := (List.range E.experts).findIdx fun e =>
    ∀ e' < E.experts, ℓ e' ≤ ℓ e
  let w := if E.normalize then 1 else sigmoid (ℓ e)
  let shared := E.shared.apply d y
  let routed := MLP.apply ⟨E.hidden, E.gate e, E.up e, E.down e⟩ d
    (vec d fun c => y c * w)
  vec d fun c => shared c + routed c

/-! **Written form of attention.** A rotary table of length $n$ (`Bf16.RotaryTable`) is written as an $n \times 64 \times 2$ array of integers, its numbers times $2^{133}$, rounded down. A `RoPE` and a temperature (`Bf16.Position`) are written with all their fields, where what is absent is `none`.
An `Attention` (`Bf16.Attention`) is written without its weights, and with the head dimension $128$. Of explicit tables, the keys' is written as `pos`, and the queries' as `temperature` and as `scale`; otherwise `scale` is `standard`, and what is absent is `none`. The field `mask` is `chunked` with the length of chunks, or `causal` without chunks. The field `kv_map` is the list of the map's first $H$ entries, or `grouped` without a map. -/
def decimal (x : Decimal) : Value := .atom (.real x)
def RotaryTable.written (T : RotaryTable) : Value :=
  .list <| (List.range T.size).map fun t =>
    .list <| (List.range 64).map fun i =>
      let (a, b) := T t i
      .list [.int ⌊2 ^ 133 * a⌋, .int ⌊2 ^ 133 * b⌋]
def RoPE.written (R : RoPE) : Value :=
  .node "RoPE" [("theta", decimal R.theta),
    ("scaling", R.scaling.elim (.word "none") fun s => .node "llama3" [
      ("factor", decimal s.factor),
      ("low_freq_factor", decimal s.low_freq_factor),
      ("high_freq_factor", decimal s.high_freq_factor),
      ("original_context", .int s.original_context)]),
    ("period", R.period.elim (.word "none") (.int ·))]
def LogPosition.written (T : LogPosition) : Value :=
  .node "log_position" [("scale", decimal T.scale), ("floor", .int T.floor),
    ("offset", .int T.offset),
    ("rounding", .word (if T.rounding = .apart then "apart" else "joint"))]
def Attention.written (A : Attention) : Value :=
  let (pos, temperature, scale) : Value × Value × Value := match A.pos with
    | .none T =>
      (.word "none", T.elim (.word "none") (·.written), .word "standard")
    | .rope R => (R.written, .word "none", .word "standard")
    | .secret q k => (k.written, q.written, q.written)
  .node "Attention" [("heads", .int A.heads), ("kv_heads", .int A.kv_heads),
    ("head_dim", .int 128), ("pos", pos), ("temperature", temperature),
    ("scale", scale),
    ("mask", A.mask.elim (.word "causal") fun n =>
      .node "chunked" [("length", .int n)]),
    ("kv_map", A.kv_map.elim (.word "grouped") fun map =>
      .list ((List.range A.heads).map fun h => .int (map h)))]

/-! **Written normalizations, perceptrons and single-expert mixtures.** These are written without gains and weights, and with the constants of their rules. An `RMSNorm` (`Bf16.RMSNorm`) without $\text{dim}$ has `width`, and a single-expert mixture (`Bf16.MoE`) has `none` in the four fields of latent mixtures (`Bf16.LatentMoE`). -/
def RMSNorm.written (N : RMSNorm) : Value :=
  .node "RMSNorm" [("eps", .int N.eps),
    ("dim", N.dim.elim (.word "width") (.int ·))]
def writtenSiluMLP (hidden : ℕ) : Value :=
  .node "MLP" [("hidden", .int hidden), ("act", .word "silu"),
    ("gated", .word "true")]
def MoE.written (E : MoE) : Value :=
  .node "MoE" [("experts", .int E.experts), ("top_k", .int 1),
    ("router", .word "sigmoid"), ("selection_bias", .word "false"),
    ("normalize", .word (if E.normalize then "unit" else "none")),
    ("weight", .word "on_input"), ("latent", .word "none"),
    ("gain", .word "none"), ("shared_gain", .word "none"),
    ("input_gains", .word "none"), ("expert", writtenSiluMLP E.hidden),
    ("shared", writtenSiluMLP E.shared.hidden)]

/-! **Names that proofs use.** -/
def flag (b : Bool) : Value := .word (if b then "true" else "false")
def optional {α : Type} (x : Option α) (f : α → Value) : Value := x.elim (.word "none") f

end KL.Eval.Bf16
