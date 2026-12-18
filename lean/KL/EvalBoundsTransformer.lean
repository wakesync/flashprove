-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsTransformer.lean: the bounds on a network in int_transformer. -/
import KL.EvalBoundsKeygen
import KL.EvalBoundsKit

namespace KL.Eval.Int
open Finset

/-! **The number of positions in a table.** A bit says whether a model counts as _chunked_. The _number of positions_ $n$ is the chunk length $8192$ for a chunked model, and the context length rounded up to a multiple of $32$ otherwise. -/
def positions (chunked : Bool) (context : ℕ) : ℕ :=
  if chunked then 8192 else 32 * ((context + 31) / 32)

/-! **The fixed coded linear map.** The _fixed coded linear map_ (`Int.CodedLinear`) has the format int(8), the bound $7900000$ and no nonlinearity bound. -/
def fixedLinear : CodedLinear :=
  { weights := .int 8, maxSum := 7900000, nonlinearityBound := false }

/-! **Outer normalizations.** The _outer normalization_ (`Int.RMSNorm`) with shift $s$, integer $\epsilon$ and residual gain $g$ has the target $110592$, a clamped format of $14$ bits with $4$ saturating bits and the flag none, and the code code11x3. -/
def outerNorm (shift : ℕ) (eps residualGain : ℤ) : RMSNorm :=
  { eps, targetNorm := 110592, shift, code := .code11x3
    out := { bits := 14, saturatingBits := 4, flag := .none }
    residualGain := some residualGain }

/-! **Fixed fields of attention.** An attention block (`Int.Attention`) _has the fixed fields_ if the listed fields have the listed values (`Int.fixedLinear`). The softmax is blockwise (`Int.Softmax`) if and only if the model is chunked (`Int.positions`), and only $\epsilon$ is free in the normalization. -/
def Attention.HasFixedFields (A : Attention) (chunked : Bool) : Prop :=
  A = { A with
    qkv := fixedLinear, firstKv := .int 23, out := .int 10
    qShift := 24, kShift := 24, vShift := 8
    v := { bits := 15, saturatingBits := 6, flag := .none }
    qSpectralBound := .implied, kSpectralBound := .implied
    softmax := {
      curve := .exp16 17
      blockwise := if chunked then some {
          chunk := 8192, block := 2048, rescaleBits := 22, guardBits := 5
          rescaleFactors := (List.range 23).map fun e => 2 ^ (22 - e) }
        else none }
    norm := {
      eps := A.norm.eps, targetNorm := 122880, shift := 29
      out := { bits := 14, saturatingBits := 5, flag := .none }
      code := .code11x2, residualGain := none } }

/-! **Shared values.** _Shared values_ consist of natural numbers $K_0$, $q_0$, $E_0$ and $G_0$, a rotation $z_p \in \mathbb{Z}^2$ (`turn`) and an amplitude $A_p \in \mathbb{Z}$ for each pair $p$, a bit _late_, and integers $\omega$, $\rho$ and $\tau$. -/
structure Shared where
  (kvHeads ratio experts expertGroups : ℕ)
  (turn : ℕ → ℤ × ℤ) (amplitude : ℕ → ℤ) (late : Bool)
  (ω ρ τ : ℤ)

/-! **The shared RoPE.** Take shared values (`Int.Shared`). The _shared RoPE_ (`Int.RoPE`) is of the kind recurrence with the rotations $z_p$, $p < 64$. It has the one amplitude $a \in \mathbb{N}$ if $A_p = 2^{31} a$ for all $p < 64$, and the $A_p$ otherwise. It has the period $8192$ if the model is chunked (`Int.positions`), and none otherwise. -/
def Shared.rotary (S : Shared) (chunked : Bool) : RoPE :=
  let a : ℕ := (S.amplitude 0 / 2 ^ 31).toNat
  { table := .recurrence ((List.range 64).map S.turn)
      (if ∀ p ∈ range 64, S.amplitude p = 2 ^ 31 * (a : ℤ) then oneAmplitude a
        else amplitudesByPair ((List.range 64).map S.amplitude))
    period := if chunked then some 8192 else none }

/-! **Bounds on shared values.** Shared values (`Int.Shared`) are _in bounds_ for a model of width $D$ with $n$ positions (`Int.positions`) if the following holds.

- $1 \le K_0 \le 32$, $1 \le q_0 \le 16$, $E_0 \le 512$ and $G_0 \le 64$.
- The numbers $\omega$ and $\rho$ bound the roots of $D$ (`RootsFit`), and $\tau \in \mathrm{uint}(14)$ (`IsUnsigned`).
- For each $p < 64$, $z_p$ and $A_p$ are in bounds for $n$ positions (`RotationFits`), and their rotation table (`angles`) has entries $(c, s)$ with $c^2 + s^2 \le \tau^2$ at these positions. -/
def Shared.InBounds (S : Shared) (E : Ends) (chunked : Bool) : Prop :=
  let n := positions chunked E.context
  (S.kvHeads ∈ Icc 1 32 ∧ S.ratio ∈ Icc 1 16 ∧
    S.experts ≤ 512 ∧ S.expertGroups ≤ 64) ∧
  RootsFit E.dModel S.ω S.ρ ∧ IsUnsigned 14 S.τ ∧
  ∀ p < 64, RotationFits n (S.turn p) (S.amplitude p) ∧ ∀ t < n,
    let (c, s) := angles n (S.turn p) (S.amplitude p) t
    c ^ 2 + s ^ 2 ≤ S.τ ^ 2

/-! **Heads, positions and masks.** An attention block (`Int.Attention`) _agrees_ with shared values (`Int.Shared`) if the following holds.

- $K = K_0$ and $H = K_0 q_0$.
- It has the shared RoPE (`Int.Shared.rotary`) or none.
- If the model is chunked (`Int.positions`), there is no RoPE and the bit late is set, then it has the temperature (`Int.LogPosition`) with floor $8192$ and offset $1$. Otherwise it has none.
- If the model is not chunked, the mask is causal. Otherwise the mask has the chunk length $8192$, or it is causal and there is no RoPE. -/
def Attention.Agrees (A : Attention) (S : Shared) (chunked : Bool) : Prop :=
  (A.kvHeads = S.kvHeads ∧ A.heads = S.kvHeads * S.ratio) ∧
  (A.pos = none ∨ A.pos = some (S.rotary chunked)) ∧
  A.temperature = (if chunked ∧ A.pos = none ∧ S.late
    then some { floor := 8192, offset := 1 } else none) ∧
  if chunked then A.mask = some 8192 ∨ A.mask = none ∧ A.pos = none
  else A.mask = none

/-! **Auxiliary numbers of a layer.** The _auxiliary numbers_ of a layer are integers $\kappa$, $\kappa'$, $\mu$, $\varrho$, $\pi$, $\ell_1$ and $\ell_2$, radii $r^q_h$, $r^k_h$ and lengths $\ell^q_h$, $\ell^k_h$ by head, and bounds $B_j$ and $B'_j$ by group, for the MLP and for the experts. -/
structure Helpers where
  (κ κ' μ ϱ π ℓ₁ ℓ₂ : ℤ)
  (qRadius qLength kRadius kLength curve expertCurve : ℕ → ℤ)

/-! **Bounds on a head.** Take auxiliary numbers (`Int.Helpers`), a width $D$, a matrix with rows $u_n$, a vector $f$, scales $\sigma$, a head $h$ and integers $r$ and $\ell$. For $x = (i, p)$ with $i < 2$ and $p < 64$, let $x' = 128 h + 64 i + p$ and $\sigma_x = \sigma_{hp}$. Let $G$ be the gauge of the three-byte code, with $D$ channels (`gaugedInner`, `gaugeOfThree`). Head $h$ is _in bounds_ with radius $r$ and length $\ell$ if the following holds.

- $r \in \mathrm{uint}(40)$, $\ell \in \mathrm{uint}(22)$ and $\sigma_{hp} \in \mathrm{uint}(16)$ for all $p < 64$ (`IsUnsigned`).
- For all $x$, $\langle u_{x'}, u_{x'} \rangle_G \le \kappa$ and $\sigma_x (11172288 \varrho + 1) < 32638 \cdot 2^{24}$.
- The matrix with entries $\sigma_x \sigma_y (\mu \langle u_{x'}, u_{y'} \rangle_G + f_{x'} f_{y'})$ has the certified radius $r$ (`HasRadius`).
- $r \varrho < 2^{24} (\ell - 10)$. -/
def HeadFits (H : Helpers) (D : ℕ) (M : Mat ℤ) (f : ℕ → ℤ)
    (scale : List (List ℤ)) (h : ℕ) (r ℓ : ℤ) : Prop :=
  let n : ℕ × ℕ → ℕ := fun (i, p) => 128 * h + (64 * i + p)
  let inner x y := gaugedInner gaugeOfThree D (M (n x)) (M (n y))
  let s : ℕ × ℕ → ℤ := fun (_, p) => (scale.getD h []).getD p 0
  (IsUnsigned 40 r ∧ IsUnsigned 22 ℓ ∧ ∀ c < 64, IsUnsigned 16 (s (0, c))) ∧
  (∀ x ∈ range 2 ×ˢ range 64, inner x x ≤ H.κ ∧
    s x * (11172288 * H.ϱ + 1) < 32638 * 2 ^ 24) ∧
  HasRadius (fun x y => s x * s y * (H.μ * inner x y + f (n x) * f (n y))) r ∧
  r * H.ϱ < 2 ^ 24 * (ℓ - 10)

/-! **Bounds on attention.** Take an attention block with weights (`Int.Attention`, `Int.Block`), auxiliary numbers (`Int.Helpers`), shared values (`Int.Shared`), a width $D$ and $n$ positions (`Int.positions`). Let $T$ be the table of its softmax (`Int.ExpTable.at`). The block is _in bounds_ if the following holds.

The matrices $W^q$, $W^k$, $W^v$ and $W^o$ are in their formats at sizes $128 H \times 3 D$, $128 K \times 3 D$ (twice) and $D \times 128 H$ (`Int.Format.Holds`), and so are the $128 K$ entries of $k^0$ and of $v^0$. The numbers $\sigma^s$, $\sigma^o$, the normalization's $\epsilon$, $\kappa$, $\mu$, $\varrho$ and $\pi$ lie in $\mathrm{uint}(b)$ for $b = 22, 22, 90, 44, 16, 14, 15$ in turn (`IsUnsigned`).
$\kappa \big( (\rho + 13826)^2 + 9770 D \big) \le (1024 S_{\max})^2$ and $S_{\max}^2 \le \mu \kappa$ (`maxSum`). Also $\varrho \ge \tau$ with a RoPE, and $\varrho \ge 1$ without.
Each head $j < K$ of $(W^k, k^0, \sigma^k)$ is in bounds with $r^k_j$ and $\ell^k_j$ (`Int.HeadFits`). Each of the $128 K$ rows $u$ of $W^v$ has $\langle u, u \rangle_G \le \kappa$, with the same $G$.
For each $h < H$, head $h$ of $(W^q, 0, \sigma^q)$ is in bounds with $r^q_h$ and $\ell^q_h$, and $\sigma^s \ell^q_h \ell^k_{h \bmod K} \le 2^{34} - 256$. The scale $\sigma^{pv}_h \in \mathrm{uint}(44)$ is at least the least reciprocal times $n T(0)$, and $\sigma^{pv}_h + (n / 2)\, T(x) < 2^{s^{pv} - 14} \pi$ for all $0 \le x \le 2^{22}$.
If the model is chunked and there is no RoPE, then for each $h < H$ also $2764\, r^q_h < 2^{35} (\ell^q_h - 10)$, and $2764\, \sigma^q_{hp} (S_{\max} + 1) < 32638 \cdot 2^{35}$ for all $p < 64$. -/
def Attention.InBounds (A : Attention) (W : AttentionWeights) (H : Helpers)
    (S : Shared) (E : Ends) (chunked : Bool) : Prop :=
  let (D, n, T) :=
    (E.dModel, positions chunked E.context, A.softmax.curve.at)
  ((∀ x ∈ [(A.heads, W.q), (A.kvHeads, W.k), (A.kvHeads, W.v)],
      let (heads, matrix) := x
      A.qkv.weights.Holds (128 * heads) (3 * D) matrix) ∧
    A.out.Holds D (128 * A.heads) W.out ∧
    (∀ k < 128 * A.kvHeads,
      A.firstKv.Has (W.firstK k) ∧ A.firstKv.Has (W.firstV k)) ∧
    ∀ x ∈ [(22, A.scoreScale), (22, A.outScale), (90, A.norm.eps), (44, H.κ),
      (16, H.μ), (14, H.ϱ), (15, H.π)],
      let (bits, value) := x; IsUnsigned bits value) ∧
  (H.κ * ((S.ρ + 13826) ^ 2 + 9770 * D) ≤ (1024 * maxSum) ^ 2 ∧
    maxSum ^ 2 ≤ H.μ * H.κ ∧ (if A.pos.isSome then S.τ else 1) ≤ H.ϱ) ∧
  ((∀ j < A.kvHeads,
      HeadFits H D W.k W.firstK A.kScale j (H.kRadius j) (H.kLength j)) ∧
    ∀ k < 128 * A.kvHeads, gaugedInner gaugeOfThree D (W.v k) (W.v k) ≤ H.κ) ∧
  ∀ h < A.heads,
    let m := A.pvScale.getD h 0
    (HeadFits H D W.q 0 A.qScale h (H.qRadius h) (H.qLength h) ∧
      A.scoreScale * H.qLength h * H.kLength (h % A.kvHeads) ≤ 2 ^ 34 - 256 ∧
      IsUnsigned 44 m ∧ A.minReciprocal * n * T 0 ≤ m ∧
      ∀ x : ℕ, x ≤ 2 ^ 22 → m + n / 2 * T x < 2 ^ (A.pvShift - 14) * H.π) ∧
    (chunked → A.pos = none →
      H.qRadius h * 2764 < (H.qLength h - 10) * 2 ^ 35 ∧ ∀ c < 64,
        (A.qScale.getD h []).getD c 0 * 2764 * (maxSum + 1) < 32638 * 2 ^ 35)

/-! **Bounds on the fields of an MLP.** An MLP (`Int.MLP`) is _in bounds_ with numbers $B_j$ if it is well shaped (`Int.Attention.Shaped`) and the following holds. It has the fixed coded linear map (`Int.fixedLinear`), the shift $22$, the format int(10) for $W^{\mathrm{down}}$, and an activation function with the fixed steps (`fixedSteps`) and $3 \times 43$ coefficients for each group. In each group $j$, $\sigma^d_j \in \mathrm{uint}(22)$ (`IsUnsigned`), and the coefficients and $\sigma^g_j$ are in bounds for $B_j$ (`ActivationFits`). -/
def MLP.Fits (M : MLP) (curve : ℕ → ℤ) : Prop :=
  M.Shaped ∧ ∃ c : ℕ → ℕ → ℕ → ℤ,
    M = { M with
      gateUp := fixedLinear, shift := 22, down := .int 10
      act := .piecewiseBits fixedSteps ((List.range (M.hidden / 128)).map
        fun g => (List.range 3).map fun j => (List.range 43).map (c g j)) } ∧
    ∀ g < M.hidden / 128, IsUnsigned 22 (M.downScale.getD g 0) ∧
      ActivationFits (c g) (M.gateScale.getD g 0) (curve g)

/-! **Short weights.** Weights of an MLP (`Int.Block`) at width $D$ are _short for_ $\kappa$ if $W^{\mathrm{down}}$, $W^g$ and $W^u$ are in their formats at sizes $D \times M$ and $M \times 2 D$ (twice) (`Int.Format.Holds`), and each row $u$ of $W^g$ and $W^u$ has $\langle u, u \rangle_G \le \kappa$ for the gauge $G$ of the two-byte code, with $D$ channels (`gaugedInner`, `gaugeOfTwo`). -/
def MLP.Short (M : MLP) (W : MLPWeights) (D : ℕ) (κ : ℤ) : Prop :=
  M.down.Holds D M.hidden W.down ∧ ∀ X ∈ [W.gate, W.up],
    M.gateUp.weights.Holds M.hidden (2 * D) X ∧
    ∀ n < M.hidden, gaugedInner gaugeOfTwo D (X n) (X n) ≤ κ

/-! **Bounds on MLP and MoE blocks.** A feed-forward block with weights (`Int.Block`) is _in bounds_, for auxiliary numbers (`Int.Helpers`), shared values (`Int.Shared`) and a width $D$, if the following holds.

- $\kappa' \in \mathrm{uint}(44)$ and $\kappa' \big( (\rho + 15362)^2 + 225 D \big) \le (1024 S_{\max})^2$ (`maxSum`).
- Its MLP has $M = 128 p g$ for some $1 \le p \le 4$ and $1 \le g \le 64$, is in bounds with the $B_j$ (`Int.MLP.Fits`), and has weights that are short for $\kappa'$ (`Int.MLP.Short`).
- Routed experts, if any, have $E = E_0 > 0$, the format int(16), the table sigmoid11 with shift $32$, and an MLP with $M = 128 G_0 > 0$. The matrix $W^r$ is in its format at size $E \times D$, their MLP is in bounds with the $B'_j$, and the weights of each expert are short for $\kappa'$. -/
def FeedForward.Fits (B : FeedForward) (W : MLPWeights) (router : Mat ℤ)
    (experts : Vec MLPWeights) (H : Helpers) (S : Shared) (D : ℕ) : Prop :=
  (IsUnsigned 44 H.κ' ∧
    H.κ' * ((S.ρ + 15362) ^ 2 + 225 * D) ≤ (1024 * maxSum) ^ 2) ∧
  ((∃ p ∈ Icc 1 4, ∃ g ∈ Icc 1 64, B.mlp.hidden = 128 * (p * g)) ∧
    B.mlp.Fits H.curve ∧ B.mlp.Short W D H.κ') ∧
  ∀ R ∈ B.routed,
    (R = { experts := S.experts, router := .int 16, gate := .sigmoid11 32
           expert := R.expert } ∧ 0 < S.experts ∧
      R.expert.hidden = 128 * S.expertGroups ∧ 0 < S.expertGroups) ∧
    R.router.Holds R.experts D router ∧ R.expert.Fits H.expertCurve ∧
    ∀ e < R.experts, R.expert.Short (experts e) D H.κ'

/-! **Bounds on residuals.** Take an attention block (`Int.Attention`) whose normalization has $\epsilon$, a feed-forward block (`Int.FeedForward`), auxiliary numbers (`Int.Helpers`) and an integer $\omega$. Let $\alpha = \sigma^o$, $\beta = \sigma^r$ and $m = 128 H$. For a function $f$, let $\Sigma(f)$ be the sum of $\sigma^d_j f(B_j)$ over the groups of the MLP, plus the sum of $\sigma^d_j f(B'_j)$ over the groups of the experts' MLP if there is one. The residuals are _in bounds_ if the following holds (`IsUnsigned`, `maxSum`).

- $\beta \in \mathrm{uint}(22)$ and $\ell_1, \ell_2 \in \mathrm{uint}(56)$.
- $2^{46} (\beta + 1)(2^{15} + m \alpha) + 2^{38} (144 S_{\max} + 1)\, \Sigma(B \mapsto 1) \le 2^{79}$.
- $2^{24} (221184 + 2 \omega) + 512\, \omega m \alpha \pi \le \ell_1$.
- $64 \beta \ell_1 + \omega\, \Sigma(B \mapsto B S_{\max} + 2^{22}) \le 64 \ell_2$.
- $245760^2 \le \epsilon$ and $\ell_1^2 + \epsilon < (2^{44} - 1)^2$.
- The normalization of the feed-forward block is the outer normalization (`Int.outerNorm`) with shift $37$ and some $\epsilon'$ and $g$ that take the length $\ell_2$ under limits $(221184, 53, 36)$ (`NormTakes`). -/
def LengthsFit (A : Attention) (B : FeedForward) (H : Helpers) (ω : ℤ) : Prop :=
  let (α, β, ε) := (A.outScale, B.residual.scale, A.norm.eps)
  let m : ℤ := 128 * A.heads
  let part (f : ℤ → ℤ) (curve : ℕ → ℤ) (M : MLP) :=
    ∑ g ∈ range (M.hidden / 128), M.downScale.getD g 0 * f (curve g)
  let sum (f : ℤ → ℤ) := part f H.curve B.mlp +
    B.routed.elim 0 (part f H.expertCurve ·.expert)
  (IsUnsigned 22 β ∧ IsUnsigned 56 H.ℓ₁ ∧ IsUnsigned 56 H.ℓ₂) ∧
  2 ^ 46 * (β + 1) * (2 ^ 15 + m * α) +
    2 ^ 38 * (144 * maxSum + 1) * sum (fun _ => 1) ≤ 2 ^ 79 ∧
  2 ^ 24 * (221184 + 2 * ω) + 512 * ω * m * α * H.π ≤ H.ℓ₁ ∧
  64 * β * H.ℓ₁ + ω * sum (· * maxSum + 2 ^ 22) ≤ 64 * H.ℓ₂ ∧
  (245760 ^ 2 ≤ ε ∧ H.ℓ₁ ^ 2 + ε < (2 ^ 44 - 1) ^ 2) ∧
  ∃ ε g, B.residual.norm = outerNorm 37 ε g ∧ NormTakes ε g 221184 53 36 H.ℓ₂

/-! **The canonical form of used tokens.** Let $n$ tokens of a vocabulary be used. The _canonical form_ of the used tokens (`Int.Head`) is all if $n$ is the size of the vocabulary. Otherwise it is the first $n$ if these are used, and marks if not. -/
def usedOf (vocab : ℕ) (unused : ℕ → Bool) : UsedTokens :=
  let n := (List.range vocab).countP (!unused ·)
  if n = vocab then .all
  else if ∀ v < n, ¬unused v then .first n else .marked

/-! **Bounds on the ends.** Ends of width $D$ (`Int.WeightedEnds`) are _in bounds_ with an integer $\omega$ if the following holds.

- The head (`Int.Head`) has a linear map in int(15), the bound $2078277632$ on logits, the shift $11$ and $31$ mask bits.
- The matrices $W^e$ and $W^h$, the unused tokens and the head's scale are in bounds, with width $D$ and $D$ inputs, for $Q = 4096 (\omega + 27649)^2$ (`EndsFit`).
- The embedding has the format $[-4227200, 4226943]$ and an outer normalization with shift $24$ (`Int.outerNorm`) whose $\epsilon$ and $g$ take the length $4227200\, \omega$ under limits $(442368, 29, 17)$ (`NormTakes`).
- The used tokens have their canonical form (`Int.usedOf`). -/
def WeightedEnds.Fits (E : WeightedEnds) (ω : ℤ) : Prop :=
  E.head = { proj := plainProjection (.int 15), maxLogit := some 2078277632
             scale := E.head.scale, shift := 11, maskBits := 31 } ∧
  EndsFit E.vocab E.dModel E.dModel (E.embeddingWeights · ·) (E.headWeights · ·)
    E.unused E.head.scale (4096 * (ω + 27649) ^ 2) ∧
  (∃ ε g, E.embedding =
      { weights := .range (-4227200) 4226943, norm := outerNorm 24 ε g } ∧
    NormTakes ε g 442368 29 17 (4227200 * ω)) ∧
  E.usedTokens = usedOf E.vocab E.unused

end KL.Eval.Int
namespace KL.Eval.Transformer
open KL.Eval.Int

/-! **Range rules under commit_proof.** A network (`Transformer.scheme`) _keeps the range rules of commit_proof_ if it has a layer and the following holds for some value of the bit chunked (`Int.positions`) and some shared values. The shared values are in bounds (`Int.Shared.InBounds`), the ends are in bounds with $\omega$ (`Int.WeightedEnds.Fits`), and each layer has auxiliary numbers (`Int.Helpers`) with these properties.

- The layer is an attention block followed by a feed-forward block (`Int.Block`).
- The attention block has the fixed fields (`Int.Attention.HasFixedFields`), is well shaped (`Int.Attention.Shaped`) and agrees with the shared values (`Int.Attention.Agrees`).
- Both blocks and their residuals are in bounds (`Int.Attention.InBounds`, `Int.FeedForward.Fits`, `Int.LengthsFit`). -/
def CommitBounds (N : Network scheme) : Prop :=
  let E : WeightedEnds := N.ends
  N.layers ≠ [] ∧ ∃ (chunked : Bool) (S : Shared),
    S.InBounds E.toEnds chunked ∧ E.Fits S.ω ∧
    ∀ layer ∈ N.layers, ∃ A W B mlp router experts, ∃ H : Helpers,
      layer = [.attention A W, .feedForward B mlp router experts] ∧
      (A.HasFixedFields chunked ∧ A.Shaped ∧ A.Agrees S chunked) ∧
      A.InBounds W H S E.toEnds chunked ∧
      B.Fits mlp router experts H S E.dModel ∧
      LengthsFit A B H S.ω

/-! **Range rules of int_transformer.** A network (`Transformer.scheme`) is _in bounds_ if it keeps the range rules that its field range_check names (`Int.Ends`, `Transformer.KeygenBounds`, `Transformer.CommitBounds`). -/
def InBounds (N : Network scheme) : Prop :=
  let E : WeightedEnds := N.ends
  if E.keygen then KeygenBounds N else CommitBounds N

end KL.Eval.Transformer
