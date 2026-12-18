-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsKeygen.lean: the range rules of int_transformer under keygen. -/
import KL.EvalTransformer
import KL.EvalBoundsLines

namespace KL.Eval.Int
open Finset

/-! **Names of alternatives.** These name the two kinds of a head's projection (`Int.Head`) and of a RoPE's amplitude (`Int.RoPE`). -/
scoped notation "codedProjection" => Sum.inl
scoped notation "plainProjection" => Sum.inr
scoped notation "oneAmplitude" => Sum.inl
scoped notation "amplitudesByPair" => Sum.inr

/-! **Integers and matrices in a format.** The four kinds of formats (`Int.Format`) have the integers in $\mathrm{int}(b)$ (`IsSigned`), $\mathrm{uint}(b)$ (`IsUnsigned`), $\operatorname{bytes}(n)$ (`InBytes`) and the closed interval. A matrix _is in a format at size_ $m \times m'$ if the format has all entries in its first $m$ rows and $m'$ columns. -/
def Format.Has : Format → ℤ → Prop
  | int b, x => IsSigned b x
  | uint b, x => IsUnsigned b x
  | bytes n, x => InBytes n x
  | range low high, x => low ≤ x ∧ x ≤ high
def Format.Holds (f : Format) (rows columns : ℕ) (M : Mat ℤ) : Prop :=
  ∀ r < rows, ∀ c < columns, f.Has (M r c)

/-! **Shapes.** An attention block (`Int.Attention`) is _well shaped_ if $K \mid H$, $\sigma^{pv}$ has $H$ entries, $\sigma^q$ and $\sigma^k$ have the shapes $H \times 64$ and $K \times 64$, and spectral bounds that are lists have $H$ and $K$ entries. An MLP (`Int.MLP`) is _well shaped_ if $128 \mid M$, and $\sigma^g$, $\sigma^d$ and a list of piecewise curves have $M / 128$ entries. -/
def Attention.Shaped (A : Attention) : Prop :=
  (A.kvHeads ∣ A.heads ∧ A.pvScale.length = A.heads) ∧
  ∀ x ∈ [(A.heads, A.qScale, A.qSpectralBound),
      (A.kvHeads, A.kScale, A.kSpectralBound)],
    let (heads, scale, bound) := x
    (scale.length = heads ∧ ∀ row ∈ scale, row.length = 64) ∧
    ∀ l, bound = .given l → l.length = heads
def MLP.Shaped (M : MLP) : Prop :=
  128 ∣ M.hidden ∧ M.gateScale.length = M.hidden / 128 ∧
    M.downScale.length = M.hidden / 128 ∧
    ∀ steps curves, M.act = .piecewise steps curves →
      curves.length = M.hidden / 128

/-! **Inner products for a byte code.** Take a byte code with $r$ inputs and $m$ outputs (`Int.ByteCode`) and a width $d$.

The code has a fixed $m \times m$ matrix $G$ with rows $G_a$, its _gauge_ (`gaugeOfTwo`, `gaugeOfThree`), and a fixed _nonlinearity constant_ $\zeta$.
Let $d' = \lfloor d / r \rfloor$. For $g \in \mathbb{Z}^m$ and $u \in \mathbb{Z}^{m d'}$, let $(g * u)_c = \sum_{j < m} g_j u_{j d' + c}$.
The _inner product for the code_ is $\langle u, v \rangle_G = \sum_{a < m} \sum_{c < d'} (G_a * u)_c\, (G_a * v)_c$. -/
def ByteCode.gauge : ByteCode → List (List ℤ) × ℤ
  | code10x2 => ([[97, -124], [64, 256]], 100)
  | code9x3 => ([[16, -104, 32], [80, -8, -96], [128, 192, 256]], 49)
  | code11x2 => (gaugeOfTwo, 225)
  | code11x3 => (gaugeOfThree, 9770)
def ByteCode.places (code : ByteCode) (d : ℕ) : ℕ :=
  d / code.tables.length
def ByteCode.applied (code : ByteCode) (d : ℕ) (row : List ℤ) (u : ℕ → ℤ)
    (c : ℕ) : ℤ :=
  ∑ j ∈ range code.outputs, row.getD j 0 * u (code.places d * j + c)
def ByteCode.inner (code : ByteCode) (d : ℕ) (u v : ℕ → ℤ) : ℤ :=
  ∑ a ∈ range code.outputs, ∑ c ∈ range (code.places d),
    let (G, _) := code.gauge
    let row := G.getD a []
    code.applied d row u c * code.applied d row v c

/-! **The standard nonlinearity bound.** Each byte code has fixed pairs $(g, B)$ of a vector and a bound. A vector $u$ _keeps the nonlinearity bound with factor_ $\tau$ if $\sum_{c < d'} (g * u)_c^2 \le d' B \tau^2$ for each pair (`Int.ByteCode.inner`). -/
def ByteCode.Straight (code : ByteCode) (d τ : ℕ) (u : ℕ → ℤ) : Prop :=
  let bars : List (List ℤ × ℤ) := match code with
    | code10x2 => [([1, 4], 121)]
    | code9x3 => [([2, 3, 4], 225)]
    | code11x2 => [([5, -4], 121)]
    | code11x3 => [([1, -1, 0], 12), ([-3, 7, -3], 20)]
  ∀ bar ∈ bars,
    let (g, B) := bar
    ∑ c ∈ range (code.places d), code.applied d g u c ^ 2 ≤
      code.places d * B * τ ^ 2

/-! **Coded linear maps under keygen.** Take a coded linear map with the bound $S$ on its sums (`Int.CodedLinear`), a width $d$, and a normalization (`Int.RMSNorm`) with target $\lambda$ whose byte code has inputs of $b$ bits. Let $m$, $d'$, $\zeta$ and $\langle \cdot, \cdot \rangle_G$ be those of this code (`Int.ByteCode.inner`).

The _cap_ is
$$\kappa = \Big\lfloor \frac{(2^{b - 1} S)^2}{\big( \lfloor \lambda / 8 \rfloor + \lfloor \sqrt{d} / 2 \rfloor + 2 \big)^2 + d' \zeta} \Big\rfloor.$$
Behind this normalization, the map _takes_ a matrix with $n$ rows, at factor $\tau$, if the matrix is in the map's format at size $n \times m d'$ (`Int.Format.Holds`) and each row $u$ has $\langle u, u \rangle_G \le \kappa$. If the standard nonlinearity bound applies, each row also keeps it with factor $\tau$ (`Int.ByteCode.Straight`). -/
def CodedLinear.cap (C : CodedLinear) (N : RMSNorm) (d : ℕ) : ℤ :=
  let (_, ζ) := N.code.gauge
  (C.maxSum * 2 ^ (N.code.bits - 1)) ^ 2 /
    ((N.targetNorm / 8 + d.sqrt / 2 + 2 : ℕ) ^ 2 +
      N.code.places d * ζ)
def CodedLinear.Takes (C : CodedLinear) (N : RMSNorm) (d τ rows : ℕ)
    (M : Mat ℤ) : Prop :=
  C.weights.Holds rows (N.code.outputs * N.code.places d) M ∧
  ∀ r < rows, N.code.inner d (M r) (M r) ≤ C.cap N d ∧
    (C.nonlinearityBound → N.code.Straight d τ (M r))

/-! **Spectral bounds under keygen.** A spectral bound (`Int.SpectralBound`) that is a word _holds_ for all matrices. For a list $r_0, r_1, \dots$, let $b \in \mathbb{N}$ be least with $r_i < 2^b$ for all $i$. The bound _holds_ at head $h$ for $M \in \mathbb{Z}^{128 \times 128}$ if there is $R \in \mathbb{Z}^{128 \times 128}$ with entries in $[-2^b, 128^{\lfloor (b + 8) / 7 \rfloor} - 2^b)$ such that all entries of
$$(r_h^2 - 2^{b + 11}) I - M - R R^T$$
lie in $[-2^{b + 4}, 2^{b + 4})$. -/
def SpectralBound.Holds (B : SpectralBound) (h : ℕ) (M : ℕ → ℕ → ℤ) : Prop :=
  ∀ bounds, B = .given bounds →
    let b := (bounds.foldl max 0).toNat.size
    ∃ R : ℕ → ℕ → ℤ, ∀ x < 128, ∀ y < 128,
      R x y ∈ Set.Ico (-2 ^ b) (128 ^ ((b + 8) / 7) - 2 ^ b) ∧
      (if x = y then bounds.getD h 0 ^ 2 - 2 ^ (b + 11) else 0) - M x y -
        ∑ z ∈ range 128, R x z * R y z ∈ Set.Ico (-2 ^ (b + 4)) (2 ^ (b + 4))

/-! **Attention weights under keygen.** An attention block (`Int.Attention`) _takes_ weights (`Int.Block`) behind a normalization, at width $d$, if the conditions below hold.

Let $S$, $\kappa$ and $\langle \cdot, \cdot \rangle_G$ be those of its coded linear map behind this normalization (`Int.CodedLinear.Takes`). For scales $\sigma$, a matrix with rows $u_n$ and a vector $f$, the _matrix of head_ $h$ has at $(x, y)$, with $x' = 128 h + x$ and $y' = 128 h + y$, the entry
$$\sigma_{h,\, x \bmod 64}\, \sigma_{h,\, y \bmod 64} \big( -\lfloor -S^2 / \kappa \rfloor \langle u_{x'}, u_{y'} \rangle_G + f_{x'} f_{y'} \big).$$
The coded linear map takes $W^q$, $W^k$ and $W^v$, with $128 H$, $128 K$ and $128 K$ rows, at factor $1$. The $128 K$ entries of $k^0$ and of $v^0$ are in their format (`Int.Format.Holds`).
The spectral bound for queries holds (`Int.SpectralBound.Holds`) at each $h < H$ for the matrix of $(\sigma^q, W^q, 0)$, and that for keys at each $h < K$ for the matrix of $(\sigma^k, W^k, k^0)$.
The matrix $W^o$ is in its format at size $d \times 128 H$. -/
def Attention.Takes (A : Attention) (W : AttentionWeights) (before : RMSNorm)
    (d : ℕ) : Prop :=
  let often := -(-(A.qkv.maxSum : ℤ) ^ 2 / A.qkv.cap before d)
  let matrix (scale : List (List ℤ)) (M : Mat ℤ) (first : ℕ → ℤ) (h x y : ℕ) :=
    (scale.getD h []).getD (x % 64) 0 * (scale.getD h []).getD (y % 64) 0 *
      (often * before.code.inner d (M (128 * h + x)) (M (128 * h + y)) +
        first (128 * h + x) * first (128 * h + y))
  (A.qkv.Takes before d 1 (128 * A.heads) W.q ∧
    A.qkv.Takes before d 1 (128 * A.kvHeads) W.k ∧
    A.qkv.Takes before d 1 (128 * A.kvHeads) W.v) ∧
  (∀ n < 128 * A.kvHeads,
    A.firstKv.Has (W.firstK n) ∧ A.firstKv.Has (W.firstV n)) ∧
  (∀ h < A.heads, A.qSpectralBound.Holds h (matrix A.qScale W.q 0 h)) ∧
  (∀ h < A.kvHeads,
    A.kSpectralBound.Holds h (matrix A.kScale W.k W.firstK h)) ∧
  A.out.Holds d (128 * A.heads) W.out

/-! **MLP weights under keygen.** An MLP (`Int.MLP`) _takes_ weights (`Int.Block`) behind a normalization, at width $d$, if its coded linear map takes $W^g$ and $W^u$ with $M$ rows at factor $1$ (`Int.CodedLinear.Takes`), and $W^{\mathrm{down}}$ is in its format at size $d \times M$. -/
def MLP.Takes (M : MLP) (W : MLPWeights) (before : RMSNorm) (d : ℕ) :
    Prop :=
  M.gateUp.Takes before d 1 M.hidden W.gate ∧
  M.gateUp.Takes before d 1 M.hidden W.up ∧
  M.down.Holds d M.hidden W.down

end KL.Eval.Int
namespace KL.Eval.Transformer
open KL.Eval.Int

/-! **The last normalization before a layer.** The _last normalization before_ layer $0$ is the embedding's. That before layer $i + 1$ is the normalization of the second block of layer $i$, if this layer has two blocks and the second is a feed-forward block. Otherwise it is a default value, on which the range rules (`Transformer.KeygenBounds`) do not depend. -/
def normBefore (N : Network scheme) : ℕ → RMSNorm
  | 0 => N.ends.embedding.norm
  | i + 1 => match N.layers[i]? with
    | some [_, .feedForward B ..] => B.residual.norm
    | _ => default

/-! **Range rules under keygen.** A network of width $d$ with $L$ layers (`Transformer.scheme`) _keeps the range rules of keygen_ if the following holds.

Each layer is an attention block followed by a feed-forward block (`Int.Block`). The attention block and each MLP are well shaped (`Int.Attention.Shaped`). The attention block takes its weights (`Int.Attention.Takes`) behind the last normalization before the layer (`Transformer.normBefore`). Behind the normalization of the attention block, the MLP takes its weights (`Int.MLP.Takes`) and the experts' MLP those of each expert. With routed experts, $W^r$ is in its format at size $E \times d$ (`Int.Format.Holds`).
With $n_v$ tokens, $W^e$ is in its format at size $n_v \times d$. The head's projection is coded and takes $W^h$ with $n_v$ rows at factor $2$ (`Int.CodedLinear.Takes`), behind the last normalization before layer $L$. For unused tokens $v < n_v$ (`Int.WeightedEnds.logits`), the first $m d'$ entries of $W^h_v$ are $0$, with $m$ and $d'$ of that normalization's byte code (`Int.ByteCode.inner`).
The network has nearest angles (`Transformer.HasNearestAngles`). -/
def KeygenBounds (N : Network scheme) : Prop :=
  let E : WeightedEnds := N.ends
  (∀ i < N.layers.length, ∃ A W B own router experts,
    N.layers[i]? = some [.attention A W, .feedForward B own router experts] ∧
    (A.Shaped ∧ A.Takes W (normBefore N i) E.dModel) ∧
    (B.mlp.Shaped ∧ B.mlp.Takes own A.norm E.dModel) ∧
    ∀ R ∈ B.routed,
      R.expert.Shaped ∧ R.router.Holds R.experts E.dModel router ∧
      ∀ e < R.experts, R.expert.Takes (experts e) A.norm E.dModel) ∧
  (E.embedding.weights.Holds E.vocab E.dModel E.embeddingWeights ∧
    let last := normBefore N N.layers.length
    (∃ C, E.head.proj = codedProjection C ∧
      C.Takes last E.dModel 2 E.vocab E.headWeights) ∧
    ∀ v < E.vocab, E.unused v →
      ∀ c < last.code.outputs * last.code.places E.dModel,
        E.headWeights v c = 0) ∧
  HasNearestAngles N

end KL.Eval.Transformer
