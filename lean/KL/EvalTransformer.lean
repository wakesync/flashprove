-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalTransformer.lean: the scheme int_transformer. -/
import KL.EvalIntShared
import KL.EvalTransformerText

namespace KL.Eval.Int
open Finset

/-! **Clamping and saturation.** _Clamping_ $y \in \mathbb{Z}$ to a clamped format (`Int.Clamped`) gives $\bar y = \operatorname{clamp}_{b - h,\, h}(y)$ (`clampHigh`). Let $e = (y - \bar y) / 2^{b - h}$. The format _saturates_ at $y$ if the flag is signed and $e \notin [-2^{h-1}, 2^{h-1})$, or the flag is symmetric and $|e| \ge 2^{h-1}$. -/
def Clamped.clamp (f : Clamped) (y : ℤ) : ℤ :=
  clampHigh y (f.bits - f.saturatingBits) f.saturatingBits
def Clamped.saturates (f : Clamped) (y : ℤ) : Bool :=
  let e := (y - f.clamp y) / 2 ^ (f.bits - f.saturatingBits)
  match f.flag with
  | .none => false
  | .signed => e < -2 ^ (f.saturatingBits - 1) ∨
      2 ^ (f.saturatingBits - 1) ≤ e
  | .symmetric => 2 ^ (f.saturatingBits - 1) ≤ |e|

/-! **The bytes of a vector.** Take a byte code with $r$ inputs and $m$ outputs (`Int.ByteCode`) and a vector $n \in \mathbb{Z}^d$, and let $d' = \lfloor d / r \rfloor$. The _bytes_ of $n$ are the vector $F \in \mathbb{Z}^{m d'}$ with, for $j < m$ and $c < d'$ (`onBits`),
$$F_{j d' + c} = \sum_{i < r} \Big( a_{ij} + \sum_\ell a_{ij\ell} \cdot (\text{bit } \ell \text{ of } n_{i d' + c}) \Big).$$ -/
def ByteCode.bytes (code : ByteCode) (d : ℕ) (n : ℕ → ℤ) : Vec ℤ :=
  let d' := d / code.tables.length
  vec (code.outputs * d') fun k =>
    (code.tables.mapIdx fun i table =>
      let (constant, factors) := table.getD (k / d') default
      constant + onBits factors (n (d' * i + k % d'))).sum

/-! **Stream rows.** A _stream row_ consists of three vectors, the _residual_ $V$, the _activations_ $x$ and the _bytes_ $F$, a byte code (`Int.ByteCode`), an integer _carry_ $\gamma$, and two bits that say whether it is _capped_ and whether it is _clamped_. -/
structure Row where
  (residual x bytes : Vec ℤ)
  code : ByteCode
  carry : ℤ
  (capped clamped : Bool)

/-! **RMSNorm.** A normalization (`Int.RMSNorm`) whose clamped format has $b$ bits maps $V \in \mathbb{Z}^d$ to a stream row (`Int.Row`).

Let $\bar y_c$ be $y_c$ clamped to the format (`Int.Clamped.clamp`), where
$$L = \Big\lfloor \sqrt{\textstyle\sum_c V_c^2 + \epsilon} \Big\rfloor + 1, \qquad y_c = \Big\lfloor \frac{\lfloor 2^s \lambda / L \rfloor\, V_c}{2^s} \Big\rfloor + 2^{b - 1} + 4.$$
Let $u = \operatorname{round}_{32}(g L)$ (`round`), or $u = 0$ without a residual gain, and $\gamma = \min(u, 2^{24} - 1)$.
The stream row has the residual $V$, the activations $x_c = 2 \bar y_c - 2^b - 7$, the bytes of the vector $\lfloor \bar y_c / 8 \rfloor$ in the normalization's byte code (`Int.ByteCode.bytes`), this code, and the carry $\gamma$. It is capped if $u \ge 2^{24}$, and clamped if the format saturates at some $y_c$. -/
def RMSNorm.apply (N : RMSNorm) (d : ℕ) (V : Vec ℤ) : Row :=
  let b := N.out.bits
  let L := Int.sqrt (dot d V V + N.eps) + 1
  let factor := N.targetNorm * 2 ^ N.shift / L
  let y := vec d fun c => factor * V c / 2 ^ N.shift + 2 ^ (b - 1) + 4
  let clamped := vec d fun c => N.out.clamp (y c)
  let u := N.residualGain.elim 0 fun g => round (g * L) 32
  let carry := min u (2 ^ 24 - 1)
  { residual := V, x := vec d fun c => 2 * clamped c - 2 ^ b - 7
    bytes := N.code.bytes d (clamped · / 8), code := N.code, carry
    capped := 2 ^ 24 ≤ u
    clamped := ∃ c < d, N.out.saturates (y c) }

/-! **Values of cell curves.** Take a cell curve (`Int.CellCurve`) with $m$ units and $b$ coarse factors, a shift $s$ and $x \in \mathbb{Z}$.

Write $x - 1 = 2^s u + r$ with $0 \le r < 2^s$. If $\max(u, 0) < m$, let $(\kappa, a)$ be unit number $\max(u, 0)$ and $p = r + 2^s a$. Otherwise let $\kappa = 0$ and $p = x - 1 - 2^s m$. Let $z = \lfloor p / 2^{s - 6} \rfloor$.
Each gate adds its constant to its sum over the bits of $z$ (`onBits`) and halves the result, rounding down. Let $v$ list bits $0, \dots, b - 1$ of $\kappa$, the indicator of $x = 0$, and these halves.
The _value_ at $x$ is the product of two numbers. The first is the sum over the bits of $\kappa$ with the coarse factors. The second is the constant, plus the sum over the bits of $z$ with the low factors, plus the inner product of $v$ with the high factors. -/
def CellCurve.at (C : CellCurve) (s : ℕ) (x : ℤ) : ℤ :=
  let unit := C.units[((x - 1) / 2 ^ s).toNat]?
  let κ : ℤ := unit.elim 0 fun (κ, _) => κ
  let p : ℤ := unit.elim (x - 1 - 2 ^ s * C.units.length)
    fun (_, a) => (x - 1) % 2 ^ s + 2 ^ s * a
  let z := p / 2 ^ (s - 6)
  let v : List ℤ := (List.range C.coarse.length).map (bitOf κ) ++
    (if x = 0 then 1 else 0) ::
      C.gates.map fun (constant, factors) => (constant + onBits factors z) / 2
  onBits C.coarse κ *
    (C.constant + onBits C.low z + (List.zipWith (· * ·) C.high v).sum)

/-! **Values of exponential tables.** The _value_ $T(x)$ of an exponential table (`Int.ExpTable`) is that of a cell curve at its shift (`Int.CellCurve.at`): a fixed one (`Int.exp16Cells`, `Int.exp18Cells`), or that of a written curve with cells (`Int.BitCurve.cellCurve`). For a written curve without cells, it is the product of the values of its bit curve under its outputs (`Int.BitCurve.form`, `curveAt`). -/
def ExpTable.at (T : ExpTable) (x : ℤ) : ℤ :=
  match T with
  | exp16 s => exp16Cells.at s x
  | exp18 s => exp18Cells.at s x
  | bitCurve B => match B.cells with
    | some c => (B.cellCurve c).at B.shift x
    | none => (B.forms.map fun f => curveAt B.curve (BitCurve.form f) x).prod

/-! **Values of sigmoid tables.** The _value_ of a sigmoid table at $x$ is that of its bit curve under its output (`Int.SigmoidTable`, `curveAt`). -/
def SigmoidTable.at (S : SigmoidTable) (x : ℤ) : ℤ :=
  let (curve, output) := S.curve
  curveAt curve output x

/-! **Softmax weights.** Take a softmax (`Int.Softmax`) whose table $T$ has shift $s$ (`Int.ExpTable.at`), a position $t$, and scores $a_0, \dots, a_m$ with maximum $a^*$. The result consists of _softmax weights_ $p_0, \dots, p_m$ and a number $f$ of _extra bits_.

Unless there is a blockwise rule with $N' \le t$ and $n \le m$, we have $p_j = T(a^* - a_j)$ and $f = 0$.
Otherwise let $\Delta = 2^{s + 1}$, let $a^*_i$ be the maximum of the $a_j$ with $j \le m$ and $n i \le j \le n i + \max(n - 1, 0)$, and let $e_i = \max(0, \lfloor (a^* - a^*_i - 1) / \Delta \rfloor)$. Then $f = b + b'$ and, with $e = e_{\lfloor j / n \rfloor}$ and $w_e = 0$ past the list,
$$p_j = w_e\, T(a^* - a_j - e \Delta).$$ -/
def Softmax.weights (S : Softmax) (t m : ℕ) (a : Vec ℤ) : Vec ℤ × ℕ :=
  let top := largest a m
  match S.blockwise.filter fun B => B.chunk ≤ t ∧ B.block ≤ m with
  | none => (vec (m + 1) fun j => S.curve.at (top - a j), 0)
  | some B =>
    let Δ : ℤ := 2 ^ (S.curve.shift + 1)
    let steps := vec (m / B.block + 1) fun i =>
      let best := largest (fun j => a (B.block * i + j))
        (min (m - B.block * i) (B.block - 1))
      ((top - best - 1) / Δ).toNat
    (vec (m + 1) fun j =>
      let e := steps (j / B.block)
      B.rescaleFactors.getD e 0 * S.curve.at (top - a j - e * Δ),
    B.rescaleBits + B.guardBits)

/-! **Angles of RoPE.** A RoPE (`Int.RoPE`) gives integers $(\cos_{pt}, \sin_{pt})$ for each pair $p < 64$ and position $t$. They are the entry of a table at $p$ and at $t$ modulo the period, or at $t$ if there is no period. For the kind nearest, this is a given table (`Transformer.HasNearestAngles`). For the kind recurrence, its row $p$ follows from the rotation $z_p$ and the amplitude $2^{31} a$ or $A_p$ (`angles`). -/
def RoPE.angles (R : RoPE) (nearestAngles : Mat (ℤ × ℤ)) (positions : ℕ) :
    Mat (ℤ × ℤ) :=
  let table : Mat (ℤ × ℤ) := match R.table with
    | .nearest .. => nearestAngles
    | .recurrence z amplitude => vec 64 fun p =>
      Eval.angles positions (z.getD p 0) <| match amplitude with
        | .inl a => 2 ^ 31 * a
        | .inr A => A.getD p 0
  mat 64 positions fun p t => table p (R.period.elim t (t % ·))

/-! **Rotating heads.** Entries $p$ and $p + 64$ of a head of a vector $y$ form _pair_ $p$. With angles (`Int.RoPE.angles`), _rotating_ at $t$ replaces each pair $(y', y'')$ by $(y' \cos_{pt} - y'' \sin_{pt},\; y'' \cos_{pt} + y' \sin_{pt})$. Without angles it leaves $y$ unchanged. The result is written $R_t y$. -/
def rotate (angles : Option (Mat (ℤ × ℤ))) (t : ℕ) (y : Vec ℤ) (n : ℕ) : ℤ :=
  angles.elim (y n) fun angle =>
    let (cos, sin) := angle (n % 64) t
    cos * y n + sin * if n % 128 < 64 then -y (n + 64) else y (n - 64)

/-! **Temperature factors.** The _factor_ $\nu_t$ of a temperature (`Int.LogPosition`) at position $t$ is entry $\lfloor (t + o) / n \rfloor$ of a fixed list of $33$ integers, or $0$ past its end. -/
def LogPosition.at (T : LogPosition) (t : ℕ) : ℤ :=
  [2048, 2190, 2273, 2332, 2378, 2415, 2447, 2474, 2498, 2520, 2539, 2557,
    2573, 2588, 2603, 2616, 2628, 2640, 2651, 2662, 2672, 2681, 2690, 2699,
    2707, 2715, 2723, 2730, 2738, 2745, 2751, 2758, 2764].getD
    ((t + T.offset) / T.floor) 0

/-! **Ends with weights.** The _ends_ consist of the fields of the model (`Int.Ends`), matrices $W^e$ and $W^h$ of the embedding and the head with a row for each token, a mark for each token, and a table of nearest angles by pair and position. -/
structure WeightedEnds extends Ends where
  (embeddingWeights headWeights : Mat ℤ)
  unusedMarks : Vec Bool
  nearestAngles : Mat (ℤ × ℤ)

/-! **Weights and blocks.** The weights of an attention block are matrices $W^q$, $W^k$, $W^v$ and $W^o$, each with a row for each output, and vectors $k^0$ and $v^0$. Entry $e$ of head $h$ has the index $128 h + e$.
The weights of an MLP are matrices $W^g$, $W^u$ and $W^{\mathrm{down}}$, each with a row for each output.
A _block_ is an attention block (`Int.Attention`) with its weights, or a feed-forward block (`Int.FeedForward`) with weights for its MLP, a router matrix $W^r$, and weights for each expert. -/
structure AttentionWeights where
  (q k v out : Mat ℤ)
  (firstK firstV : Vec ℤ)
structure MLPWeights where
  (gate up down : Mat ℤ)
inductive Block
  | attention (fields : Attention) (weights : AttentionWeights)
  | feedForward (fields : FeedForward) (mlp : MLPWeights) (router : Mat ℤ)
      (experts : Vec MLPWeights)

/-! **Queries, keys and value vectors.** Take an attention block with weights (`Int.Attention`, `Int.Block`), optional angles, and stream rows with bytes $F_t$ (`Int.Row`). Let index $n$ lie in head $h$ and pair $p$. The _query_ at $t$ has the $128 H$ entries (`Int.rotate`, `round`)
$$q_{tn} = \operatorname{round}_{s^q + \beta}\big( \sigma^q_{hp}\, \nu\, (R_t W^q F_t)_n \big),$$
where $(\nu, \beta) = (\nu_t, 11)$ with a temperature (`Int.LogPosition.at`) and $(1, 0)$ without.
With $y = k^0$ if $t = 0$ and $y = W^k F_t$ otherwise, the _key_ at $t$ has the $128 K$ entries $k_{tn} = \operatorname{round}_{s^k}\big( \sigma^k_{hp} (R_t y)_n \big)$.
Let $y = v^0$ if $t = 0$ and $y = W^v F_t$ otherwise. Let the format for values have $b$ bits, and let $u_n = \operatorname{round}_{s^v}(y_n) + 2^{b - 1}$. The _value vector_ $v_t$ has the $128 K$ entries $v_{tn} = \bar u_n - 2^{b - 1}$, where $\bar u_n$ is $u_n$ clamped (`Int.Clamped.clamp`). It is _clamped_ if the format saturates at some $u_n$. -/
def Attention.query (A : Attention) (W : AttentionWeights)
    (angles : Option (Mat (ℤ × ℤ))) (X : Vec Row) (t : ℕ) : Vec ℤ :=
  let F := (X t).bytes
  let y := vec (128 * A.heads) fun n => dot F.size F (W.q n)
  let (ν, β) := A.temperature.elim (1, 0) fun T => (T.at t, 11)
  vec (128 * A.heads) fun n =>
    let σ := (A.qScale.getD (n / 128) []).getD (n % 64) 0
    round (σ * (ν * rotate angles t y n)) (A.qShift + β)
def Attention.key (A : Attention) (W : AttentionWeights)
    (angles : Option (Mat (ℤ × ℤ))) (X : Vec Row) (t : ℕ) : Vec ℤ :=
  let F := (X t).bytes
  let y := vec (128 * A.kvHeads) fun n =>
    if t = 0 then W.firstK n else dot F.size F (W.k n)
  vec (128 * A.kvHeads) fun n =>
    let σ := (A.kScale.getD (n / 128) []).getD (n % 64) 0
    round (σ * rotate angles t y n) A.kShift
def Attention.value (A : Attention) (W : AttentionWeights) (X : Vec Row)
    (t : ℕ) : Vec ℤ × Bool :=
  let F := (X t).bytes
  let u := vec (128 * A.kvHeads) fun n =>
    round (if t = 0 then W.firstV n else dot F.size F (W.v n)) A.vShift +
      2 ^ (A.v.bits - 1)
  (vec (128 * A.kvHeads) fun n => A.v.clamp (u n) - 2 ^ (A.v.bits - 1),
    ∃ n < 128 * A.kvHeads, A.v.saturates (u n))

/-! **The output of a head.** Take an attention block (`Int.Attention`), a query $q$ at position $t$, and keys $k_j$ and value vectors $v_j$ at all positions. Query head $h$ reads key head $g = h \bmod K$.

Let $t_0 = 0$ if the mask is causal, and $t_0 = t - (t \bmod N)$ if it has the chunk length $N$. For $0 \le j \le t - t_0$, the score $a_j$ is $\sigma^s$ times the inner product of head $h$ of $q$ with head $g$ of $k_{t_0 + j}$.
Let these scores have the softmax weights $p_j$ and $f$ extra bits (`Int.Softmax.weights`). The _output_ of head $h$ is the weighted mean (`weightedMean`) of the heads $g$ of the $v_{t_0 + j}$, with weights $p_j$, scale $2^f \sigma^{pv}_h$ and shift $s^{pv} + f$. -/
def Attention.mix (A : Attention) (t : ℕ) (q : Vec ℤ) (k v : ℕ → Vec ℤ)
    (h : ℕ) : Vec ℤ :=
  let g := h % A.kvHeads
  let t₀ := A.mask.elim 0 fun N => t - t % N
  let a := vec (t - t₀ + 1) fun j => A.scoreScale *
    dot 128 (fun e => q (128 * h + e)) fun e => k (t₀ + j) (128 * g + e)
  let (p, f) := A.softmax.weights t (t - t₀) a
  weightedMean (A.pvScale.getD h 0 * 2 ^ f) (A.pvShift + f) (t - t₀ + 1) p
    fun j e => v (t₀ + j) (128 * g + e)

/-! **Attention.** An attention block with weights (`Int.Block`) maps stream rows with activations $x_t$ and carries $\gamma_t$ (`Int.Row`) to a stream row and a bit at each position $t$.

Take the angles of its RoPE, if it has one, with the ends' table of nearest angles (`Int.RoPE.angles`), and the queries, keys and value vectors (`Int.Attention.query`). Let $o_t \in \mathbb{Z}^{128 H}$ join the outputs of all heads at $t$ (`Int.Attention.mix`).
The stream row is the block's normalization (`Int.RMSNorm.apply`) of $\gamma_t x_t + \sigma^o W^o o_t \in \mathbb{Z}^d$. The bit says whether the value vector $v_t$ is clamped. -/
def Attention.apply (A : Attention) (W : AttentionWeights) (E : WeightedEnds)
    (X : Vec Row) : Vec (Row × Bool) :=
  let angles := A.pos.map (·.angles E.nearestAngles X.size)
  let keys := rows X.size (A.key W angles X)
  let values := rows X.size (A.value W X)
  rows X.size fun t =>
    let heads := vec A.heads (A.mix t (A.query W angles X t) keys
      fun j => let (v, _) := values j; v)
    let o := vec (128 * A.heads) fun n => heads (n / 128) (n % 128)
    let (_, clamped) := values t
    (A.norm.apply E.dModel (vec E.dModel fun c =>
        (X t).carry * (X t).x c + A.outScale * dot o.size o (W.out c)),
      clamped)

/-! **Values of activation functions.** Take a piecewise curve (`Int.Activation`) and a list of steps. Let $(\varsigma, z) = (1, x)$ if $x \ge 0$ and $(-1, -1 - x)$ otherwise, and let $u = \lfloor z / 2^c \rfloor$. The lag, the slope and the lift give numbers $\alpha$, $\beta$ and $\delta$: each is the first entry, plus the inner product of the other entries with the bits of the steps taken off $z$ (`takeSteps`). With $0$ for missing entries, the _value_ at $x$ is
$$\varsigma (u - \alpha)(\varsigma \beta - \mathbf{1}_{x < 0}\, \ell_2) + \varsigma (\ell_0 u + \delta) + \ell_1 + \sum_{k < c} \ell_{2 + c - k} \cdot (\text{bit } k \text{ of } x).$$
The _value_ $\varphi_j(x)$ of an activation function in group $j$ is that of curve $j$, or that of the coefficients of group $j$ (`piecewiseBits`), at its steps. It is $0$ if curve $j$ is missing. -/
def PiecewiseCurve.at (P : PiecewiseCurve) (steps : List (ℕ × ℕ)) (x : ℤ) : ℤ :=
  let sign := if x < 0 then -1 else 1
  let z := if x < 0 then -1 - x else x
  let u := z / 2 ^ P.cut
  let (bits, _) := takeSteps steps z
  let form (f : List ℤ) := f.headD 0 + (List.zipWith (· * ·) f.tail bits).sum
  let ℓ (i : ℕ) := P.line.getD i 0
  sign * (u - form P.lag) * (sign * form P.slope - if x < 0 then ℓ 2 else 0) +
    (sign * (ℓ 0 * u + form P.lift) + ℓ 1) +
    ∑ k ∈ range P.cut, ℓ (2 + (P.cut - k)) * bitOf x k
def Activation.at (A : Activation) (j : ℕ) (x : ℤ) : ℤ :=
  match A with
  | piecewise steps curves => (curves.getD j default).at steps x
  | piecewiseBits steps coefs => Eval.piecewiseBits steps
      ⟨3, fun i => let row := (coefs.getD j []).getD i []
        ⟨row.length, (row.getD · 0)⟩⟩ x

/-! **MLP.** An MLP with weights (`Int.MLP`, `Int.Block`) maps bytes $F$ to $W^{\mathrm{down}} h \in \mathbb{Z}^d$, where for $n < M$ and $j = \lfloor n / 128 \rfloor$ (`Int.Activation.at`, `round`)
$$h_n = \sigma^d_j \operatorname{round}_s\big( \varphi_j(\sigma^g_j (W^g F)_n)\, (W^u F)_n \big).$$ -/
def MLP.apply (M : MLP) (W : MLPWeights) (d : ℕ) (F : Vec ℤ) : Vec ℤ :=
  let h := vec M.hidden fun n =>
    let j := n / 128
    let gate := M.gateScale.getD j 0 * dot F.size F (W.gate n)
    M.downScale.getD j 0 *
      round (M.act.at j gate * dot F.size F (W.up n)) M.shift
  vec d fun c => dot M.hidden h (W.down c)

/-! **MLP and MoE blocks.** A feed-forward block with weights (`Int.Block`) maps a stream row with residual $V$, activations $x$ and bytes $F$ (`Int.Row`) to a stream row.

Let $y$ be the image of $F$ under its MLP (`Int.MLP.apply`).
Without routed experts, let $y' = 0$. Otherwise let $e$ be the first of the $E$ indices at which $W^r x$ is largest (`firstMaximum`), or $0$ if $E = 0$, and let $\chi$ be the value of the sigmoid table at $(W^r x)_e$ (`Int.SigmoidTable.at`). Let the table have $n$ output bits, and let the input's byte code have inputs of $b$ bits. Then $y'$ is the image, under the experts' MLP with the weights of expert $e$, of the bytes in this code (`Int.ByteCode.bytes`) of the vector $\operatorname{round}_{n + 4}(\chi\, x_c) + 2^{b - 1}$.
The result is the block's normalization (`Int.RMSNorm.apply`) of $\sigma^r V + y + y' \in \mathbb{Z}^d$. -/
def FeedForward.apply (B : FeedForward) (mlp : MLPWeights) (router : Mat ℤ)
    (experts : Vec MLPWeights) (d : ℕ) (X : Row) : Row :=
  let shared := B.mlp.apply mlp d X.bytes
  let routed := B.routed.elim 0 fun R =>
    let logit := vec R.experts fun e => dot d X.x (router e)
    let e := firstMaximum logit (R.experts - 1)
    let χ := R.gate.at (logit e)
    R.expert.apply (experts e) d <| X.code.bytes d fun c =>
      round (χ * X.x c) (R.gate.outBits + 4) + 2 ^ (X.code.bits - 1)
  B.residual.norm.apply d (vec d fun c =>
    B.residual.scale * X.residual c + shared c + routed c)

/-! **Unused tokens and logits.** By the three cases of used tokens (`Int.Head`), no token is _unused_, or the tokens $u \ge n$ are, or the tokens with a mark.
Take ends (`Int.WeightedEnds`) with their head, and a stream row with activations $x$ and bytes $F$ (`Int.Row`). Let $y = F$ if the projection is coded, and $y_c = \lfloor (x_c + 3) / 8 \rfloor$ for $c < d$ otherwise. The _logits_ are the masked logits (`maskedLogits`) of $y$ and $W^h$, with $(\lambda, b, s) = (\sigma, \mu, s)$. -/
def WeightedEnds.unused (E : WeightedEnds) (u : ℕ) : Bool :=
  match E.usedTokens with
  | .all => false
  | .first n => n ≤ u
  | .marked => E.unusedMarks u
def WeightedEnds.logits (E : WeightedEnds) (X : Row) : Vec ℤ :=
  let y := if E.head.proj.isLeft then X.bytes
    else vec E.dModel fun c => (X.x c + 3) / 8
  maskedLogits E.vocab E.unused y.size y E.headWeights
    E.head.scale E.head.maskBits E.head.shift

end KL.Eval.Int
namespace KL.Eval.Transformer
open KL.Eval.Int

/-! **Overview of int_transformer.** Informally, int_transformer (`Transformer.scheme`) is a transformer in integer arithmetic. In a network in bounds (`Transformer.InBounds`), each layer is attention followed by a gated multilayer perceptron or a mixture of experts that routes each position to one expert. Each block ends with the normalization of its residual sum. This gives a _stream row_ (`Int.Row`): short integers $x$, a carry that restores their length, and a code of $x$ in bytes, on which the large matrices act. Query head $h$ reads key head $h \bmod K$, RoPE pairs entry $p$ of a head with entry $p + 64$, and the key and value at position $0$ come from weights, whatever the token. Informally, an exponential table stands for a multiple of $e^{-c x}$, a sigmoid table for a multiple of $1 / (1 + e^{-c x})$, each with some $c > 0$, and entry $k$ of the temperature factors for $2^{11} (1 + \ln(1 + k) / 10)$.

The vector $W x$ has the entries $\langle W_i, x \rangle$, over the length of $x$. In a network in bounds, a number in a rule is a written field (`Int.Attention.written`), a weight, the mark of a token, a constant of the scheme, or an entry of the table of nearest angles (`Transformer.HasNearestAngles`). -/

/-! **Positions at which clamps count.** _Clamps count_ at position $t$ if $t > 0$. -/
def clampsCount (t : ℕ) : Bool := 0 < t

/-! **The scheme int_transformer.** The quantization scheme (`Scheme`) int_transformer is as follows.

It has these ends (`Int.WeightedEnds`) and blocks (`Int.Block`). Streams and inputs are stream rows (`Int.Row`). Sizes are fields of the model (`Int.Ends`).
A token $u$ is embedded as the embedding's normalization (`Int.RMSNorm.apply`) of $W^e_u \in \mathbb{Z}^d$. The normalization ahead of a block is the identity.
Blocks act as attention (`Int.Attention.apply`) and, at each position, as MLP or MoE (`Int.FeedForward.apply`). A block saturates at $t$ if its input at $t$ is capped, or if clamps count at $t$ (`Transformer.clampsCount`) and this input or, in attention, the value vector $v_t$ (`Int.Attention.query`) is clamped.
The final normalization is the identity. It saturates at $t$ if the stream row is capped and the network does not reach the greatest depth, or if clamps count at $t$ and it is clamped. Logits and unused tokens are the head's (`Int.WeightedEnds.logits`), and activations are the stream row's.
Ends and blocks are written by their fields (`Int.Attention.written`, `Int.FeedForward.written`). A block writes no field of the model. -/
def scheme : Scheme where
  numerics := .transformer
  Ends := WeightedEnds
  Block := Block
  Stream := Row
  Input := Row
  vocab E := E.vocab
  context E := E.context
  d_model E := E.dModel
  embed E tokens := rows tokens.size fun t =>
    E.embedding.norm.apply E.dModel (E.embeddingWeights (tokens t))
  norm _ _ X := X
  apply E
    | .attention A W, X =>
      let y := A.apply W E X
      vec X.size fun t =>
        let (row, valueClamped) := y t
        (row, (X t).capped ||
          clampsCount t && ((X t).clamped || valueClamped))
    | .feedForward B mlp router experts, X => rows X.size fun t =>
      (B.apply mlp router experts E.dModel (X t),
        (X t).capped || clampsCount t && (X t).clamped)
  finalNorm E at_max_depth X := vec X.size fun t =>
    (X t, !at_max_depth && (X t).capped || clampsCount t && (X t).clamped)
  logits := WeightedEnds.logits
  activation X := vec X.x.size fun c => X.x c
  unused := WeightedEnds.unused
  endFields E := E.fields
  written | .attention A _ => A.written | .feedForward B .. => B.written
  modelFields _ := []

/-! **The table of nearest angles.** A network _has nearest angles_ if the following holds for each RoPE of its blocks whose table is of the kind nearest (`Int.RoPE`). For all $p < 64$ and all $t$ below the period, or below the context length if there is no period, the ends' table (`Int.WeightedEnds`) has at $(p, t)$ the entry
$$\big( \lfloor a \cos \omega + \tfrac12 \rfloor,\; \lfloor a \sin \omega + \tfrac12 \rfloor \big), \qquad \omega = t\, |\theta|^{-p / 64}.$$
Here $0^{-p / 64} = 0$ for $p > 0$. -/
def HasNearestAngles (N : Network scheme) : Prop :=
  ∀ layer ∈ N.layers, ∀ A W, Block.attention A W ∈ layer →
    ∀ θ a period, A.pos = some ⟨.nearest θ a, period⟩ →
      ∀ p < (64 : ℕ), ∀ t < period.getD N.ends.context,
        let ω : ℝ := t * (θ.mantissa * 10 ^ θ.exponent) ^ (-(p : ℝ) / 64)
        N.ends.nearestAngles p t =
          (⌊a * Real.cos ω + 1 / 2⌋, ⌊a * Real.sin ω + 1 / 2⌋)

end KL.Eval.Transformer
