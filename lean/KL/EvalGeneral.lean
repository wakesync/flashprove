-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalGeneral.lean: the scheme int_general. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Inc. team; Copyright (c) 2025, NVIDIA CORPORATION; Apache-2.0) for a part. -/
import KL.EvalGeneralFast
import KL.EvalIntShared

namespace KL.Eval.General
open Finset
open Dsl (Value)

/-! **Stream rows of int_general.** A _stream row_ consists of three integer vectors, the _residual_ $V$, the _parallel term_ $U$ and the _codes_ $\kappa$, of an integer _carry_ $\gamma$, and of a bit that says whether it is _capped_. The indices of the vectors are _channels_. Its _values_ are $x_c = 2 \kappa_c - 2^{14} - 7$. -/
structure Row where
  (residual parallel code : Vec ℤ)
  carry : ℤ
  capped : Bool
def Row.value (X : Row) (c : ℕ) : ℤ := 2 * X.code c - 2 ^ 14 - 7

/-! **Root-mean-square normalization (RMSNorm).** An _RMSNorm_ has integers $\epsilon$ (`eps`) and $L_0$ (`min_rms`), and an optional integer $g$ (`residual_gain`).
It is _applied_ to vectors $V$ and $U$ with $d$ channels, with constants $(\lambda, s, n)$: a target norm, a shift and a number of saturating bits.
Let
$$L = \max\Big(\Big\lfloor \sqrt{\textstyle\sum_{c < d} V_c^2 + \epsilon} \Big\rfloor + 1,\; L_0\Big), \qquad m = \lfloor \lambda\, 2^s / L \rfloor.$$
Let $\gamma' = \operatorname{round}_{32}(g L)$ (`round`), or $0$ if there is no $g$.
The result is the stream row (`General.Row`) with residual $V$, parallel term $U$, codes (`clampHigh`)
$$\kappa_c = \operatorname{clamp}_{\max(14 - n, 0),\, n}\big(\lfloor m V_c / 2^s \rfloor + 2^{13} + 4\big)$$
and carry $\min(\gamma', 2^{24} - 1)$. It is capped if $\gamma' \ge 2^{24}$. -/
structure RMSNorm where
  (eps min_rms : ℤ)
  residual_gain : Option ℤ
def RMSNorm.apply (N : RMSNorm) (length : ℤ) (shift top d : ℕ)
    (V parallel : Vec ℤ) : Row :=
  let L := max (Int.sqrt (dot d V V + N.eps) + 1) N.min_rms
  let m := length * 2 ^ shift / L
  have carry := N.residual_gain.elim 0 fun g => round (g * L) 32
  { residual := V, parallel
    code := vec d fun c =>
      clampHigh (m * V c / 2 ^ shift + 2 ^ 13 + 4) (14 - top) top
    carry := min carry (2 ^ 24 - 1), capped := 2 ^ 24 ≤ carry }

/-! **The ends of int_general.** The _ends_ have the four listed numbers, of which $d$ is `d_model`. Each token has a bit that says whether it is unused, an _embedding vector_ and a _head vector_. The ends also have the embedding's RMSNorm (`General.RMSNorm`) and an integer _logit scale_. -/
structure Ends where
  (vocab d_model context bias_block : ℕ)
  unused : Vec Bool
  (embedding head : Mat ℤ)
  embedding_norm : RMSNorm
  logit_scale : ℤ

/-! **Constant channels and coded inputs.** A channel $c$ is _constant_ if $\lfloor c / 512 \rfloor$ is `bias_block` and $c \bmod 512 \ge 480$.

The _coded input_ for integers $n_0, \dots, n_{d-1}$ under a byte code is the vector of their bytes (`bytesOf`), with $1536$ in place of $n_c$ in each constant channel. -/
def Ends.constant (E : Ends) (c : ℕ) : Bool :=
  c / 512 = E.bias_block ∧ 480 ≤ c % 512
def Ends.bytes (E : Ends) (code : Ints.Code) (n : ℕ → ℤ) : Vec ℤ :=
  bytesOf code E.d_model fun c => if E.constant c then 1536 else n c

/-! **Normalizing factors.** The _normalizing factor_ of integers $\epsilon$ and $T$ for $Q \in \mathbb{Z}$ is
$$\Big\lfloor \frac{T}{\lfloor \sqrt{Q + \epsilon} \rfloor + 1} \Big\rfloor.$$ -/
def normFactor (eps target squares : ℤ) : ℤ :=
  target / (Int.sqrt (squares + eps) + 1)

/-! **Head scales.** A _head scale_ is either `Scale`, with an integer `by`, or `HeadNorm`, with integers $\epsilon$ (`eps`) and $T$ (`target`) and two matrices.

Let $S$ be a matrix indexed by heads $h < H$ and entries $e < 128$. The _factor_ of head $h$ is `by` under `Scale`. Under `HeadNorm`, it is the normalizing factor (`General.normFactor`) of $\epsilon$ and $T$ for
$$\sum_{h' < H} \mathtt{norm\_groups}_{hh'} \sum_{e < 128} \mathtt{weight}_{h'e}\, S_{h'e}^2.$$ -/
inductive HeadScale
  | Scale («by» : ℤ)
  | HeadNorm (eps target : ℤ) (weight norm_groups : Mat ℤ)
def HeadScale.factors (heads : ℕ) (S : Mat ℤ) : HeadScale → Vec ℤ
  | Scale k => vec heads fun _ => k
  | HeadNorm eps target weight shared =>
    let squares := vec heads fun g =>
      total 128 fun e => weight g e * S g e * S g e
    vec heads fun h => normFactor eps target (dot heads (shared h) squares)

/-! **Output scales.** An _output scale_ is either `Scale`, with an integer `by`, or `OutNorm`, with integers $\epsilon$ (`eps`) and $T$ (`target`), a matrix `stats` and an optional integer $u$ (`parallel`).

At a vector $o$, it gives a _factor_ and a _parallel term_ with $d$ channels. Under `Scale`, they are `by` and $0$. Under `OutNorm`, let $y = \mathtt{stats}\, o$. The factor is the normalizing factor (`General.normFactor`) of $\epsilon$ and $T$ for $\sum_{c < d} y_c^2$. The parallel term is $u y$, or $0$ if there is no $u$. -/
inductive OutScale
  | Scale («by» : ℤ)
  | OutNorm (eps target : ℤ) (stats : Mat ℤ) (parallel : Option ℤ)
def OutScale.apply (d : ℕ) (o : Vec ℤ) : OutScale → ℤ × Vec ℤ
  | Scale k => (k, vec d fun _ => 0)
  | OutNorm eps target stats parallel =>
    let y := vec d fun c => dot o.size o (stats c)
    (normFactor eps target (dot d y y), vec d fun c => parallel.getD 0 * y c)

/-! **Rotary position embedding (RoPE).** A _RoPE_ has a pair of integers (`rotation`) and an integer (`amplitude`) for each parity $p < 2$ of a head's number and each $i < 64$.

Each $(p, i)$ has the rotation table (`angles`) of its rotation and amplitude. -/
structure RoPE where
  rotation : Cube ℤ
  amplitude : Mat ℤ
def RoPE.table (R : RoPE) (positions : ℕ) : Cube (ℤ × ℤ) :=
  vec 2 fun p => vec 64 fun i =>
    angles positions (R.rotation p i 0, R.rotation p i 1) (R.amplitude p i)

/-! **Attention blocks of int_general.** An _attention block_ has a number $H$ of heads and the listed fields. Its weights are the cubes `q`, `k` and `v`, with a vector for each head $h$ and entry $e < 128$, the matrices `first_k` and `first_v`, indexed by $(h, e)$, and the matrix `out`. The matrices `q_scale` and `k_scale` are indexed by $h$ and $i < 64$, `pair_mixing` by $h$ and $z < 2$, and the vector `pv_scale` by $h$. The number `min_reciprocal` enters only the bounds (`General.Attention.InBounds`). The block has two head scales (`General.HeadScale`), an optional RoPE (`General.RoPE`), an optional window length (`mask`), an output scale (`General.OutScale`) and an RMSNorm (`General.RMSNorm`). -/
structure Attention where
  heads : ℕ
  (q k v : Cube ℤ)
  (first_k first_v : Mat ℤ)
  (q_norm k_norm : HeadScale)
  pos : Option RoPE
  (q_scale k_scale pair_mixing : Mat ℤ)
  mask : Option ℕ
  pv_scale : Vec ℤ
  (pv_shift min_reciprocal : ℕ)
  out : Mat ℤ
  out_norm : OutScale
  norm : RMSNorm

/-! **Rotated queries and keys.** Let $S$ be a matrix indexed by heads $h < H$ and entries $e < 128$, and let $y_{he} = \phi_h S_{he}$, where $\phi_h$ are the factors of a head scale at $S$ (`General.HeadScale`). Let $a$ be a matrix of scales, and let a pair $(\cos, \sin)$ be given for each parity and each $i < 64$. With the pair for $(h \bmod 2, i)$, entries $i$ and $i + 64$ of head $h$ in the _rotated matrix_ are (`round`)
$$\operatorname{round}_{31}\big(a_{hi} (\cos \cdot\, y_{hi} - \sin \cdot\, y_{h, i + 64})\big), \qquad \operatorname{round}_{31}\big(a_{hi} (\cos \cdot\, y_{h, i + 64} + \sin \cdot\, y_{hi})\big).$$ -/
def rotated (heads : ℕ) (norm : HeadScale) (scale : Mat ℤ)
    (angle : (parity pair : ℕ) → ℤ × ℤ) (S : Mat ℤ) : Mat ℤ :=
  let φ := norm.factors heads S
  mat heads 128 fun h e =>
    let (cos, sin) := angle (h % 2) (e % 64)
    let other := if e < 64 then -(φ h * S h (e + 64)) else φ h * S h (e - 64)
    round (scale h (e % 64) * (cos * (φ h * S h e) + sin * other)) 31

/-! **The softmax mix of value vectors.** Let $j_0, t \in \mathbb{N}$ and $J = \{j_0, \dots, \max(t, j_0)\}$. Let each position $j \in J$ have a score $s_j$ and a vector $v_j$ of $128$ entries. The _mix_ from $j_0$ to $t$, with a scale and a shift, is the weighted mean (`weightedMean`) of the $v_j$ with weights $p_j = \mathtt{exp}(\max_{i \in J} s_i - s_j)$ (`General.exp`). -/
def mix (scale : ℤ) (shift first t : ℕ) (score : ℕ → ℤ)
    (value : (position entry : ℕ) → ℤ) : Vec ℤ :=
  let n := t - first
  let s := vec (n + 1) fun j => score (first + j)
  let best := largest s n
  let p := vec (n + 1) fun j => exp (best - s j)
  weightedMean scale shift (n + 1) p fun j => value (first + j)

/-! **The rule of Attention.** Fix ends (`General.Ends`). An attention block (`General.Attention`) maps stream rows $X_0, X_1, \dots$ (`General.Row`) to as many. Let $f_t$ be the coded input (`General.Ends.bytes`) for $\lfloor \kappa_c / 8 \rfloor$ under the three-byte code (`threeByteCode`), where $\kappa$ are the codes of $X_t$.
For $W$ one of `q`, `k` and `v`, let $S^W_t$ be the matrix with entries $\langle f_t, W_{he} \rangle$, except that $S^k_0$ is `first_k` and $S^v_0$ is `first_v`.
The queries $q_t$ are $S^q_t$ rotated (`General.rotated`) with `q_norm` and `q_scale`, and the keys $k_t$ are $S^k_t$ rotated with `k_norm` and `k_scale`. The pairs $(\cos, \sin)$ are those at position $t$ of the tables of `pos` (`General.RoPE`), or $(1, 0)$ if there is no RoPE.
The _value vectors_ $v_{th}$ have the entries $\operatorname{clamp}_{9,6}(\operatorname{round}_8((S^v_t)_{he}) + 2^{14}) - 2^{14}$ (`clampHigh`, `round`).
Fix $t$. With $h' = h - (h \bmod 2)$, the score of position $j$ for head $h$ is
$$\sum_{z < 2} \mathtt{pair\_mixing}_{hz}\, \langle q_{t, h' + z},\, k_{j, h' + z} \rangle.$$
The output of head $h$ is the mix (`General.mix`) of the vectors $v_{jh}$ by these scores, with entry $h$ of `pv_scale` and with `pv_shift`. It runs from $j_0$ to $t$, where $j_0 = \max(0, t - \max(0, w - 1))$ for a window of length $w$, and $j_0 = 0$ without a window. Let $o$ be the concatenation of the outputs of all heads.
Let $\phi$ and $U$ be the factor and parallel term of `out_norm` at $o$ (`General.OutScale`), and let $\gamma$ and $x$ be the carry and values of $X_t$. Stream row $t$ of the result is `norm` applied (`General.RMSNorm`) with constants $(122880, 37, 5)$ to $V = \gamma x + \phi \cdot \mathtt{out}\, o$ and $U$. -/
def Attention.apply (A : Attention) (E : Ends) (X : Vec Row) : Vec Row :=
  let d := E.d_model
  let f := rows X.size fun t => E.bytes threeByteCode ((X t).code · / 8)
  let project (W : Cube ℤ) (t : ℕ) :=
    mat A.heads 128 fun h e => dot (3 * d) (f t) (W h e)
  let Sq := rows X.size (project A.q)
  let Sk := rows X.size fun t => if t = 0 then A.first_k else project A.k t
  let Sv := rows X.size fun t => if t = 0 then A.first_v else project A.v t
  let table := A.pos.map (·.table X.size)
  let angle (t p i : ℕ) := table.elim (1, 0) (· p i t)
  let q := rows X.size fun t =>
    rotated A.heads A.q_norm A.q_scale (angle t) (Sq t)
  let k := rows X.size fun t =>
    rotated A.heads A.k_norm A.k_scale (angle t) (Sk t)
  let v := rows X.size fun t => mat A.heads 128 fun h e =>
    clampHigh (round (Sv t h e) 8 + 2 ^ 14) 9 6 - 2 ^ 14
  rows X.size fun t =>
    let score (h j : ℕ) := total 2 fun z => A.pair_mixing h z *
      dot 128 (q t (h - h % 2 + z)) (k j (h - h % 2 + z))
    let heads := vec A.heads fun h => mix (A.pv_scale h) A.pv_shift
      (A.mask.elim 0 fun w => t - (w - 1)) t (score h) (v · h)
    let o := vec (A.heads * 128) fun i => heads (i / 128) (i % 128)
    let (factor, parallel) := A.out_norm.apply d o
    let V := vec d fun c => (X t).carry * (X t).value c +
      factor * dot o.size o (A.out c)
    A.norm.apply 122880 37 5 d V parallel

/-! **Routers, ranks and shares.** A _router_ has a weight matrix `proj` and a vector `logit_bias`, integers `logit_offset` and $b$ (`sigmoid_rank_weight`), a vector $\beta$ (`selection_bias`) and a $7 \times 8$ matrix $\rho$ (`routing_coefs`).
Take logits $\ell_e$ of experts $e < n$, and let $e^*$ be the first maximum of the logits (`firstMaximum`), or $0$ if $n = 0$. Write $[A]$ for $1$ if $A$ holds and $0$ otherwise. Let $z_e = \ell_e - \mathtt{logit\_offset} - [e > e^*]$, and (`General.sigmoid`, `General.exp`)
$$\sigma_e = \mathtt{sigmoid}(z_e), \qquad \pi_e = \mathtt{exp}\big(\lfloor (\ell_{e^*} - \ell_e - [e \le e^*]) / 2^{10} \rfloor + 1\big).$$
Order the experts by decreasing $2^{43} (b\, \sigma_e + \beta_e) + \ell_e$, with ties by increasing $e$. For each _rank_ $r$, let $e_r$ be the expert that has $r$ experts ahead of it, or $0$ if $r \ge n$.
Let $\mu_r = \rho_{0r} + \rho_{1r}\, \sigma_{e_r} + \rho_{2r}\, \pi_{e_r}$.
Let $u_r = \lfloor z_{e_r} / 2^{16} \rfloor$. Let $N_r$ be the sum of $\pi_{e_s}$ over all $s$ with $r \le s < 8$ such that $49 u_r \le 50 u_s$ or $50 u_r \le 49 u_s$.
The result has length $8$. Its entry $r$ is the expert $e_r$ with its _share_
$$\Big\lfloor \frac{2^{32} \mu_r}{\rho_{3r} + \rho_{4r} \sum_{e < n} \pi_e + \rho_{5r} \sum_{s < 8} \mu_s + \rho_{6r}\, [r < 2]\, N_r} \Big\rfloor.$$ -/
structure Router where
  proj : Mat ℤ
  logit_bias : Vec ℤ
  (logit_offset sigmoid_rank_weight : ℤ)
  selection_bias : Vec ℤ
  routing_coefs : Mat ℤ
def Router.shares (R : Router) (n : ℕ) (ℓ : Vec ℤ) : Vec (ℕ × ℤ) :=
  have best := firstMaximum ℓ (n - 1)
  let z := vec n fun e =>
    ℓ e - R.logit_offset - if best < e then 1 else 0
  let σ := vec n fun e => sigmoid (z e)
  let π := vec n fun e =>
    exp ((ℓ best - ℓ e - if e ≤ best then 1 else 0) / 2 ^ 10 + 1)
  have key := vec n fun e =>
    2 ^ 43 * (R.sigmoid_rank_weight * σ e + R.selection_bias e) + ℓ e
  have rank := vec n fun e =>
    #{x ∈ range n | key e < key x ∨ key e = key x ∧ x < e}
  let ranked := vec 8 fun r => (List.range n).findIdx (rank · = r) % n
  let ρ := R.routing_coefs
  let μ := vec 8 fun r =>
    ρ 0 r + ρ 1 r * σ (ranked r) + ρ 2 r * π (ranked r)
  have u := vec 8 fun r => z (ranked r) / 2 ^ 16
  let N (r : ℕ) := total (8 - r) fun i =>
    if 49 * u r ≤ 50 * u (r + i) ∨ 50 * u r ≤ 49 * u (r + i)
    then π (ranked (r + i)) else 0
  let P := total n π
  let S := total 8 μ
  vec 8 fun r => (ranked r, 2 ^ 32 * μ r / (ρ 3 r + ρ 4 r * P +
    ρ 5 r * S + ρ 6 r * if r < 2 then N r else 0))

/-! **Tiles of gated neurons.** A _tile_ is a group of $128$ consecutive neurons. Let tile $g$ have a gate scale $a_g$ and coefficients of an activation function $\operatorname{act}_g$ (`piecewiseBits`) with the fixed steps (`fixedSteps`). For matrices $W^{\mathrm{gate}}$ and $W^{\mathrm{up}}$ and an input $f$, _neuron_ $i$, with $g = \lfloor i / 128 \rfloor$, is (`round`)
$$\operatorname{round}_{22}\big(\operatorname{act}_g(a_g \langle f, W^{\mathrm{gate}}_i \rangle) \cdot \langle f, W^{\mathrm{up}}_i \rangle\big).$$ -/
def neurons (tiles : ℕ) (gate_scale : Vec ℤ) (act : Cube ℤ)
    (gate up : Mat ℤ) (f : Vec ℤ) : Vec ℤ :=
  vec (tiles * 128) fun i =>
    round (piecewiseBits fixedSteps (act (i / 128))
      (gate_scale (i / 128) * dot f.size f (gate i)) * dot f.size f (up i)) 22

/-! **TiledMLP blocks.** A _TiledMLP block_ is a multilayer perceptron (MLP) in tiles (`General.neurons`). It has `dense_tiles` _dense_ tiles with weight matrices `gate`, `up` and `down`. Each of its `experts` experts has `expert_tiles` tiles and three such matrices. Each tile has a gate scale, coefficients of an activation function and a tile scale; those of expert tiles depend on the tile's index and not on the expert. The block also has a number `top_k`, an output scale (`General.OutScale`), a router (`General.Router`), a residual scale and an RMSNorm (`General.RMSNorm`). -/
structure TiledMLP where
  (dense_tiles experts expert_tiles top_k : ℕ)
  (gate up down : Mat ℤ)
  (expert_gate expert_up expert_down : Cube ℤ)
  (gate_scale expert_gate_scale : Vec ℤ)
  (act expert_act : Cube ℤ)
  (tile_scale expert_tile_scale : Vec ℤ)
  out_norm : OutScale
  router : Router
  residual_scale : ℤ
  norm : RMSNorm

/-! **The routed term.** Fix ends (`General.Ends`) and a TiledMLP block (`General.TiledMLP`). Let $x$ be the values of a stream row (`General.Row`). Expert $e$ has the logit $\ell_e = \langle x, \mathtt{proj}_e \rangle + \mathtt{logit\_bias}_e - 2^{41}$.
Let $\sigma^* = \mathtt{sigmoid}(\max_e \ell_e)$ (`General.sigmoid`), where the maximum is $\ell_0$ if there are no experts. Let $f$ be the coded input (`General.Ends.bytes`) for $\operatorname{round}_{15}(\sigma^* x_c) + 1024$ under the two-byte code (`twoByteCode`).
The _output_ of expert $e$ is its matrix `expert_down` applied to its neurons at $f$ (`General.neurons`), each times the `expert_tile_scale` of its tile. The _routed term_ is the sum, over the ranks $r <$ `top_k`, of the share times the output of the expert of rank $r$ (`General.Router`). -/
def TiledMLP.routed (M : TiledMLP) (E : Ends) (X : Row) : Vec ℤ :=
  let d := E.d_model
  let x := vec d X.value
  let ℓ := vec M.experts fun e =>
    dot d x (M.router.proj e) + (M.router.logit_bias e - 2 ^ 41)
  let σ := sigmoid (largest ℓ (M.experts - 1))
  let f := E.bytes twoByteCode fun c => round (σ * x c) 15 + 1024
  let shares := M.router.shares M.experts ℓ
  let parts : Mat ℤ := vec M.top_k fun r =>
    let (e, share) := shares r
    let y := neurons M.expert_tiles M.expert_gate_scale M.expert_act
      (M.expert_gate e) (M.expert_up e) f
    let scaled := vec y.size fun i => M.expert_tile_scale (i / 128) * y i
    vec d fun c => share * dot y.size scaled (M.expert_down e c)
  vec d fun c => total M.top_k (parts · c)

/-! **The rule of TiledMLP.** Fix ends (`General.Ends`). A TiledMLP block (`General.TiledMLP`) maps a stream row with residual $V'$, parallel term $U$ and codes $\kappa$ (`General.Row`) to a stream row. Let $y$ be the neurons (`General.neurons`) of the dense tiles at the coded input (`General.Ends.bytes`) for $\lfloor \kappa_c / 8 \rfloor$ under the two-byte code (`twoByteCode`). Let $y'$ be $y$ with each neuron times the `tile_scale` of its tile, and let $\phi$ be the factor of `out_norm` at $y$ (`General.OutScale`).
Let $R$ be the routed term of the stream row (`General.TiledMLP.routed`), or $0$ if `top_k` is $0$.
The result is `norm` applied (`General.RMSNorm`) with constants $(110592, 39, 4)$ to $V$ and $0$, where
$$V = \mathtt{residual\_scale} \cdot V' + U + \phi \cdot \mathtt{down}\, y' + R.$$ -/
def TiledMLP.apply (M : TiledMLP) (E : Ends) (X : Row) : Row :=
  let d := E.d_model
  let y := neurons M.dense_tiles M.gate_scale M.act M.gate M.up
    (E.bytes twoByteCode (X.code · / 8))
  let scaled := vec y.size fun i => M.tile_scale (i / 128) * y i
  let (factor, _) := M.out_norm.apply d y
  let routed := if M.top_k = 0 then vec d fun _ => 0 else M.routed E X
  let V := vec d fun c => M.residual_scale * X.residual c + X.parallel c +
    (factor * dot y.size scaled (M.down c) + routed c)
  M.norm.apply 110592 39 4 d V (vec d fun _ => 0)

/-! **The logits of a stream row.** Let $x$ be the values of a stream row (`General.Row`). Let $x'_c$ be $1024$ in the constant channels (`General.Ends.bytes`) and $\lfloor (x_c + 3) / 8 \rfloor$ in the others. The logits are the masked logits (`maskedLogits`) of $x'$ for the head vectors and the logit scale, with $b = 31$ and $s = 11$. -/
def Ends.logits (E : Ends) (X : Row) : Vec ℤ :=
  let x := vec E.d_model fun c =>
    if E.constant c then 1024 else (X.value c + 3) / 8
  maskedLogits E.vocab E.unused E.d_model x E.head E.logit_scale 31 11

/-! **Written forms of int_general.** Ends, blocks and their parts are written with the listed fields and constants, arrays in the listed sizes (`array`, `array₂`, `array₃`). Formats (`format`) and linear maps stand for the weights. The format of an RMSNorm is that of the input of a byte code, which is a code of the stream row without its lowest $3$ bits. The number of heads is written for both `heads` and `kv_heads`. A missing window is written as `causal`, and anything else that is missing as `none`. Three fields of the ends have shared forms (`usedTokens`, `embeddingAndHead`). -/
def RMSNorm.written (N : RMSNorm) : Value := .node "RMSNorm"
  [("out", format "int" 11), ("overflow", .word "clamp_high_bits"),
   ("eps", .int N.eps), ("min_rms", .int N.min_rms),
   ("residual_gain", N.residual_gain.elim (.word "none") .int)]
def linear (bits : ℕ) : Value := .node "Linear"
  [("weights", format "int" bits), ("ref_row_norm", .word "implied")]
def coded (bytes : ℕ) : Value := .node "CodedLinear"
  [("input", format "int" 11), ("bytes", .int bytes),
   ("weights", format "int" 8), ("ref_row_norm", .word "implied")]
def HeadScale.written (heads : ℕ) : HeadScale → Value
  | Scale k => .node "Scale" [("by", .int k)]
  | HeadNorm eps target weight shared => .node "HeadNorm"
    [("eps", .int eps), ("target", .int target),
     ("weight", array₂ heads 128 weight),
     ("norm_groups", array₂ heads heads shared)]
def OutScale.written (bits : ℕ) : OutScale → Value
  | Scale k => .node "Scale" [("by", .int k)]
  | OutNorm eps target _ parallel => .node "OutNorm"
    [("eps", .int eps), ("target", .int target), ("stats", linear bits),
     ("parallel", parallel.elim (.word "none") .int)]
def RoPE.written (R : RoPE) : Value := .node "RoPE"
  [("rotation", array₃ 2 64 2 R.rotation),
   ("amplitude", array₂ 2 64 R.amplitude),
   ("table", .word "recurrence"), ("head_sets", .int 2)]
def Attention.written (A : Attention) : Value := .node "Attention"
  [("heads", .int A.heads), ("kv_heads", .int A.heads),
   ("head_dim", .int 128), ("qkv", coded 3), ("first_kv", format "int" 23),
   ("q_norm", A.q_norm.written A.heads), ("k_norm", A.k_norm.written A.heads),
   ("pos", A.pos.elim (.word "none") (·.written)),
   ("q_scale", array₂ A.heads 64 A.q_scale),
   ("k_scale", array₂ A.heads 64 A.k_scale), ("v_out", format "int" 15),
   ("pair_mixing", array₂ A.heads 2 A.pair_mixing),
   ("mask", A.mask.elim (.word "causal") fun n =>
     .node "window" [("length", .int n)]),
   ("softmax", .word "exp"), ("pv_scale", array A.heads A.pv_scale),
   ("pv_shift", .int A.pv_shift), ("min_reciprocal", .int A.min_reciprocal),
   ("out", linear 10), ("out_norm", A.out_norm.written 10),
   ("norm", A.norm.written)]
def Router.written (R : Router) (n : ℕ) : Value := .node "Router"
  [("proj", linear 16), ("max_top_k", .int 8),
   ("logit_bias", array n R.logit_bias), ("logit_offset", .int R.logit_offset),
   ("sigmoid_rank_weight", .int R.sigmoid_rank_weight),
   ("selection_bias", array n R.selection_bias),
   ("routing_coefs", array₂ 7 8 R.routing_coefs)]
def TiledMLP.written (M : TiledMLP) : Value :=
  let act (n : ℕ) (c : Cube ℤ) : Value :=
    .node "piecewise_bits" [("coefs", array₃ n 3 43 c)]
  .node "TiledMLP"
  [("tile", .int 128), ("dense_tiles", .int M.dense_tiles),
   ("experts", .int M.experts), ("expert_tiles", .int M.expert_tiles),
   ("top_k", .int M.top_k), ("gate_up", coded 2),
   ("gate_scale", array M.dense_tiles M.gate_scale),
   ("expert_gate_scale", array M.expert_tiles M.expert_gate_scale),
   ("act", act M.dense_tiles M.act),
   ("expert_act", act M.expert_tiles M.expert_act),
   ("tile_scale", array M.dense_tiles M.tile_scale),
   ("expert_tile_scale", array M.expert_tiles M.expert_tile_scale),
   ("down", linear 10), ("out_norm", M.out_norm.written 8),
   ("router", M.router.written M.experts),
   ("residual_scale", .int M.residual_scale), ("norm", M.norm.written)]
def Ends.written (E : Ends) : List (String × Value) :=
  ("vocab", .int E.vocab) :: ("used_tokens", usedTokens E.vocab E.unused) ::
  ("d_model", .int E.d_model) :: ("context", .int E.context) ::
  ("bias_block", .int E.bias_block) ::
  embeddingAndHead E.embedding_norm.written "values" E.logit_scale

/-! **Blocks of int_general.** A _block_ is an attention block (`General.Attention`) or a TiledMLP block (`General.TiledMLP`). -/
inductive Block
  | attention (A : Attention)
  | tiledMLP (M : TiledMLP)

/-! **Overview of int_general.** Informally, `int_general` (`General.scheme`) is a transformer in integer arithmetic. In a network in bounds (`General.InBounds`), each layer is an attention block followed by a block of dense and expert neurons, the number of heads is even, at most $8$ experts are chosen, and a layer that chooses any has at least $8$. Each block ends with a normalization, whose output is a _stream row_ with $14$ bits for each channel (`General.Row`). Attention restores the length by a multiplier, and the other block adds to the vector ahead of the normalization. The first matrices of a block read numbers of $11$ bits in a code of two or three bytes, and constant channels give them a bias (`General.Ends.bytes`). Each query head has a key head of its own, rotation pairs entry $i$ of a head with entry $i + 64$, and the key and value at position $0$ come from weights, whatever the token. Further normalizations, rotary position embedding, a window and the use of experts are optional. Informally, the function $\mathtt{exp}(x)$ stands for $2^{23 - y}$ with $y = x / 2^{18}$, and $\mathtt{sigmoid}(x)$ for $2^{11} / (1 + e^{-y})$ with $y = x / 2^{28}$.

A product $W x$ has $d$ entries. An inner product runs over the length of its first vector. A number in a rule is a field, or else a constant of the scheme. -/

/-! **The scheme int_general.** The quantization scheme (`Scheme`) int_general has its own ends (`General.Ends`) and blocks (`General.Block`). Streams and inputs are stream rows (`General.Row`). Sizes are those of the ends.
The stream row of a token is the embedding's RMSNorm applied (`General.RMSNorm`) with constants $(110592, 24, 4)$ to the token's embedding vector and $0$.
The normalization ahead of a block is the identity. An attention block maps all stream rows together (`General.Attention.apply`), and a TiledMLP block each on its own (`General.TiledMLP.apply`). The saturation bit of a position is set if its input is capped.
The final normalization is the identity. Its saturation bit is set if the stream row is capped and the network does not reach the greatest depth. The ends give the unused tokens and the logits (`General.Ends.logits`), and the activations are the values of the stream row.
Ends and blocks are written as defined (`General.Ends.written`). Blocks write no fields of the model. -/
def scheme : Scheme where
  numerics := .general
  Ends := Ends
  Block := Block
  Stream := Row
  Input := Row
  vocab := (·.vocab)
  context := (·.context)
  d_model := (·.d_model)
  embed E tokens := rows tokens.size fun t =>
    E.embedding_norm.apply 110592 24 4 E.d_model
      (E.embedding (tokens t)) (vec E.d_model fun _ => 0)
  norm _ _ X := X
  apply E b X :=
    let Y := match b with
      | .attention A => A.apply E X
      | .tiledMLP M => rows X.size fun t => M.apply E (X t)
    vec X.size fun t => (Y t, (X t).capped)
  finalNorm _ at_max_depth X := vec X.size fun t =>
    (X t, !at_max_depth && (X t).capped)
  logits := Ends.logits
  activation X := vec X.code.size fun c => (X.value c : ℚ)
  unused E := E.unused
  endFields := Ends.written
  written | .attention A => A.written | .tiledMLP M => M.written
  modelFields _ := []

end KL.Eval.General
