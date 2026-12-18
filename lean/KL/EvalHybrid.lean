-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalHybrid.lean: the scheme int_hybrid. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Inc. team; Copyright (c) 2025, NVIDIA CORPORATION; Apache-2.0) for a part. -/
import KL.EvalHybridFast
import KL.EvalIntShared
import KL.EvalTables

namespace KL.Eval.Hybrid
open Finset
open Dsl (Value)

/-! **Overview of int_hybrid.** Informally, the scheme `int_hybrid` (`Hybrid.scheme`) is a hybrid of state-space, attention and mixture-of-experts blocks in integer arithmetic. The residual stream is kept normalized: a _stream row_ has $14$ bits for each channel, and one multiplier, the _carry_, that restores the length up to a constant factor (`Hybrid.Row`). Each block adds its update to a multiple of the restored stream row and normalizes again (`Hybrid.Block.apply`). A linear map on the stream reads either its values or three bytes for each channel (`Hybrid.Row.bytes`). Sums are exact. Exponentials, sigmoids and softplus are fixed tables, and a number that overflows is clamped in its high bits and keeps its low bits (`clampHigh`). A number in a rule is a field of the block or the ends, or else a constant of the scheme. Among $K$ key-value heads, attention head $h$ reads the one with number $h \bmod K$. Clamps and the cap of an expert block's latent normalization don't set the saturation bit, and a carry counts as capped from half its range on. -/

/-! **Stream rows of int_hybrid.** A _stream row_ consists of a vector $\kappa$ of integer _codes_, a vector $x$ of integer _values_, an integer _carry_ $\gamma$, and a bit that says whether it is _capped_. The indices of the vectors are _channels_. -/
structure Row where
  (code value : Vec ℤ)
  carry : ℤ
  capped : Bool

/-! **Root-mean-square normalization (RMSNorm) of int_hybrid.** The _constants of a normalization_ are $g, a, s, b \in \mathbb{N}$, numbers $\ell$ and $h$ of low and high bits, and a _zero point_ $m \in \mathbb{Z}$.
Take such constants, $\epsilon \in \mathbb{Z}$ and $V \in \mathbb{Z}^n$, and let
$$L = \Big\lfloor \sqrt{\lfloor (\|V\|^2 + \epsilon) / (g n) \rfloor} \Big\rfloor + 1.$$
The _normalization_ of $V$ is the stream row (`Hybrid.Row`) with

- the codes $\kappa_c = \operatorname{clamp}_{\ell, h}(\operatorname{round}_s(V_c \lfloor 2^a / L \rfloor) + m)$ (`clampHigh`, `round`);
- the values $\kappa_c - m$;
- the carry $\min(L, 2^{b + 1} - 1)$.

It is capped if and only if $L \ge 2^b$.
The _stream constants_ $(u, a, s)$ are the constants $g = 2^u$, $a$, $s$, $b = 18$, $\ell = 12$, $h = 2$ and $m = 8194$. -/
structure NormConstants where
  (g a s b ℓ h : ℕ)
  m : ℤ
def NormConstants.rmsNorm (C : NormConstants) (n : ℕ) (ε : ℤ) (V : Vec ℤ) :
    Row :=
  let L := Int.sqrt ((dot n V V + ε) / (C.g * n)) + 1
  let code := vec n fun c =>
    clampHigh (round (V c * (2 ^ C.a / L)) C.s + C.m) C.ℓ C.h
  { code, value := vec n fun c => code c - C.m
    carry := min L (2 ^ (C.b + 1) - 1), capped := 2 ^ C.b ≤ L }
def streamNorm (u a s : ℕ) : NormConstants :=
  { g := 2 ^ u, a, s, b := 18, ℓ := 12, h := 2, m := 8194 }

/-! **The bytes of a stream row.** The _bytes_ $F \in \mathbb{Z}^{3 d}$ of a stream row (`Hybrid.Row`) with $d$ channels are the bytes (`bytesOf`) of the numbers $\lfloor \kappa_c / 2^2 \rfloor$ under the listed byte code. -/
def Row.bytes (r : Row) (d : ℕ) : Vec ℤ :=
  bytesOf [
    (-114, [-1, 0, 1, -1, 1, 1, 5, 7, 14, 28, 58, 116]),
    (-95, [0, -1, 1, 0, 2, 1, 4, 6, 12, 24, 47, 94]),
    (-127, [1, 1, -1, 2, 0, 3, 2, 8, 16, 32, 63, 126])]
    d (r.code · / 2 ^ 2)

/-! **Blockwise softmax.** A _blockwise softmax_ consists of four natural numbers: a chunk length $C$, a block length $B$, `rescale_bits` and `guard_bits`.
Take integer scores $s_0, \dots, s_t$ with maximum $s^*$. Let $t_0 = C \lfloor t / C \rfloor$. For $i \le \lfloor t / B \rfloor$, let $s^*_i$ be the maximum (`largest`) of $s_j$ over a segment of positions:

- if $t_0 \le B i$, over $t_0 \le j \le t$;
- otherwise over $B i \le j \le \min(B i + B - 1, t)$.

Let
$$e_i = \max(\lfloor (s^* - s^*_i - 1) / 2^{17} \rfloor, 0).$$
Let $a_0, \dots, a_{19}$ be the listed factors, and $a_e = 0$ for $e \ge 20$. With $e = e_{\lfloor j / B \rfloor}$, the _weight_ of $j \le t$ is $a_e \exp^-(s^* - s_j - 2^{17} e)$ (`Hybrid.exp`). -/
structure Blockwise where
  (chunk block rescale_bits guard_bits : ℕ)
def Blockwise.weights (B : Blockwise) (score : Vec ℤ) (t : ℕ) : Vec ℤ :=
  let top := largest score t
  let t₀ := B.chunk * (t / B.chunk)
  let steps := vec (t / B.block + 1) fun i =>
    let best := if t₀ ≤ B.block * i
      then largest (score <| t₀ + ·) (t % B.chunk)
      else largest (score <| B.block * i + ·)
        (min (B.block - 1) (t - B.block * i))
    ((top - best - 1) / 2 ^ 17).toNat    -- 0 at a negative number
  vec (t + 1) fun j =>
    let e := steps (j / B.block)
    [4194304, 1877004, 839983, 375903, 168221, 75281, 33689, 15076, 6747,
      3019, 1351, 605, 271, 121, 54, 24, 11, 5, 2, 1].getD e 0 *
      exp (top - score j - e * 2 ^ 17)

/-! **The output of an attention head.** Take scores $s_j \in \mathbb{Z}$ and values $v_j \in \mathbb{Z}^{128}$ for $j \le t$. Sums are over $j \le t$, and $P = \sum p_j$. Under the plain softmax, let $p_j = \exp^-(\max_{i \le t} s_i - s_j)$ (`Hybrid.exp`). The _output_ is, in each entry (`round`),
$$\operatorname{round}_{41}\big(\lfloor 2^{41} / P \rfloor \textstyle\sum p_j v_j\big).$$
Under a blockwise softmax, let $p_j$ be its weights (`Hybrid.Blockwise`) and $n = 41 + \text{rescale\_bits} + \text{guard\_bits}$. Let $f = 2^{\text{guard\_bits}}$ if $t$ is less than the chunk length, and $f = 1$ otherwise. The output is
$$\operatorname{round}_n\big(f \lfloor 2^n / (f P) \rfloor \textstyle\sum p_j v_j\big).$$ -/
def attend (softmax : Option Blockwise) (t : ℕ) (score : Vec ℤ)
    (value : (entry : ℕ) → Vec ℤ) : Vec ℤ :=    -- then by position
  match softmax with
  | none =>
    let top := largest score t
    let p := vec (t + 1) fun j => exp (top - score j)
    let factor := 2 ^ 41 / total (t + 1) p
    vec 128 fun c => round (factor * dot (t + 1) p (value c)) 41
  | some B =>
    let p := B.weights score t
    let n := 41 + B.rescale_bits + B.guard_bits
    let f : ℤ := if t < B.chunk then 2 ^ B.guard_bits else 1
    let factor := f * (2 ^ n / (f * total (t + 1) p))
    vec 128 fun c => round (factor * dot (t + 1) p (value c)) n

/-! **Attention blocks of int_hybrid.** An _attention block_ consists of numbers $H$ of heads and $K$ of key-value heads, a softmax that is blockwise (`Hybrid.Blockwise`) or plain (`none`), and integer matrices $W^q$, $W^k$, $W^v$ and $W^{\text{out}}$.
Take stream rows of $d$ channels, with values $x_t$ (`Hybrid.Row`) and bytes $F_t$ (`Hybrid.Row.bytes`) at position $t$. In each entry (`Hybrid.requantize`), let
$$k_t = \operatorname{requant}_{18, 13}(W^k x_t), \quad v_t = \operatorname{requant}_{18, 15}(W^v x_t) \in \mathbb{Z}^{128 K},$$
$$q_t = \operatorname{requant}_{9, 12}(W^q F_t) \in \mathbb{Z}^{128 H}.$$
Write $u^{(i)}$ for the entries $128 i, \dots, 128 i + 127$ of a vector $u$. For $h < H$ and $g = h \bmod K$, let $y_t^{(h)}$ be the output (`Hybrid.attend`) under the block's softmax, for the scores $\langle q_t^{(h)}, k_j^{(g)} \rangle$ and the values $v_j^{(g)}$, $j \le t$.
The _update_ at $t$ is $W^{\text{out}} y_t \in \mathbb{Z}^d$. -/
structure Attention where
  (heads kv_heads : ℕ)
  softmax : Option Blockwise
  (q k v out : Mat ℤ)
def Attention.update (A : Attention) (d : ℕ) (X : Vec Row) : Mat ℤ :=
  let n := 128 * A.kv_heads
  let key := rows X.size fun t => vec n fun c =>
    requantize 18 13 (dot d (X t).value (A.k c))
  let value := rows n fun c => vec X.size fun t =>
    requantize 18 15 (dot d (X t).value (A.v c))
  rows X.size fun t =>
    let F := (X t).bytes d
    let query := vec (128 * A.heads) fun c =>
      requantize 9 12 (dot (3 * d) F (A.q c))
    let head : Mat ℤ := vec A.heads fun h =>
      let g := h % A.kv_heads
      let score := vec (t + 1) fun j =>
        dot 128 (query <| 128 * h + ·) (key j <| 128 * g + ·)
      attend A.softmax t score (value <| 128 * g + ·)
    let y := vec (128 * A.heads) fun c => head (c / 128) (c % 128)
    vec d fun c => dot (128 * A.heads) y (A.out c)

/-! **Mixture-of-experts blocks.** A _mixture-of-experts block_ consists of

- the numbers of experts, of chosen experts, of latent channels, and of neurons in an expert and in the shared expert;
- a bit that says whether the experts read three bytes or two;
- integer vectors and matrices, named as the fields;
- matrices $\text{up}_e$ and $\text{down}_e$ for each expert $e$. -/
structure MoE where
  (experts top_k latent hidden shared_hidden : ℕ)
  three_bytes : Bool
  (router_scale gain out_scale selection_bias : Vec ℤ)
  (router_proj latent_in latent_out neuron_scale : Mat ℤ)
  (shared_up shared_down : Mat ℤ)
  (up down : Cube ℤ)

/-! **The latent codes.** The _latent code_ for three bytes is the listed byte code (`bytesOf`), and that for two bytes is the two-byte code (`twoByteCode`). -/
def latentCode (three_bytes : Bool) : List (ℤ × List ℤ) :=
  if three_bytes then [
    (-121, [0, 1, 0, 0, 2, 4, 8, 15, 30, 61, 121]),
    (-85, [1, -1, 1, 2, 1, 2, 4, 11, 22, 41, 85]),
    (-107, [-1, 1, 0, 0, 2, 4, 8, 13, 26, 55, 107])]
  else twoByteCode

/-! **The update of a mixture-of-experts block.** Take a mixture-of-experts block (`Hybrid.MoE`) with $N$ experts, and a stream row of $d$ channels with values $x$ (`Hybrid.Row`). Take the normalization (`Hybrid.NormConstants.rmsNorm`) of $\text{latent\_in} \cdot x \in \mathbb{Z}^{\text{latent}}$, with the listed constants and $\epsilon = 0$. Let $\gamma'$ be its carry, and $F'$ the bytes (`bytesOf`) of its codes under the block's latent code (`Hybrid.latentCode`).
Expert $e < N$ has the score $s_e = \operatorname{sigmoid}(\text{router\_scale}_e \langle x, \text{router\_proj}_e \rangle)$ (`Hybrid.sigmoid`) and the rank $N (s_e + 256\, \text{selection\_bias}_e) - e$. It is _chosen_ if fewer than `top_k` experts have a greater rank. The share of $e$ is (`round`)
$$\sigma_e = \operatorname{round}_{43}\Big(s_e\, \text{gain}_e \Big\lfloor 2^{24} \gamma'^2 \Big/ \sum_{e' \text{ chosen}} s_{e'} \Big\rfloor\Big).$$
Neuron $k < \text{hidden}$ of expert $e$ is (`Hybrid.relu2`)
$$\nu_{e,k} = \operatorname{relu2}_{12, 5}(\langle F', \text{up}_{e,k} \rangle)\, \text{neuron\_scale}_{e,k}.$$
With $n = \lfloor \text{latent} / 4 \rfloor$, let $u = \sum_{e \text{ chosen}} \sigma_e\, \text{down}_e \cdot \nu_e \in \mathbb{Z}^{5 n}$.
Let $P$ be the listed $4 \times 5$ matrix, with $P_{r, i} = 0$ for $r \ge 4$. For $l < \text{latent}$, let (`Hybrid.requantize`)
$$y_l = \operatorname{requant}_{25, 23}\Big(\sum_{i < 5} P_{\lfloor l / n \rfloor, i}\, u_{n i + (l \bmod n)}\Big).$$
With $F$ the bytes of the stream row (`Hybrid.Row.bytes`), shared neuron $k < \text{shared\_hidden}$ is $\nu'_k = \operatorname{relu2}_{13, 6}(\langle F, \text{shared\_up}_k \rangle)$.
Entry $c < d$ of the _update_ is
$$\text{out\_scale}_c \langle \nu', \text{shared\_down}_c \rangle + \langle y, \text{latent\_out}_c \rangle.$$ -/
def MoE.update (E : MoE) (d : ℕ) (r : Row) : Vec ℤ :=
  let latent := NormConstants.rmsNorm
    { g := 44302336, a := 26, s := 31, b := 13, ℓ := 8, h := 3, m := 1024 }
    E.latent 0 (vec E.latent fun l => dot d r.value (E.latent_in l))
  let code := latentCode E.three_bytes
  let F' := bytesOf code E.latent latent.code
  let score := vec E.experts fun e =>
    sigmoid.value (E.router_scale e * dot d r.value (E.router_proj e))
  let rank := vec E.experts fun e =>
    E.experts * (score e + 256 * E.selection_bias e) - e
  let chosen := (range E.experts).filter fun e =>
    #{e' ∈ range E.experts | rank e < rank e'} < E.top_k
  let factor := 2 ^ 24 * (latent.carry * latent.carry) / ∑ e ∈ chosen, score e
  let share := lazy E.experts fun e => round (score e * E.gain e * factor) 43
  let neuron := lazy E.experts fun e => vec E.hidden fun k =>
    relu2 12 5 (dot (code.length * E.latent) F' (E.up e k)) *
      E.neuron_scale e k
  let n := E.latent / 4
  let u := vec (5 * n) fun l =>
    ∑ e ∈ chosen, share e * dot E.hidden (neuron e) (E.down e l)
  let P : List (List ℤ) :=
    [[4, 0, 0, 0, 3], [1, 4, 0, 0, -1], [0, 1, 4, 0, 2], [0, 0, 1, 4, -1]]
  let y := vec E.latent fun l => requantize 25 23 (∑ i ∈ range 5,
    (P.getD (l / n) []).getD i 0 * u (n * i + l % n))
  let F := r.bytes d
  let shared := vec E.shared_hidden fun k =>
    relu2 13 6 (dot (3 * d) F (E.shared_up k))
  vec d fun c =>
    E.out_scale c * dot E.shared_hidden shared (E.shared_down c) +
      dot E.latent y (E.latent_out c)

/-! **Projections with a convolution.** A _projection with a convolution_ consists of an integer matrix $W$, a matrix $\tau$ of kernels and a vector $\beta$ of biases.
Take sizes $n$ and $d$ and vectors $F_t \in \mathbb{Z}^{3 d}$, and let $u_t = W F_t \in \mathbb{Z}^n$. Entry $c < n$ of the _convolution_ at $t$ is $2^{12} \beta_c$ plus the causal convolution (`causalConv`) at $t$ of $u_{0, c}, u_{1, c}, \dots$ with the kernel $\tau_c$. -/
structure Conv where
  (proj taps : Mat ℤ)
  bias : Vec ℤ
def Conv.apply (C : Conv) (n d : ℕ) (F : Mat ℤ) : Mat ℤ :=
  let u := rows F.size fun t => vec n fun c => dot (3 * d) (F t) (C.proj c)
  rows F.size fun t => vec n fun c =>
    causalConv (C.taps c) (u · c) t + 2 ^ 12 * C.bias c

/-! **State-space blocks.** A _state-space block_ (Mamba2) consists of

- numbers $H$ of heads and $G$ of groups;
- a precision, high or low, and a scan, extended or standard;
- an integer `norm_eps` and integer vectors, named as the fields;
- two projections with a convolution, `x` and `bc` (`Hybrid.Conv.apply`);
- integer matrices $W^{\text{dt}}$, $W^z$ and $W^{\text{out}}$. -/
structure Mamba2 where
  (heads groups : ℕ)
  (high_precision extended_scan : Bool)
  norm_eps : ℤ
  (dt_scale gate_scale state_floor dt_bias A_log D : Vec ℤ)
  (x bc : Conv)
  (dt z out : Mat ℤ)

/-! **The gated scan.** Take a state-space block (`Hybrid.Mamba2`) and vectors $F_t \in \mathbb{Z}^{3 d}$. Precision and scan are the block's. Let $n = \lfloor H / G \rfloor$. Below, channel $c < 64 H$ has the head $h = \lfloor c / 64 \rfloor$, and head $h$ has the group $g = \lfloor h / n \rfloor$. Let $x_t \in \mathbb{Z}^{64 H}$ be $\operatorname{silu}_x$ (`Hybrid.siluX`) of the convolution `x` at $t$ (`Hybrid.Conv.apply`).
For $s < 2 G$, let $u_{t,s}$ be $\operatorname{silu}_{BC}$ of the entries $128 s, \dots, 128 s + 127$ of the convolution `bc` at $t$. Let $i_{t,s}$ be the downscaling index (`Hybrid.downscale`) of $16 \|u_{t,s}\|^2$ for even $s$, and of $\|u_{t,s}\|^2$ for odd $s$. With $\bar u_{t,s} = \operatorname{round}_{15}(S_{i_{t,s}} u_{t,s})$ (`round`), let
$$B_{t,g} = \bar u_{t, 2 g}, \quad C_{t,g} = \bar u_{t, 2 g + 1}, \quad \ell_{t,g} = \eta_{i_{t, 2 g + 1}} - 22 \cdot 2^{22}.$$
Let $\theta_{t,h} = \operatorname{logsoftplus}(\text{dt\_scale}_h \langle F_t, W^{\text{dt}}_h \rangle + \text{dt\_bias}_h)$ (`Hybrid.sigmoid`). Let $\Sigma_{-1,h}$ be the scan state with $\lambda = -2^{29}$ and all else $0$. The state $\Sigma_{t,h}$ is the next state (`Hybrid.ScanState.next`) after $\Sigma_{t-1,h}$, with

- $f = \text{state\_floor}_h$ and $w = \theta_{t,h} + \eta_{i_{t, 2 g}} + 44 \cdot 2^{22}$;
- $\delta$ the value in the scan (`Hybrid.Exp2.value`) of the decay table (`Hybrid.exp2Decay`) at $\theta_{t,h} + 16\, \text{A\_log}_h$;
- $\ell = \ell_{t,g}$.
Let $e = 4$ in the extended scan, and $e = 0$ otherwise. Fix $t$. The _scan gain_ $\Gamma_h$ is the value of the gain table at $\lfloor \lambda / 16 \rfloor + \ell_{t,g}$, with $\lambda$ of $\Sigma_{t,h}$. Let $p_{h,j}$ be $\langle C_{t,g}, B_{j,g} \rangle$ times the coefficient of $\Sigma_{j,h}$ for $\Sigma_{t,h}$.
The _gated scan_ at $t$ is the pair $(y, \Gamma)$, where
$$y_c = \operatorname{round}_{30 + e}\Big( \sum_{j \le t} p_{h,j}\, x_{j,c} + 2^e \Big\lfloor \frac{2^{41} D_h}{\Gamma_h} \Big\rfloor x_{t,c} \Big)\, z_c,$$
$$z_c = \operatorname{silu}_z(\text{gate\_scale}_c \langle F_t, W^z_c \rangle).$$ -/
def Mamba2.gatedScan (M : Mamba2) (d : ℕ) (F : Mat ℤ) :
    Vec (Vec ℤ × Vec ℤ) :=
  let n := M.heads / M.groups
  let convX := M.x.apply (64 * M.heads) d F
  let x := rows (64 * M.heads) fun c => vec F.size fun t =>
    (siluX M.high_precision).value (convX t c)
  let convBC := M.bc.apply (256 * M.groups) d F
  let u := rows F.size fun t => mat (2 * M.groups) 128 fun s k =>
    siluBC.value (convBC t (128 * s + k))
  let i := mat F.size (2 * M.groups) fun t s => downscaleIndex
    ((if s % 2 = 0 then 16 else 1) * dot 128 (u t s) (u t s))
  let BC := cube F.size (2 * M.groups) 128 fun t s k =>
    round (u t s k * downscale (i t s)) 15
  let ℓ := mat F.size M.groups fun t g =>
    downscaleLog (i t (2 * g + 1)) - 2 ^ 22 * 22
  let state := rows M.heads fun h =>    -- entry t + 1 is after position t
    scan (F.size + 1) (⟨-2 ^ 29, 0, 0, 0, 0⟩ : ScanState) fun t old =>
      let θ := logSoftplus.value
        (M.dt_scale h * dot (3 * d) (F t) (M.dt h) + M.dt_bias h)
      old.next M.extended_scan (M.state_floor h)
        (θ + (downscaleLog (i t (2 * (h / n))) + 2 ^ 22 * 44))
        (exp2Decay.valueInScan M.extended_scan (θ + 16 * M.A_log h))
        (ℓ t (h / n))
  let e := if M.extended_scan then 4 else 0
  rows F.size fun t =>
    let Γ := vec M.heads fun h =>
      exp2Gain.value ((state h (t + 1)).logDecay / 16 + ℓ t (h / n))
    let CB := mat M.groups (t + 1) fun g j =>
      dot 128 (BC t (2 * g + 1)) (BC j (2 * g))
    let p := mat M.heads (t + 1) fun h j =>
      (state h (j + 1)).coefficient (state h (t + 1)) * CB (h / n) j
    (vec (64 * M.heads) fun c =>
      round (dot (t + 1) (p (c / 64)) (x c) +
          2 ^ e * (2 ^ 41 * M.D (c / 64) / Γ (c / 64)) * x c t) (30 + e) *
        (siluZ M.high_precision).value
          (M.gate_scale c * dot (3 * d) (F t) (M.z c)), Γ)

/-! **What the gated scan approximates.** Informally, fix a head in the gated scan (`Hybrid.Mamba2.gatedScan`). Let $\Delta_t = 2^{\theta_t / 2^{22}}$, $A = 2^{\text{A\_log} / 2^{18}}$ and $\tilde D = D / 2^{19}$, and let $\tilde B_t$ and $\tilde C_t$ be the vectors $u / 2^{13}$. Before the gate, Mamba2 outputs
$$\sum_{j \le t} \Delta_j\, 2^{-A (\Delta_{j+1} + \dots + \Delta_t)} \langle \tilde C_t, \tilde B_j \rangle\, x_j + \tilde D x_t.$$
The factor of $j$ is a coefficient that depends on $j$ times a gain that depends on $t$, and these also undo the downscaling. A rescaling divides the coefficients by $2^8$ and multiplies the gain by $2^8$; a position is dropped after two rescalings. The scan returns the output divided by the gain, which the normalization that follows applies (`Hybrid.Mamba2.update`). -/

/-! **The update of a state-space block.** Take a state-space block (`Hybrid.Mamba2`) and stream rows of $d$ channels. At position $t$, let $(y, \Gamma)$ be the gated scan (`Hybrid.Mamba2.gatedScan`) of their bytes (`Hybrid.Row.bytes`), and let $n = \lfloor H / G \rfloor$.
Let $y^{(h)}$ be the entries $64 h, \dots, 64 h + 63$ of $y$. With $\operatorname{root}(a) = \lfloor \sqrt{a} \rfloor + 1$, let (`round`)
$$l_h = \operatorname{round}_{35}\big(\operatorname{root}(\|y^{(h)}\|^2 / 4^6)\, \Gamma_h\big), \quad L_g = \operatorname{root}\Big(\sum_{i < n} l_{n g + i}^2 + \text{norm\_eps}\Big).$$
With $g = \lfloor h / n \rfloor$, let $\bar y^{(h)} = \operatorname{round}_k(\phi_h\, y^{(h)})$, where

- at high precision, $\phi_h = \lfloor \lfloor 2^{63} / L_g \rfloor \Gamma_h / 2^{45} \rfloor$ and $k = 37$;
- at low precision, $\phi_h = \lfloor \lfloor 181 \cdot 2^{55} / L_g \rfloor \Gamma_h / 2^{47} \rfloor + 1$ and $k = 42$.
The _update_ at $t$ is $W^{\text{out}} \bar y \in \mathbb{Z}^d$. -/
def Mamba2.update (M : Mamba2) (d : ℕ) (X : Vec Row) : Mat ℤ :=
  let n := M.heads / M.groups
  let gated := M.gatedScan d (rows X.size fun t => (X t).bytes d)
  rows X.size fun t =>
    let (y, Γ) := gated t
    let l := vec M.heads fun h => round ((Int.sqrt
      (dot 64 (y <| 64 * h + ·) (y <| 64 * h + ·) / 4 ^ 6) + 1) * Γ h) 35
    let L := vec M.groups fun g => Int.sqrt
      (dot n (l <| n * g + ·) (l <| n * g + ·) + M.norm_eps) + 1
    let φ := vec M.heads fun h =>
      if M.high_precision then 2 ^ 63 / L (h / n) * Γ h / 2 ^ 45
      else 181 * 2 ^ 55 / L (h / n) * Γ h / 2 ^ 47 + 1
    let normed := vec (64 * M.heads) fun c =>
      round (y c * φ (c / 64)) (if M.high_precision then 37 else 42)
    vec d fun c => dot (64 * M.heads) normed (M.out c)

/-! **Blocks of int_hybrid.** A _kind_ is a state-space block (`Hybrid.Mamba2`), an attention block (`Hybrid.Attention.update`) or a mixture-of-experts block (`Hybrid.MoE`).
A _block_ consists of a kind, an integer `residual_scale` and an integer vector `eps`.
Take a block and stream rows of $d$ channels (`Hybrid.Row`). The kind gives the update $U_t$ at position $t$, stream constants (`Hybrid.NormConstants.rmsNorm`) and a number $p$:

- state space (`Hybrid.Mamba2.update`): $(45, 25, 37)$ and $p = 54$ at high precision, else $(31, 24, 29)$ and $p = 42$;
- attention: $(31, 24, 29)$ and $p = 42$;
- experts (`Hybrid.MoE.update`), on the stream row at $t$: $(33, 29, 35)$ and $p = 44$.
Let the stream row at $t$ have carry $\gamma_t$ and values $x_t$. The _output_ at $t$ is the normalization of $\text{residual\_scale} \cdot \gamma_t x_t + U_t$, with these constants and $\epsilon = 2^p \sum_{i < 8} \text{eps}_i$. The saturation bit at $t$ is set if and only if the stream row or the output at $t$ is capped. -/
inductive Kind
  | mamba2 (M : Mamba2) | attention (A : Attention) | moe (E : MoE)
structure Block where
  kind : Kind
  residual_scale : ℤ
  eps : Vec ℤ
def Block.apply (B : Block) (d : ℕ) (X : Vec Row) : Vec (Row × Bool) :=
  let (U, norm, p) : Mat ℤ × NormConstants × ℕ := match B.kind with
    | .mamba2 M => (M.update d X,
      if M.high_precision then (streamNorm 45 25 37, 54)
      else (streamNorm 31 24 29, 42))
    | .attention A => (A.update d X, streamNorm 31 24 29, 42)
    | .moe E =>
      (rows X.size fun t => E.update d (X t), streamNorm 33 29 35, 44)
  rows X.size fun t =>
    let r := norm.rmsNorm d (2 ^ p * total 8 B.eps) (vec d fun c =>
      B.residual_scale * ((X t).carry * (X t).value c) + U t c)
    (r, (X t).capped || r.capped)

/-! **Ends of int_hybrid.** The _ends_ consist of

- the number of tokens, the context and the number $d$ of channels;
- the integers `eps` of the embedding and `scale` of the head;
- integer matrices `embedding` and `head`;
- a bit for each token that says whether it is unused.
For a token $u_t$ at each position $t$, the _embedding_ at $t$ is the normalization (`Hybrid.NormConstants.rmsNorm`) of $2^{12}\, \text{embedding}_{u_t} \in \mathbb{Z}^d$, with the stream constants $(31, 24, 29)$ and $\epsilon = \text{eps}$.
The _logits_ of a stream row are the masked logits (`maskedLogits`) of its bytes (`Hybrid.Row.bytes`), with $W = \text{head}$, $\lambda = \text{scale}$, $b = 31$ and $s = 11$. -/
structure Ends where
  (vocab context d_model : ℕ)
  (eps scale : ℤ)
  (embedding head : Mat ℤ)
  unused : Vec Bool
def Ends.embed (N : Ends) (tokens : Vec ℕ) : Vec Row :=
  rows tokens.size fun t => (streamNorm 31 24 29).rmsNorm N.d_model N.eps
    (vec N.d_model fun c => 2 ^ 12 * N.embedding (tokens t) c)
def Ends.logits (N : Ends) (r : Row) : Vec ℤ :=
  maskedLogits N.vocab N.unused (3 * N.d_model) (r.bytes N.d_model)
    N.head N.scale 31 11

/-! **Written forms of int_hybrid.** Fields that the text doesn't name have the listed values. Linear maps, coded linear maps and normalizations are written with the given numbers and number formats (`format`). The field `ref_row_norm` holds a norm bound $B$, whose ratio the bounds give (`Hybrid.ShortRows`).
A state-space block (`Hybrid.Mamba2`) writes $H$, $G$, its precision, `norm_eps` and its scan, and the arrays (`array`) `dt_scale`, `gate_scale` and `state_floor` with $H$, $64 H$ and $H$ entries.
An attention block (`Hybrid.Attention.update`) writes $H$, $K$ and its softmax: the word `exp` if it is plain, else `blockwise` with its four numbers.
A mixture-of-experts block (`Hybrid.MoE`) writes its five sizes, one of two formats of `up` by its number of bytes, the arrays `router_scale` and `gain` with an entry for each expert, and `out_scale` with a given number $d$ of entries.
A block (`Hybrid.Block.apply`) is written as `Mamba2`, `Attention` or `MoE` with the fields of its kind, where $d$ is the length of `out_scale`. Then come `residual_scale` and `norm`, with eight entries of `eps`.
The ends (`Hybrid.Ends`) write their sizes, the used tokens (`usedTokens`), and embedding and head (`embeddingAndHead`) with `eps`, the input `codes` and `scale`. -/
def linearText (n : ℕ) (B : ℤ) : Value :=
  .node "Linear"
    [("weights", format "bytes" n), ("ref_row_norm", .int B)]
def codedLinearText (b n : ℕ) (B : ℤ) : Value :=
  .node "CodedLinear" [("input", format "uint" b), ("bytes", .int n),
    ("weights", format "bytes" 1), ("ref_row_norm", .int B)]
def rmsNormText (v : Value) : Value :=
  .node "RMSNorm" [("out", format "uint" 14),
    ("overflow", .word "clamp_high_bits"), ("eps", v)]
def Mamba2.fields (M : Mamba2) : List (String × Value) :=
  [("heads", .int M.heads), ("groups", .int M.groups), ("head_dim", .int 64),
    ("state", .int 128), ("conv", .int 4),
    ("precision", .word (if M.high_precision then "high" else "low")),
    ("in_proj", codedLinearText 12 3 3680),
    ("out_high", linearText 3 9955842), ("out_low", linearText 2 262144),
    ("act", .word "silu_tables"), ("dt_scale", array M.heads M.dt_scale),
    ("gate_scale", array (64 * M.heads) M.gate_scale),
    ("state_floor", array M.heads M.state_floor),
    ("norm_eps", .int M.norm_eps),
    ("scan", .word (if M.extended_scan then "extended" else "standard"))]
def Attention.fields (A : Attention) : List (String × Value) :=
  [("heads", .int A.heads), ("kv_heads", .int A.kv_heads),
    ("head_dim", .int 128), ("q", codedLinearText 12 3 3680),
    ("kv", linearText 2 2105344),
    ("qkv_out", .list [format "int" 12, format "int" 13, format "int" 15]),
    ("out", linearText 2 262144), ("pos", .word "none"),
    ("mask", .word "causal"),
    ("softmax", A.softmax.elim (.word "exp") fun B => .node "blockwise"
      [("curve", .word "exp"), ("chunk", .int B.chunk),
        ("block", .int B.block), ("own_chunk", .word "whole"),
        ("rescale_bits", .int B.rescale_bits), ("guard_bits", .int B.guard_bits)])]
def MoE.fields (E : MoE) (d : ℕ) : List (String × Value) :=
  [("experts", .int E.experts), ("top_k", .int E.top_k),
    ("router", .word "sigmoid"), ("router_proj", linearText 2 260800),
    ("router_scale", array E.experts E.router_scale),
    ("selection_bias", .word "true"), ("normalize", .word "chosen"),
    ("weight", .word "on_output"), ("gain", array E.experts E.gain),
    ("latent", .int E.latent), ("latent_in", linearText 2 23000),
    ("latent_out", linearText 2 131072),
    ("expert", .node "MLP" [("hidden", .int E.hidden), ("act", .word "relu2_routed"),
      ("up", if E.three_bytes then codedLinearText 11 3 845
        else codedLinearText 11 2 979),
      ("neuron_scale", .secret),
      ("down", .node "PackedLinear"
        [("weights", format "bytes" 1), ("ref_row_norm", .int 4100)]),
      ("out_scale", .word "none")]),
    ("shared", .node "MLP" [("hidden", .int E.shared_hidden),
      ("act", .word "relu2_shared"), ("up", codedLinearText 12 3 3680),
      ("neuron_scale", .word "none"), ("down", linearText 2 196608),
      ("out_scale", array d E.out_scale)])]
def Block.written (B : Block) : Value :=
  let last := [("residual_scale", .int B.residual_scale),
    ("norm", rmsNormText (array 8 B.eps))]
  match B.kind with
  | .mamba2 M => .node "Mamba2" (M.fields ++ last)
  | .attention A => .node "Attention" (A.fields ++ last)
  | .moe E => .node "MoE" (E.fields E.out_scale.size ++ last)
def Ends.fields (N : Ends) : List (String × Value) :=
  ("vocab", .int N.vocab) :: ("used_tokens", usedTokens N.vocab N.unused) ::
  ("d_model", .int N.d_model) :: ("context", .int N.context) ::
  embeddingAndHead (rmsNormText (.int N.eps)) "codes" N.scale

/-! **The scheme int_hybrid.** The quantization scheme (`Scheme`) `int_hybrid` has these ends (`Hybrid.Ends`) and blocks (`Hybrid.Block.apply`). Streams and inputs are stream rows (`Hybrid.Row`). Sizes are those of the ends.
Embedding, blocks and logits use the ends' number of channels. The normalization ahead of a block and the final one are the identity, and the final one sets no saturation bit. The activations are the values of a stream row, and the unused tokens are those of the ends.
Ends and blocks have these written forms (`Hybrid.Ends.fields`). Blocks give no fields of the model. -/
def scheme : Scheme where
  numerics := .hybrid
  Ends := Ends
  Block := Block
  Stream := Row
  Input := Row
  vocab := (·.vocab)
  context := (·.context)
  d_model := (·.d_model)
  embed := Ends.embed
  norm _ _ X := X
  apply N B := B.apply N.d_model
  finalNorm _ _ X :=
    let saturated := false
    vec X.size fun t => (X t, saturated)
  logits := Ends.logits
  activation r := vec r.value.size fun c => r.value c
  unused N := N.unused
  endFields := Ends.fields
  written := Block.written
  modelFields _ := []

end KL.Eval.Hybrid
