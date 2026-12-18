-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16Mixed.lean: Mamba2 and latent mixtures in bf16, with their written forms. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). Cf. Hugging Face transformers (Copyright 2024 The HuggingFace Inc. team; Copyright (c) 2025, NVIDIA CORPORATION; Apache-2.0) for a part. -/
import KL.EvalBf16Blocks
import KL.EvalShared
import KL.EvalBf16MixedScalars

namespace KL.Eval.Bf16
open Finset
open Dsl (Value)

/-! **Convolution layers.** For sizes $n$ and $d$, a _convolution_ has, for each group $g$, a matrix $W_g$ of size $n \times d$, and a kernel (`taps`) $\eta_{gi0}, \dots, \eta_{gi3}$ and a number $\text{bias}_{gi}$ for each $i < n$.
Take inputs with normalized vectors $y_t$ (`Bf16.RMSNorm`). Entry $i$ of the output for position $t$ and group $g$ is $\operatorname{silu}(a + \text{bias}_{gi})$ (`Bf16.silu`), where $a$ is the causal convolution (`causalConv`) at $t$ of the numbers $(W_g\, y_j)_i$ (`Bf16.linear`) with the kernel $\eta_{gi}$. -/
structure Conv where
  (proj taps : Cube ℚ)
  bias : Mat ℚ
def Conv.apply (C : Conv) (groups n d : ℕ) (X : Vec Input) : Cube ℚ :=
  let w := rows X.size fun t => vec groups fun g =>
    linear n d (C.proj g) (X t).normed
  rows X.size fun t => mat groups n fun g i =>
    silu (causalConv (C.taps g i) (w · g i) t + C.bias g i)

/-! **Mamba2.** A `Mamba2` has $H$ heads in $G$ groups, and a normalization (`Bf16.RMSNorm`). A group has $\lfloor H / G \rfloor$ heads of $64$ channels each, so $S = 64 \lfloor H / G \rfloor$ channels. The weights are
- three convolutions (`Bf16.Conv`), named `x`, `B` and `C`;
- a matrix $W^z_g$ of size $S \times d$ for each group $g$, and a vector $W^{\text{out}}_{cg}$ with $S$ entries for each $c < d$ and $g$;
- a vector $W^{\text{step}}$ with $d$ entries and three numbers $\text{step\_bias}$, $\text{rate}$ and $\text{skip}$ for each head of each group. -/
structure Mamba2 where
  (heads groups : ℕ)
  norm : RMSNorm
  (x B C : Conv)
  (z step out : Cube ℚ)
  (step_bias rate skip : Mat ℚ)

/-! **Logarithmic steps.** Take a `Mamba2` (`Bf16.Mamba2`) and inputs with normalized vectors $y_t$ (`Bf16.RMSNorm`). The _logarithmic step_ of a head at position $t$ is (`Bf16.logSoftplus`)
$$l_t = \operatorname{logstep}\big((\langle y_t, W^{\text{step}} \rangle + \text{step\_bias}) \cdot 12102203 / 2^{23}\big).$$
Informally, the last factor approximates $\log_2 e$. -/
def Mamba2.logSteps (M : Mamba2) (d : ℕ) (X : Vec Input) : Cube ℤ :=
  rows X.size fun t => mat M.groups (M.heads / M.groups) fun g h =>
    logSoftplus ((dotQ d (X t).normed (M.step g h) + M.step_bias g h) *
      12102203 / 2 ^ 23)

/-! **Cumulative decay.** Given integers $l_t$ for a head of a `Mamba2` (`Bf16.Mamba2`), its _cumulative decay_ is a pair of integers $(R_t, J_t)$ for each position, with $R_0 = J_0 = 0$. Let $N = R_t + \operatorname{decay}(l_{t + 1} + \lfloor 2^{20}\, \text{rate} \rfloor)$ (`Bf16.decayStep`). Then $R_{t + 1} = N \bmod 2^{51}$ and $J_{t + 1} = J_t + \lfloor N / 2^{51} \rfloor$. Informally, $\text{rate}$ is a binary logarithm, and the state has shrunk by the factor $2^{8 J_t + R_t / 2^{48}}$. -/
def Mamba2.cumulativeDecay (M : Mamba2) (l : Cube ℤ) : Cube (ℤ × ℤ) :=
  mat M.groups (M.heads / M.groups) fun g h =>
    scan l.size (0, 0) fun t (R, J) =>
      let N := R + decayStep (l (t + 1) g h + ⌊M.rate g h * 2 ^ 20⌋)
      (N % 2 ^ 51, J + N / 2 ^ 51)

/-! **The output of Mamba2.** Take a `Mamba2` (`Bf16.Mamba2`) and inputs with normalized vectors $y_t$. Each head has logarithmic steps $l_t$ (`Bf16.Mamba2.logSteps`) and their cumulative decay $(R_t, J_t)$ (`Bf16.Mamba2.cumulativeDecay`). Let $r_t = \lfloor R_t / 2^{28} \rfloor$ and $w_t = l_t + r_t$. Channel $i$ of a group takes the numbers of the group's head $\lfloor i / 64 \rfloor$.
Fix a group $g$. Let $a_t$, with $S$ entries, be the output of the convolution `x` (`Bf16.Conv`), and let $\tilde x_{ti} = \operatorname{bf}(a_{ti}\, P^+_{13}(w_t) / 2^{13})$ (`Bf16.roundTo`, `Bf16.exp2Bits18`). Let $B_t$ and $C_t$ be the block quantizations (`Bf16.blockQuantize`) of the outputs, with $128$ entries, of the convolutions `B` and `C`.
Fix a position $t$. For each head and $j \le t$, let $p_j = 2^{\lfloor w_j / 2^{20} \rfloor - 8 (J_t - J_j)} \langle C_t, B_j \rangle$ if $J_t - J_j < 3$, and $p_j = 0$ otherwise. Let
$$s_i = \frac{P^-_{12}(r_t)}{2^{12 + \lfloor r_t / 2^{20} \rfloor}} \sum_{j \le t} p_j\, \tilde x_{ji} + \text{skip} \cdot \frac{P^-_{14}(w_t)}{2^{14}}\, \tilde x_{ti}.$$
Apply the normalization of the `Mamba2` (`Bf16.RMSNorm`), with $S$ in place of $d$, to the vector of the $S$ numbers $\operatorname{bf}_{29}\big(\operatorname{silu}((W^z_g y_t)_i)\, s_i\big)$ (`Bf16.roundGate`, `Bf16.silu`, `Bf16.linear`), where entry $i$ takes the gain of index $g S + i$. Let $u_g$ be the normalized vector.
Entry $c < d$ of the output at $t$ is $\sum_{g < G} \langle u_g, W^{\text{out}}_{cg} \rangle$. -/
def Mamba2.apply (M : Mamba2) (d : ℕ) (X : Vec Input) : Mat ℚ :=
  let perGroup := M.heads / M.groups
  let S := perGroup * 64
  let l := M.logSteps d X
  let decay := M.cumulativeDecay l
  let r (t g h : ℕ) : ℤ := let (R, _) := decay g h t; R / 2 ^ 28
  let J (t g h : ℕ) : ℤ := let (_, J) := decay g h t; J
  let w := cube X.size M.groups perGroup fun t g h => l t g h + r t g h
  let a := M.x.apply M.groups S d X
  let x := rows X.size fun t => mat M.groups S fun g i => roundBf16
    (a t g i * (hornerFraction exp2Bits13 (w t g (i / 64)) / 2 ^ 13))
  let quantized (conv : Conv) :=
    let output := conv.apply M.groups 128 d X
    rows X.size fun t => vec M.groups fun g => blockQuantize (output t g)
  let B := quantized M.B
  let C := quantized M.C
  rows X.size fun t =>
    let u := vec M.groups fun g =>
      let CB := vec (t + 1) fun j => dotQ 128 (C t g) (B j g)
      let p := mat perGroup (t + 1) fun h j =>
        let ΔJ := J t g h - J j g h
        if ΔJ < 3 then 2 ^ (w j g h / 2 ^ 20 - 8 * ΔJ) * CB j else 0
      let s := vec S fun i =>
        let h := i / 64
        hornerFraction exp2NegBits12 (r t g h) *
          2 ^ (-12 - r t g h / 2 ^ 20) * dotQ (t + 1) (p h) (x · g i) +
        M.skip g h * hornerFraction exp2NegBits14 (w t g h) / 2 ^ 14 * x t g i
      let z := linear S d (M.z g) (X t).normed
      let gain := vec S fun i => M.norm.gain (g * S + i)
      (RMSNorm.apply { M.norm with gain } S
        (vec S fun i => roundGate (silu (z i) * s i))).normed
    vec d fun c => total M.groups fun g => dotQ S (u g) (M.out c g)

/-! **Latent mixtures.** A _latent mixture_ is the other form of `MoE`. It has the seven listed natural numbers, and its weights are
- a _selection bias_ $\beta_e$ for each $e < \text{experts}$, and vectors $\lambda'$ (latent) and $\lambda''$ (shared) of $d$ input gains;
- matrices $W^{\text{router}}$ of size $\text{experts} \times d$, $W^{\text{in}}$ of size $\text{latent} \times d$, and $W^{\text{out}}$ of the transposed size;
- matrices $W^{\text{up}}$ of size $\text{shared\_hidden} \times d$ and, for each $e$, $W^{\text{up}}_e$ of size $\text{hidden} \times \text{latent}$, and $W^{\text{down}}$ and $W^{\text{down}}_e$ of the transposed sizes. -/
structure LatentMoE where
  (experts top_k latent hidden shared_hidden gain shared_gain : ℕ)
  (selection_bias latent_input_gain shared_input_gain : Vec ℚ)
  (router latent_in latent_out shared_up shared_down : Mat ℚ)
  (up down : Cube ℚ)

/-! **The output of a latent mixture.** Take a latent mixture (`Bf16.LatentMoE`) and an input $(x, \rho, y)$ (`Bf16.RMSNorm`). Let $s_e = \operatorname{sigmoid\_lut}((W^{\text{router}} y)_e)$ (`Bf16.linear`, `Bf16.sigmoidLut`). Order the experts by decreasing $s_e + \beta_e$, and by index on ties. The set $T$ consists of the experts with fewer than $\text{top\_k}$ predecessors. Let (`Bf16.roundTo`)
$$\nu = \Big\lfloor 2^{24} \Big/ \Big(\sum_{e \in T} s_e + 2^{-66}\Big) \Big\rfloor \Big/ 2^{24}, \qquad w_e = \operatorname{bf}(\text{gain} \cdot 2^{-64}\, \nu\, s_e).$$
Let $y'_c = x_c\, \rho\, \lambda'_c$ and $y''_c = x_c\, \rho\, \lambda''_c$, and let $\operatorname{bf}$ and $\operatorname{relu2}$ (`Bf16.relu2`) act on each entry. Let $u = \operatorname{bf}(W^{\text{in}} y')$ and $v_e = W^{\text{down}}_e \operatorname{relu2}(W^{\text{up}}_e u)$. The output is
$$W^{\text{out}} \operatorname{bf}\Big(\sum_{e \in T} w_e v_e\Big) + \text{shared\_gain} \cdot 2^{-64}\, W^{\text{down}} \operatorname{relu2}(W^{\text{up}} y'').$$ -/
def LatentMoE.apply (E : LatentMoE) (d : ℕ) (X : Input) : Vec ℚ :=
  let logit := linear E.experts d E.router X.normed
  let s := vec E.experts fun e => sigmoidLut (logit e)
  let rank := vec E.experts fun e => s e + E.selection_bias e
  let T := (range E.experts).filter fun e => #{e' ∈ range E.experts |
    rank e < rank e' ∨ rank e' = rank e ∧ e' < e} < E.top_k
  let ν : ℚ := ⌊2 ^ 24 / (∑ e ∈ T, s e + 1 / 2 ^ 66)⌋ / 2 ^ 24
  let w := vec E.experts fun e => roundBf16 (E.gain / 2 ^ 64 * ν * s e)
  let withGain (g : Vec ℚ) := vec d fun c => X.x c * X.invRms * g c
  let act (n : ℕ) (a : Vec ℚ) := vec n fun i => relu2 (a i)
  let projected := linear E.latent d E.latent_in (withGain E.latent_input_gain)
  let u := vec E.latent fun i => roundBf16 (projected i)
  let v := lazy E.experts fun e => linear E.latent E.hidden (E.down e)
    (act E.hidden (linear E.hidden E.latent (E.up e) u))
  let routed := linear d E.latent E.latent_out
    (vec E.latent fun i => roundBf16 (∑ e ∈ T, w e * v e i))
  let shared := linear d E.shared_hidden E.shared_down (act E.shared_hidden
    (linear E.shared_hidden d E.shared_up (withGain E.shared_input_gain)))
  vec d fun c => routed c + E.shared_gain / 2 ^ 64 * shared c

/-! **Written forms of Mamba2 and latent mixtures.** A `Mamba2` (`Bf16.Mamba2`) and a latent mixture (`Bf16.LatentMoE`) are written without their weights, and with the listed words and the constants of their rules:
- `head_dim`, `state` and `conv`, which are the $64$ channels of a head, the $128$ entries of the outputs of `B` and `C`, and the $4$ entries of a kernel (`Bf16.Conv`);
- `bc_bits` of the block quantization (`Bf16.blockQuantize`), `dt_clamp` of $\operatorname{logstep}$ (`Bf16.logSoftplus`) and `gate_grid_bits` of $\operatorname{bf}_{29}$ (`Bf16.roundGate`);
- `decay_cutoff` $= 8 \cdot 3$, from the condition $J_t - J_j < 3$ (`Bf16.Mamba2.apply`);
- `min_step_bits` and `clamp_bits` of $\operatorname{relu2}$ (`Bf16.relu2`);
- `normalize = chosen`, for the factor $\nu$ (`Bf16.LatentMoE.apply`). -/
def Mamba2.written (M : Mamba2) : Value :=
  .node "Mamba2" [("heads", .int M.heads), ("groups", .int M.groups),
    ("head_dim", .int 64), ("state", .int 128), ("conv", .int 4),
    ("bc_bits", .int 14), ("dt_clamp", .list [.int (-40), .int 32768]),
    ("decay_cutoff", .int 24), ("gate_grid_bits", .int 29),
    ("norm", M.norm.written)]
def writtenRelu2MLP (hidden : ℕ) : Value :=
  .node "MLP" [("hidden", .int hidden),
    ("act", .node "relu2"
      [("min_step_bits", .int 20), ("clamp_bits", .int 15)]),
    ("gated", .word "false")]
def LatentMoE.written (E : LatentMoE) : Value :=
  .node "MoE" [("experts", .int E.experts), ("top_k", .int E.top_k),
    ("router", .word "sigmoid_lut"), ("selection_bias", .word "true"),
    ("normalize", .word "chosen"), ("weight", .word "on_output"),
    ("latent", .int E.latent), ("gain", .int E.gain),
    ("shared_gain", .int E.shared_gain), ("input_gains", .word "separate"),
    ("expert", writtenRelu2MLP E.hidden),
    ("shared", writtenRelu2MLP E.shared_hidden)]

end KL.Eval.Bf16
