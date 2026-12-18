-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsGeneral.lean: the bounds on a network in int_general. -/
import KL.EvalGeneral
import KL.EvalBoundsLines
import KL.EvalBoundsKit

namespace KL.Eval.General
open Finset

/-! **Bounds of an RMSNorm with a residual gain.** An RMSNorm (`General.RMSNorm`) is _in bounds_ for $(e, k, \ell) \in \mathbb{Z} \times \mathbb{N} \times \mathbb{Z}$ if $\epsilon \in \mathrm{uint}(90)$ (`IsUnsigned`), $L_0 \in \mathrm{uint}(34)$, $e^2 \le \epsilon$, it has a residual gain $g \in \mathrm{uint}(44)$, and some $L_1 \in \mathrm{uint}(k)$ satisfies
$$\ell^2 + \epsilon < L_1^2, \qquad L_0 \le L_1, \qquad g L_1 < 2^{32} (2^{50} - 1).$$ -/
def RMSNorm.InBounds (N : RMSNorm) (e : ℤ) (k : ℕ) (ℓ : ℤ) : Prop :=
  IsUnsigned 90 N.eps ∧ IsUnsigned 34 N.min_rms ∧ e ^ 2 ≤ N.eps ∧
  ∃ g, N.residual_gain = some g ∧ IsUnsigned 44 g ∧
  ∃ L₁, IsUnsigned k L₁ ∧
    ℓ ^ 2 + N.eps < L₁ ^ 2 ∧ N.min_rms ≤ L₁ ∧ g * L₁ < 2 ^ 32 * (2 ^ 50 - 1)

/-! **Bounds of head scales and output scales.** Integers $\epsilon$ and $T$ (`General.normFactor`) _have factors at most_ $F$ if $\epsilon \in \mathrm{uint}(90)$ (`IsUnsigned`), $T \in \mathrm{uint}(60)$, and some $r \in \mathrm{uint}(46)$ satisfies $r^2 \le \epsilon$ and $T < (F + 1)(r + 1)$.

A head scale (`General.HeadScale`) for $H$ heads, or an output scale (`General.OutScale`) for $b$ bits and sizes $d \times n$, is _at most_ $F$ if one of the following holds.

- It is `Scale` with $0 \le \mathtt{by} \le F$.
- It is `HeadNorm`, its $\epsilon$ and $T$ have factors at most $F$, and the $H \times 128$ entries of `weight` lie in $\mathrm{uint}(22)$ and the $H \times H$ entries of `norm_groups` in $\mathrm{uint}(1)$.
- It is `OutNorm`, its $\epsilon$ and $T$ have factors at most $F$, and the $d \times n$ entries of `stats` lie in $\mathrm{int}(b)$ (`IsSigned`). -/
def FactorAtMost (eps target F : ℤ) : Prop :=
  IsUnsigned 90 eps ∧ IsUnsigned 60 target ∧
    ∃ r, IsUnsigned 46 r ∧ r ^ 2 ≤ eps ∧ target < (F + 1) * (r + 1)
def HeadScale.AtMost (heads : ℕ) (F : ℤ) : HeadScale → Prop
  | Scale k => 0 ≤ k ∧ k ≤ F
  | HeadNorm eps target weight shared => FactorAtMost eps target F ∧
    ∀ h < heads, (∀ e < 128, IsUnsigned 22 (weight h e)) ∧
      ∀ g < heads, IsUnsigned 1 (shared h g)
def OutScale.AtMost (bits d n : ℕ) (F : ℤ) : OutScale → Prop
  | Scale k => 0 ≤ k ∧ k ≤ F
  | OutNorm eps target stats _ => FactorAtMost eps target F ∧
    ∀ c < d, ∀ i < n, IsSigned bits (stats c i)

/-! **Short rows and short vectors.** A $d \times n$ matrix $W$ has _rows of length at most_ $\ell$ if $\sum_{i < n} W_{ci}^2 \le \ell^2$ for all $c < d$.

Let the gauge $G$ have $b$ rows. A vector $u$ is _short_ for $(G, d, K)$ if its first $b d$ entries lie in $\mathrm{int}(8)$ (`IsSigned`) and its inner product with itself under $G$ on $d$ channels (`gaugedInner`) is at most $K$. -/
def ShortRows (d n : ℕ) (W : ℕ → ℕ → ℤ) (ℓ : ℤ) : Prop :=
  ∀ c < d, ∑ i ∈ range n, W c i ^ 2 ≤ ℓ ^ 2
def ShortCodedRow (G : List (List ℤ)) (d : ℕ) (K : ℤ) (u : ℕ → ℤ) : Prop :=
  (∀ j < G.length, ∀ c < d, IsSigned 8 (u (d * j + c))) ∧
    gaugedInner G d u u ≤ K

/-! **Bounds of a head of queries or keys.** Let head $h$ have a head scale (`General.HeadScale`), weight vectors $W_e$ and integers $S_e$ for $e < 128$, and scales $a_i$ for $i < 64$. It is _in bounds_ for $d$ channels and integers $(F, \theta, B, \tau, \ell)$ if the following holds.
We have $\ell \in \mathrm{uint}(22)$ (`IsUnsigned`), and there are $M \in \mathrm{uint}(44)$ and $r \in \mathrm{uint}(40)$ such that $a_i \in \mathrm{uint}(16)$ and $1449\, a_i M \tau \le 32637 \cdot 2^{41}$ for all $i$, such that $r \tau < 2^{23} (\ell - 10)$, and such that at least one of two cases holds.
First case: the head scale is `HeadNorm` with target $T$, the zero matrix has the certified radius $r$ (`HasRadius`), and for all $j < 2$ and $i < 64$ some $w \in \mathrm{uint}(19)$ satisfies
$$w^2 \le 2^{16}\, \mathtt{norm\_groups}_{hh}\, \mathtt{weight}_{h, 64 j + i}, \qquad 256\, T \le M w, \qquad a_i T \le r w.$$
Second case, for any head scale: if some $a_i$ is not $0$, then $F \le 256$ and $256 B \le M$; and the following matrix has the certified radius $r$. With $e = 64 j + i$ and $e' = 64 j' + i'$, its entry at $(j, i)$, $(j', i')$ is
$$a_i a_{i'} \big(\theta \langle W_e, W_{e'} \rangle_G + S_e S_{e'}\big),$$
where the inner product (`gaugedInner`) is taken on $d$ channels under the gauge $G$ of the three-byte code (`gaugeOfThree`). -/
def HeadInBounds (d h : ℕ) (norm : HeadScale) (W : ℕ → ℕ → ℤ) (S a : ℕ → ℤ)
    (F θ B τ ℓ : ℤ) : Prop :=
  IsUnsigned 22 ℓ ∧ ∃ M r, IsUnsigned 44 M ∧ IsUnsigned 40 r ∧
  (∀ i < 64, IsUnsigned 16 (a i) ∧ 1449 * a i * M * τ ≤ 32637 * 2 ^ 41) ∧
  r * τ < 2 ^ 23 * (ℓ - 10) ∧
  ((∃ eps T weight shared, norm = .HeadNorm eps T weight shared ∧
    HasRadius (fun _ _ => 0) r ∧ ∀ j < 2, ∀ i < 64, ∃ w,
      IsUnsigned 19 w ∧
      w ^ 2 ≤ 2 ^ 16 * shared h h * weight h (64 * j + i) ∧
      256 * T ≤ M * w ∧ a i * T ≤ r * w) ∨
  (∀ i < 64, a i ≠ 0 → F ≤ 256 ∧ 256 * B ≤ M) ∧
    HasRadius (fun (j, i) (j', i') =>
      let e := 64 * j + i
      let e' := 64 * j' + i'
      a i * a i' *
        (θ * gaugedInner gaugeOfThree d (W e) (W e') + S e * S e')) r)

/-! **Bounds of a RoPE.** A RoPE (`General.RoPE`) is _in bounds_ for $m$ positions if each rotation with its amplitude is (`RotationFits`). It has _modulus at most_ $\tau$ on $m$ positions if $\cos^2 + \sin^2 \le \tau^2$ for the pairs at all positions $t < m$ of all its tables. -/
def RoPE.InBounds (R : RoPE) (m : ℕ) : Prop :=
  ∀ p < 2, ∀ i < 64,
    RotationFits m (R.rotation p i 0, R.rotation p i 1) (R.amplitude p i)
def RoPE.ModulusAtMost (R : RoPE) (m : ℕ) (τ : ℤ) : Prop :=
  ∀ p < 2, ∀ i < 64, ∀ t < m,
    let (cos, sin) := R.table m p i t
    cos ^ 2 + sin ^ 2 ≤ τ ^ 2

/-! **Bounds of an attention block.** An attention block with $H$ heads (`General.Attention`) is _in bounds_ for $d$ channels, $m$ positions and integers $(\omega, \eta, \ell_{\mathrm{res}}, B_{\mathrm{par}})$ if the following holds. Let $Z = (\eta + 13826)^2 + 9770\, d$ and $n = 128 H$.
If there is a window, its length $w$ satisfies $1024 \le w < m$.
There are integers $K, \theta, B_{\mathrm{proj}}, B_{\mathrm{mix}}, \tau, F_q, F_k, F_o, \nu, \ell_{\mathrm{out}}$, and $\ell_q(h), \ell_k(h)$ for each $h \in \mathbb{N}$, with the properties below. The listed ones are unsigned with the listed numbers of bits (`IsUnsigned`).
With the constant $S_{\max}$ (`maxSum`),
$$K Z \le (1024\, S_{\max})^2, \qquad Z + 2^{23} \le 2^{20} \theta, \qquad K (Z + 2^{23}) \le 2^{20} B_{\mathrm{proj}}^2,$$
and $2^{22} \le B_{\mathrm{proj}} \le 8257120$. All vectors of `q`, `k` and `v` are short (`General.ShortRows`) for the gauge of the three-byte code (`gaugeOfThree`), $d$ and $K$. The entries of `first_k` and `first_v` lie in $\mathrm{int}(23)$ (`IsSigned`).
The head scales `q_norm` and `k_norm` are at most $F_q$ and $F_k$ for $H$ heads (`General.HeadScale.AtMost`). The RoPE has modulus at most $\tau$ on $m$ positions (`General.RoPE.InBounds`); without one, $1 \le \tau$. Each head $h$ is in bounds for $d$ twice (`General.HeadInBounds`): with `q_norm`, `q`, $0$ and `q_scale` for $(F_q, \theta, B_{\mathrm{proj}}, \tau, \ell_q(h))$, and with `k_norm`, `k`, `first_k` and `k_scale` for $(F_k, \theta, B_{\mathrm{proj}}, \tau, \ell_k(h))$.
For each head $h$, let $h' = h - (h \bmod 2)$, and let $b_{hz}$ and $a_h$ be its entries of `pair_mixing` and `pv_scale`. They lie in $\mathrm{uint}(22)$ and $\mathrm{uint}(44)$. With $\delta = 11456042155$ if there is a window and $\delta = 0$ otherwise, and with the function exp (`General.exp`),
$$\sum_{z < 2} b_{hz}\, \ell_q(h' + z)\, \ell_k(h' + z) + \delta \le 2^{34} - 256,$$
$$\mathtt{min\_reciprocal} \cdot m \cdot \mathtt{exp}(0) \le a_h < 2^{\max(\mathtt{pv\_shift} - 14,\, 0)} B_{\mathrm{mix}} - 4136960\, m.$$
We have $n \le \nu^2$. The $d \times n$ matrix `out` has entries in $\mathrm{int}(10)$ and rows of length at most $\ell_{\mathrm{out}}$, and `out_norm` is at most $F_o$ for $10$ bits and these sizes. If it is `OutNorm`, it has a number $u \in \mathrm{uint}(22)$ as `parallel`, and `stats` has rows of length at most some $\ell_{\mathrm{stats}} \in \mathrm{uint}(16)$ with $u\, \ell_{\mathrm{stats}}\, \nu B_{\mathrm{mix}} \le B_{\mathrm{par}}$.
We have
$$2^{24} (221184 + \omega) + \omega F_o \ell_{\mathrm{out}}\, \nu B_{\mathrm{mix}} \le \ell_{\mathrm{res}} \le 140185576636287.$$
The RMSNorm (`General.RMSNorm`) has no residual gain, $\epsilon \in \mathrm{uint}(90)$, $15360^2 \le \epsilon$ and $L_0 \in \mathrm{uint}(34)$. -/
def Attention.InBounds (A : Attention) (d m : ℕ)
    (ω η ℓres Bpar : ℤ) : Prop :=
  let Z := (η + 13826) ^ 2 + 9770 * d
  let n := A.heads * 128
  (∀ w ∈ A.mask, 1024 ≤ w ∧ w < m) ∧
  ∃ K θ Bproj Bmix τ Fq Fk Fo ν ℓout, ∃ ℓq ℓk : ℕ → ℤ,
  (∀ x ∈ [(K, 44), (θ, 16), (Bmix, 15), (τ, 14), (Fq, 20), (Fk, 20),
    (Fo, 20), (ν, 8), (ℓout, 16)],
    let (value, bits) := x; IsUnsigned bits value) ∧
  (K * Z ≤ (1024 * maxSum) ^ 2 ∧ Z + 2 ^ 23 ≤ 2 ^ 20 * θ ∧
    K * (Z + 2 ^ 23) ≤ 2 ^ 20 * Bproj ^ 2 ∧ 2 ^ 22 ≤ Bproj ∧ Bproj ≤ 8257120) ∧
  (∀ h < A.heads, ∀ e < 128,
    (∀ W ∈ [A.q, A.k, A.v], ShortCodedRow gaugeOfThree d K (W h e)) ∧
    IsSigned 23 (A.first_k h e) ∧ IsSigned 23 (A.first_v h e)) ∧
  (A.q_norm.AtMost A.heads Fq ∧ A.k_norm.AtMost A.heads Fk ∧
    A.pos.elim (1 ≤ τ) (·.ModulusAtMost m τ)) ∧
  (∀ h < A.heads,
    HeadInBounds d h A.q_norm (A.q h ·) 0 (A.q_scale h) Fq θ Bproj τ (ℓq h) ∧
    HeadInBounds d h A.k_norm (A.k h ·) (A.first_k h) (A.k_scale h)
      Fk θ Bproj τ (ℓk h) ∧
    (∀ z < 2, IsUnsigned 22 (A.pair_mixing h z)) ∧
    ∑ z ∈ range 2, A.pair_mixing h z *
        (ℓq (h - h % 2 + z) * ℓk (h - h % 2 + z)) +
      (if A.mask = none then 0 else 11456042155) ≤ 2 ^ 34 - 256 ∧
    IsUnsigned 44 (A.pv_scale h) ∧
    A.min_reciprocal * m * exp 0 ≤ A.pv_scale h ∧
    A.pv_scale h + 4136960 * m < 2 ^ (A.pv_shift - 14) * Bmix) ∧
  (n ≤ ν ^ 2 ∧ (∀ c < d, ∀ i < n, IsSigned 10 (A.out c i)) ∧
    ShortRows d n (A.out ·) ℓout ∧ A.out_norm.AtMost 10 d n Fo ∧
    ∀ eps T stats parallel, A.out_norm = .OutNorm eps T stats parallel →
      ∃ u ℓstats, parallel = some u ∧ IsUnsigned 22 u ∧ IsUnsigned 16 ℓstats ∧
        ShortRows d n (stats ·) ℓstats ∧ u * ℓstats * (ν * Bmix) ≤ Bpar) ∧
  2 ^ 24 * (221184 + ω) + ω * Fo * ℓout * (ν * Bmix) ≤ ℓres ∧
  ℓres ≤ 140185576636287 ∧ A.norm.residual_gain = none ∧
  IsUnsigned 90 A.norm.eps ∧ 15360 ^ 2 ≤ A.norm.eps ∧
  IsUnsigned 34 A.norm.min_rms

/-! **Bounds of a tile.** A tile (`General.neurons`) is _in bounds_ for $B$ if $B \in \mathrm{uint}(24)$ (`IsUnsigned`), and its coefficients and gate scale are in bounds (`ActivationFits`) for some $M$ with $M S_{\max} < 2^{22} B$ (`maxSum`). -/
def TileInBounds (act : Mat ℤ) (gate_scale B : ℤ) : Prop :=
  IsUnsigned 24 B ∧ ∃ M,
    ActivationFits (act ·) gate_scale M ∧ M * maxSum < 2 ^ 22 * B

/-! **Bounds of a router.** A router (`General.Router`) is _in bounds_ for $d$ channels, $n$ experts and integers $B_r$ if the following holds. Let $\mu_r(\sigma, \pi) = \rho_{0r} + \rho_{1r} \sigma + \rho_{2r} \pi$.
We have $\mathtt{logit\_offset} \le 2^{41}$. For each $e < n$, the first $d$ entries of row $e$ of `proj` lie in $\mathrm{int}(16)$ (`IsSigned`), $\mathtt{logit\_bias}_e \le 2^{42}$, and $2048\, b + \beta_e \le 16382$.
There is $\chi \in \{0, 1\}$, equal to $1$ only if $b = 0$ and $\beta_e = 0$ for all $e < n$, such that each $r < 8$ has the following properties.

- $B_r \in \mathrm{uint}(16)$ (`IsUnsigned`) and $\mu_r(2^{11}, 2^{23}) < 2^{24}$.
- $\rho_{3r} + 2^{23} (n \rho_{4r} + 8 \rho_{6r}) + \rho_{5r} \sum_{s < 8} \mu_s(2^{11}, 2^{23}) < 2^{56}$.
- $1 \le \rho_{3r} + \rho_{4r} + \rho_{5r}\, \mu_0(0, \chi)$.
- For $\sigma \in \{0, 2^{11}\}$ and $\pi \in \{0, 2^{23}\}$, with $\rho' = \rho_{6r}$ if $r < 2$ and $\rho' = 0$ otherwise, $2^{32} \mu_r(\sigma, \pi) \le B_r \big(\rho_{3r} + (\rho_{4r} + \rho') \pi + \rho_{5r}\, \mu_r(\sigma, \pi)\big)$. -/
def Router.InBounds (R : Router) (d n : ℕ) (B : ℕ → ℤ) : Prop :=
  let ρ := R.routing_coefs
  let μ (r : ℕ) (σ π : ℤ) := ρ 0 r + ρ 1 r * σ + ρ 2 r * π
  let b := R.sigmoid_rank_weight
  R.logit_offset ≤ 2 ^ 41 ∧
  (∀ e < n, (∀ c < d, IsSigned 16 (R.proj e c)) ∧ R.logit_bias e ≤ 2 ^ 42 ∧
    2048 * b + R.selection_bias e ≤ 16382) ∧
  ∃ χ, (χ = 0 ∨ χ = 1 ∧ b = 0 ∧ ∀ e < n, R.selection_bias e = 0) ∧
  ∀ r < 8, IsUnsigned 16 (B r) ∧
    μ r (2 ^ 11) (2 ^ 23) < 2 ^ 24 ∧
    ρ 3 r + 2 ^ 23 * (n * ρ 4 r + 8 * ρ 6 r) +
      ρ 5 r * ∑ s ∈ range 8, μ s (2 ^ 11) (2 ^ 23) < 2 ^ 56 ∧
    1 ≤ ρ 3 r + ρ 4 r + ρ 5 r * μ 0 0 χ ∧
    ∀ σ ∈ [0, 2 ^ 11], ∀ π ∈ [0, 2 ^ 23],
      2 ^ 32 * μ r σ π ≤ B r * (ρ 3 r +
        (ρ 4 r + if r < 2 then ρ 6 r else 0) * π + ρ 5 r * μ r σ π)

/-! **Bounds of the experts.** The experts of a TiledMLP block (`General.TiledMLP`), with $n' = 128 \cdot \mathtt{expert\_tiles}$ neurons each, are _in bounds_ for $d$ channels and integers $(\omega, K, B_{\mathrm{routed}})$ if there are at least $8$ experts, $\omega \le 136$, and there are $\ell'_{\mathrm{down}} \in \mathrm{uint}(28)$, $\ell'_{\mathrm{neurons}} \in \mathrm{uint}(40)$ (`IsUnsigned`) and integers $B_{\mathrm{share}}(r)$ and $B'_{\mathrm{tile}}(g)$ with the following properties.

- The router is in bounds for $d$ channels, all experts and $B_{\mathrm{share}}$ (`General.Router.InBounds`).
- Each tile $g$ of the experts is in bounds for $B'_{\mathrm{tile}}(g)$ (`General.TileInBounds`).
- $128 \sum_g (\mathtt{expert\_tile\_scale}_g\, B'_{\mathrm{tile}}(g))^2 \le (\ell'_{\mathrm{neurons}})^2$.
- For each expert, the $d \times n'$ matrix `expert_down` has rows of length at most $\ell'_{\mathrm{down}}$ (`General.ShortRows`) and entries in $\mathrm{int}(10)$ (`IsSigned`). The $n'$ rows of `expert_gate` and of `expert_up` are short for the gauge of the two-byte code (`gaugeOfTwo`), $d$ and $K$.
- $\ell'_{\mathrm{down}} \cdot \sum_{r < 8} B_{\mathrm{share}}(r) \cdot \ell'_{\mathrm{neurons}} \le B_{\mathrm{routed}}$. -/
def TiledMLP.ExpertsInBounds (M : TiledMLP) (d : ℕ)
    (ω K Brouted : ℤ) : Prop :=
  let n' := M.expert_tiles * 128
  (8 ≤ M.experts ∧ ω ≤ 136) ∧ ∃ ℓdown' ℓneurons', ∃ Bshare Btile' : ℕ → ℤ,
  IsUnsigned 28 ℓdown' ∧ IsUnsigned 40 ℓneurons' ∧
  M.router.InBounds d M.experts Bshare ∧
  (∀ g < M.expert_tiles,
    TileInBounds (M.expert_act g) (M.expert_gate_scale g) (Btile' g)) ∧
  128 * ∑ g ∈ range M.expert_tiles,
    (M.expert_tile_scale g * Btile' g) ^ 2 ≤ ℓneurons' ^ 2 ∧
  (∀ e < M.experts, ShortRows d n' (M.expert_down e ·) ℓdown' ∧ ∀ i < n',
    ShortCodedRow gaugeOfTwo d K (M.expert_gate e i) ∧
    ShortCodedRow gaugeOfTwo d K (M.expert_up e i) ∧
    ∀ c < d, IsSigned 10 (M.expert_down e c i)) ∧
  ℓdown' * (∑ r ∈ range 8, Bshare r) * ℓneurons' ≤ Brouted

/-! **Bit widths of router and expert tiles.** Router and expert tiles of a TiledMLP block (`General.TiledMLP`) are _typed_ if the following holds at all indices of the written arrays (`General.Ends.written`). The router's listed fields and `expert_tile_scale` have unsigned entries and `expert_act` has signed entries, with the listed numbers of bits (`IsUnsigned`, `IsSigned`). Each entry of `expert_gate_scale` is $\lfloor 96 / (1 + j) \rfloor$ for some $j \in \mathrm{uint}(7)$. -/
def TiledMLP.ExpertsTyped (M : TiledMLP) : Prop :=
  let R := M.router
  IsUnsigned 46 R.logit_offset ∧ IsUnsigned 22 R.sigmoid_rank_weight ∧
  (∀ e < M.experts,
    IsUnsigned 46 (R.logit_bias e) ∧ IsUnsigned 22 (R.selection_bias e)) ∧
  (∀ k < 7, ∀ r < 8, IsUnsigned 38 (R.routing_coefs k r)) ∧
  ∀ g < M.expert_tiles, IsUnsigned 11 (M.expert_tile_scale g) ∧
    (∃ j, IsUnsigned 7 j ∧ M.expert_gate_scale g = 96 / (1 + j)) ∧
    ∀ f < 3, ∀ k < 43, IsSigned 25 (M.expert_act g f k)

/-! **Bounds of a TiledMLP block.** A TiledMLP block (`General.TiledMLP`) with $n = 128 \cdot \mathtt{dense\_tiles}$ dense neurons is _in bounds_ for $d$ channels and integers $(\omega, \eta, \ell_{\mathrm{res}}, B_{\mathrm{par}})$ if the following holds.
The number of dense tiles is $p q$ for some $1 \le p \le 4$ and $1 \le q \le 64$, `top_k` is at most $8$, and router and expert tiles are typed (`General.TiledMLP.ExpertsTyped`).
There are integers $K, \ell_{\mathrm{neurons}}, F, \nu, \ell_{\mathrm{down}}, \ell'_{\mathrm{res}}, B_{\mathrm{routed}}$, and $B_{\mathrm{tile}}(g)$ for each dense tile, with the properties below. The listed ones and `residual_scale` are unsigned with the listed numbers of bits (`IsUnsigned`).
We have $K ((\eta + 15362)^2 + 225\, d + 2^{23}) \le (1024\, S_{\max})^2$ (`maxSum`). Each dense tile $g$ is in bounds for $B_{\mathrm{tile}}(g)$ (`General.TileInBounds`) and has its `tile_scale` in $\mathrm{uint}(11)$. The $n$ rows of `gate` and of `up` are short (`General.ShortRows`) for the gauge of the two-byte code (`gaugeOfTwo`), $d$ and $K$. The $d \times n$ matrix `down` has entries in $\mathrm{int}(10)$ (`IsSigned`). Also $128 \sum_g B_{\mathrm{tile}}(g)^2 \le \ell_{\mathrm{neurons}}^2$.
We have $n \le \nu^2$. With each column times the `tile_scale` of its tile, `down` has rows of length at most $\ell_{\mathrm{down}}$. The output scale is at most $F$ for $8$ bits and sizes $d \times n$ (`General.HeadScale.AtMost`). If it is `OutNorm`, it has no `parallel`, and its $\epsilon$ satisfies $(128\, \omega \nu \ell_{\mathrm{neurons}})^2 + \epsilon < 2^{102}$.
We have $0 \le B_{\mathrm{routed}}$, and the experts are in bounds for $d$ and $(\omega, K, B_{\mathrm{routed}})$ (`General.TiledMLP.ExpertsInBounds`) unless `top_k` is $0$. Further,
$$\mathtt{residual\_scale} \cdot \ell_{\mathrm{res}} + \omega (B_{\mathrm{par}} + F \ell_{\mathrm{down}} \ell_{\mathrm{neurons}} + B_{\mathrm{routed}}) \le \ell'_{\mathrm{res}} \le 35887507618889599,$$
and the RMSNorm is in bounds for $(55296, 55, \ell'_{\mathrm{res}})$ (`General.RMSNorm.InBounds`). -/
def TiledMLP.InBounds (M : TiledMLP) (d : ℕ) (ω η ℓres Bpar : ℤ) : Prop :=
  let n := M.dense_tiles * 128
  ((∃ p ∈ Icc 1 4, ∃ q ∈ Icc 1 64, M.dense_tiles = p * q) ∧ M.top_k ≤ 8 ∧
    M.ExpertsTyped) ∧
  ∃ K ℓneurons F ν ℓdown ℓres' Brouted, ∃ Btile : ℕ → ℤ,
  (∀ x ∈ [(K, 44), (ℓneurons, 31), (F, 20), (ν, 8), (ℓdown, 28),
    (M.residual_scale, 22)],
    let (value, bits) := x; IsUnsigned bits value) ∧
  K * ((η + 15362) ^ 2 + 225 * d + 2 ^ 23) ≤ (1024 * maxSum) ^ 2 ∧
  (∀ g < M.dense_tiles, TileInBounds (M.act g) (M.gate_scale g) (Btile g) ∧
    IsUnsigned 11 (M.tile_scale g)) ∧
  (∀ i < n, ShortCodedRow gaugeOfTwo d K (M.gate i) ∧
    ShortCodedRow gaugeOfTwo d K (M.up i) ∧ ∀ c < d, IsSigned 10 (M.down c i)) ∧
  128 * ∑ g ∈ range M.dense_tiles, Btile g ^ 2 ≤ ℓneurons ^ 2 ∧
  (n ≤ ν ^ 2 ∧
    ShortRows d n (fun c i => M.down c i * M.tile_scale (i / 128)) ℓdown ∧
    M.out_norm.AtMost 8 d n F ∧
    ∀ eps T stats parallel, M.out_norm = .OutNorm eps T stats parallel →
      parallel = none ∧ (128 * ω * ν * ℓneurons) ^ 2 + eps < 2 ^ 102) ∧
  (0 ≤ Brouted ∧ (M.top_k ≠ 0 → M.ExpertsInBounds d ω K Brouted)) ∧
  M.residual_scale * ℓres +
    ω * (Bpar + F * ℓdown * ℓneurons + Brouted) ≤ ℓres' ∧
  ℓres' ≤ 35887507618889599 ∧ M.norm.InBounds 55296 55 ℓres'

/-! **Letters in the bounds of int_general.** Informally, each letter $\ell$ bounds the Euclidean length of a vector, $B$ and $M$ the size of entries, $F$ a factor, $\tau$ the modulus of an entry of a rotation table, and the radius $r$ of a head an operator norm. Squared lengths are bounded by $K$ for weight vectors under a gauge, and by $Z$, $2^{20} \theta$ and $Q / 4096$ for inputs. The numbers $\omega$, $2 (\eta + 1)$ and $\nu$ bound square roots of sizes. Bounds on positions cover the first $m$ positions. -/

/-! **Networks of int_general in bounds.** A network of int_general (`General.scheme`) with $d$ channels is _in bounds_ if the following holds. Let $m$ be the context, rounded up to a multiple of $32$.
There are numbers of heads, experts and tiles of an expert, two RoPEs, and integers $\omega$ and $\eta$ with the properties below. We have $\mathtt{bias\_block} < \lfloor d / 512 \rfloor$. The numbers of heads, experts and tiles are positive and at most $128$, $256$ and $64$, and the number of heads is even. There is at least one layer. Both RoPEs are in bounds for $m$ positions (`General.RoPE.InBounds`).
The numbers $\omega$ and $\eta$ bound the roots of $d$ (`RootsFit`). Embedding and head are in bounds (`EndsFit`) with width $d$, $d$ inputs of the head, the logit scale and $Q = 4096 ((\omega + 27649)^2 + 2^{25})$. The embedding's RMSNorm is in bounds for $(1, 40, 4227200\, \omega)$ (`General.RMSNorm.InBounds`).
Each layer is an attention block followed by a TiledMLP block. Their fields `heads`, `experts` and `expert_tiles` are the three numbers. The layer's RoPE, if any, has the written form of one of the two (`General.Ends.written`). For some integers $\ell_{\mathrm{res}}$ and $B_{\mathrm{par}}$ with $B_{\mathrm{par}} \ge 0$, both blocks are in bounds for $d$, $m$ (attention alone) and $(\omega, \eta, \ell_{\mathrm{res}}, B_{\mathrm{par}})$ (`General.Attention.InBounds`, `General.TiledMLP.InBounds`). -/
local notation "FirstOrSecond" => Bool
def InBounds (N : Network scheme) : Prop :=
  let E : Ends := N.ends
  let d := E.d_model
  let m := 32 * ((E.context + 31) / 32)
  ∃ heads experts tiles, ∃ rope : FirstOrSecond → RoPE, ∃ ω η,
  (E.bias_block < d / 512 ∧
    (heads ∈ Icc 1 128 ∧ 2 ∣ heads) ∧ experts ∈ Icc 1 256 ∧
    tiles ∈ Icc 1 64 ∧ N.layers ≠ [] ∧ ∀ a, (rope a).InBounds m) ∧
  (RootsFit d ω η ∧ EndsFit E.vocab d d (E.embedding ·) (E.head ·) E.unused
      E.logit_scale (4096 * ((ω + 27649) ^ 2 + 2 ^ 25)) ∧
    E.embedding_norm.InBounds 1 40 (4227200 * ω)) ∧
  ∀ layer ∈ N.layers, ∃ A M, layer = [.attention A, .tiledMLP M] ∧
    (A.heads = heads ∧ M.experts = experts ∧ M.expert_tiles = tiles ∧
      ∀ R ∈ A.pos, ∃ a, R.written = (rope a).written) ∧
    ∃ ℓres Bpar, 0 ≤ Bpar ∧
      A.InBounds d m ω η ℓres Bpar ∧ M.InBounds d ω η ℓres Bpar

end KL.Eval.General
