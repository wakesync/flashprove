-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsHybrid.lean: the bounds on a network in int_hybrid. -/
import KL.EvalHybrid
import KL.EvalBoundsKit

namespace KL.Eval.Hybrid
open Finset

/-! **Bounded row norms.** The sets $S \subseteq \mathbb{Z}$ below are $\operatorname{bytes}(k)$ (`InBytes`) and intervals such as $[-n, n]$. A vector _lies in_ $S^n$ if its first $n$ entries lie in $S$.
An integer matrix with given numbers of rows and columns _has $k$ bytes and norm bound $B$ at the ratio_ $m : m_0$ if each row $w$ has entries in $\operatorname{bytes}(k)$ and $m \|w\|^2 \le m_0 B^2$.
A matrix with $3 d$ columns is _bounded on bytes_ if it has $1$ byte and norm bound $3680$ at the ratio $d : 4096$.
A matrix with $d$ columns is _bounded on values by_ $B$ if it has $2$ bytes and norm bound $B$ at the ratio $d : 4096$. -/
def bytes (k : ℕ) : Set ℤ := {x | InBytes k x}
def within (n : ℤ) : Set ℤ := Set.Icc (-n) n
def AllIn (S : Set ℤ) (n : ℕ) (v : Vec ℤ) : Prop := ∀ i < n, v i ∈ S
def ShortRows (k rows columns : ℕ) (W : Mat ℤ) (B : ℤ) (m m₀ : ℕ) : Prop :=
  ∀ r < rows, AllIn (bytes k) columns (W r) ∧
    m * dot columns (W r) (W r) ≤ m₀ * B ^ 2
def OnBytes (rows d : ℕ) (W : Mat ℤ) : Prop :=
  ShortRows 1 rows (3 * d) W 3680 d 4096
def OnValues (rows d : ℕ) (W : Mat ℤ) (B : ℤ) : Prop :=
  ShortRows 2 rows d W B d 4096

/-! **Bounds of a convolution.** A projection with a convolution (`Hybrid.Conv.apply`) is _in the bounds_ $(a, b)$ on $n$ channels at width $d$ if $W$, of size $n \times 3 d$, is bounded on bytes (`Hybrid.ShortRows`), and $|\beta_c| \le b$ and $\sum_{i < 4} |\tau_{c, i}| \le a$ for all $c < n$. -/
def Conv.InBounds (C : Conv) (n d : ℕ) (a b : ℤ) : Prop :=
  OnBytes n d C.proj ∧ AllIn (within b) n C.bias ∧
    ∀ c < n, ∑ i ∈ range 4, |C.taps c i| ≤ a

/-! **Bounds of a state-space block.** A state-space block (`Hybrid.Mamba2`) is _in bounds_ at width $d$ if all of the following hold. We have $1 \le G \le 8$ and $H = 2 k G$ for some $1 \le k \le 8$.
- The convolution `x` is in the bounds $(30400, 5000000)$ on $64 H$ channels (`Hybrid.Conv.InBounds`), and `bc` in $(30720, 2^{22})$ on $256 G$.
- The matrices $W^{\text{dt}}$ and $W^z$, with $H$ and $64 H$ rows, are bounded on bytes (`Hybrid.ShortRows`).
- At the ratio $G : 8$, the $d \times 64 H$ matrix $W^{\text{out}}$ has $3$ bytes and norm bound $9955842$ at high precision, else $2$ bytes and norm bound $262144$.
We have $2^{20} \le \text{norm\_eps} < 2^{33}$, and $|\text{gate\_scale}_c| \le 64$ for $c < 64 H$. For $h < H$, with $f = \text{state\_floor}_h$:

- $|\text{dt\_scale}_h| \le 31$ and $0 \le f \le 9$;
- $\text{dt\_bias}_h$, $\text{A\_log}_h$ and $D_h$ lie in $\operatorname{bytes}(3)$ (`InBytes`);
- $|D_h| \le 32735 \cdot 2^f$. -/
def Mamba2.InBounds (M : Mamba2) (d : ℕ) : Prop :=
  (M.groups ∈ Icc 1 8 ∧ ∃ k ∈ Icc 1 8, M.heads = M.groups * (2 * k)) ∧
  (M.x.InBounds (64 * M.heads) d 30400 5000000 ∧
    M.bc.InBounds (256 * M.groups) d 30720 (2 ^ 22) ∧
    OnBytes M.heads d M.dt ∧ OnBytes (64 * M.heads) d M.z ∧
    ShortRows (if M.high_precision then 3 else 2) d (64 * M.heads) M.out
      (if M.high_precision then 9955842 else 262144) M.groups 8) ∧
  M.norm_eps ∈ Set.Ico (2 ^ 20) (2 ^ 33) ∧
  AllIn (within 64) (64 * M.heads) M.gate_scale ∧
  ∀ h < M.heads, M.dt_scale h ∈ within 31 ∧ M.state_floor h ∈ Set.Icc 0 9 ∧
    M.dt_bias h ∈ bytes 3 ∧ M.A_log h ∈ bytes 3 ∧ M.D h ∈ bytes 3 ∧
    |M.D h| ≤ 32735 * 2 ^ (M.state_floor h).toNat

/-! **Bounds of an attention block of int_hybrid.** An attention block (`Hybrid.Attention.update`) is _in bounds_ at width $d$ if

- $1 \le K \le 32$, and $H = 4 k K$ for some $1 \le k \le 4$;
- $W^q$, with $128 H$ rows, is bounded on bytes (`Hybrid.ShortRows`);
- $W^k$ and $W^v$, with $128 K$ rows, are bounded on values by $2105344$;
- the $d \times 128 H$ matrix $W^{\text{out}}$ has $2$ bytes and norm bound $262144$ at the ratio $H : 96$. -/
def Attention.InBounds (A : Attention) (d : ℕ) : Prop :=
  (A.kv_heads ∈ Icc 1 32 ∧ ∃ k ∈ Icc 1 4, A.heads = A.kv_heads * (4 * k)) ∧
  OnBytes (128 * A.heads) d A.q ∧
  OnValues (128 * A.kv_heads) d A.k 2105344 ∧
  OnValues (128 * A.kv_heads) d A.v 2105344 ∧
  ShortRows 2 d (128 * A.heads) A.out 262144 A.heads 96

/-! **Bounds of a mixture-of-experts block.** A mixture-of-experts block (`Hybrid.MoE`) with $N$ experts is _in bounds_ at width $d$ if all of the following hold. We have $1 \le N \le 512$, $1 \le \text{top\_k} \le N$, $\text{latent} = 1024$, $1 \le \text{hidden} \le 8192$ and $1 \le \text{shared\_hidden} \le 8192$, and `out_scale` has length $d$.
The matrix `router_proj`, with $N$ rows, is bounded on values by $260800$ (`Hybrid.ShortRows`). For $e < N$, we have $\text{router\_scale}_e \in \operatorname{bytes}(1)$ (`InBytes`), $|\text{selection\_bias}_e| \le 2^{22}$ and $|\text{gain}_e| \le 640$.
The matrix `latent_in`, with $1024$ rows, is bounded on values by $23000$. Let the experts read $b \in \{2, 3\}$ bytes. At the ratio $1 : 1$, for $e < N$:

- `latent_out`, of size $d \times 1024$, has $2$ bytes and norm bound $131072$;
- `neuron_scale`, of size $N \times \text{hidden}$, has $1$ byte and norm bound $389$;
- $\text{up}_e$, of size $\text{hidden} \times 1024 b$, has $1$ byte and norm bound $845$ if $b = 3$, else $979$;
- $\text{down}_e$, of size $1280 \times \text{hidden}$, has $1$ byte and norm bound $4100$.
Let $n = \text{shared\_hidden}$. The matrix `shared_up`, with $n$ rows, is bounded on bytes. For $c < d$, we have $|\text{out\_scale}_c| \le 3900$, and $w = \text{shared\_down}_c$ lies in $\operatorname{bytes}(2)^n$ with
$$n \|w\|^2\, \text{out\_scale}_c^2 \le 5376 \cdot 196608^2.$$ -/
def MoE.InBounds (E : MoE) (d : ℕ) : Prop :=
  (E.experts ∈ Icc 1 512 ∧ E.top_k ∈ Icc 1 E.experts ∧
    E.latent = 1024 ∧ E.hidden ∈ Icc 1 8192 ∧
    E.shared_hidden ∈ Icc 1 8192 ∧ E.out_scale.size = d) ∧
  (OnValues E.experts d E.router_proj 260800 ∧
    AllIn (bytes 1) E.experts E.router_scale ∧
    AllIn (within (2 ^ 22)) E.experts E.selection_bias ∧
    AllIn (within 640) E.experts E.gain) ∧
  (OnValues E.latent d E.latent_in 23000 ∧
    ShortRows 2 d E.latent E.latent_out 131072 1 1 ∧
    ShortRows 1 E.experts E.hidden E.neuron_scale 389 1 1 ∧
    ∀ e < E.experts,
      ShortRows 1 E.hidden ((if E.three_bytes then 3 else 2) * E.latent)
        (E.up e) (if E.three_bytes then 845 else 979) 1 1 ∧
      ShortRows 1 (5 * (E.latent / 4)) E.hidden (E.down e) 4100 1 1) ∧
  OnBytes E.shared_hidden d E.shared_up ∧
  ∀ c < d, E.out_scale c ∈ within 3900 ∧
    AllIn (bytes 2) E.shared_hidden (E.shared_down c) ∧
    E.shared_hidden * dot E.shared_hidden (E.shared_down c) (E.shared_down c) *
      E.out_scale c ^ 2 ≤ 5376 * 196608 ^ 2

/-! **Bounds of a block of int_hybrid.** A block (`Hybrid.Block.apply`) is _in bounds_ at width $d$ if $0 \le \text{eps}_i \le 2^{22}$ for $i < 8$, and the following holds of its kind and of $r = \text{residual\_scale}$.

- State space: $|r| \le 4096$ at high precision, else $|r| \le 256$; the kind is in bounds at width $d$ (`Hybrid.Mamba2.InBounds`).
- Attention: $|r| \le 256$; the kind is in bounds at width $d$ (`Hybrid.Attention.InBounds`); the softmax is plain, or blockwise (`Hybrid.Blockwise`) with chunk length $8192$, block length $2048$, $\text{rescale\_bits} = 22$ and $\text{guard\_bits} = 5$.
- Experts: $|r| \le 256$; the kind is in bounds at width $d$ (`Hybrid.MoE.InBounds`). -/
def Block.InBounds (B : Block) (d : ℕ) : Prop :=
  AllIn (Set.Icc 0 (2 ^ 22)) 8 B.eps ∧ match B.kind with
  | .mamba2 M =>
    B.residual_scale ∈ within (if M.high_precision then 4096 else 256) ∧
    M.InBounds d
  | .attention A => B.residual_scale ∈ within 256 ∧ A.InBounds d ∧
    (A.softmax = none ∨ A.softmax = some
      { chunk := 8192, block := 2048, rescale_bits := 22, guard_bits := 5 })
  | .moe E => B.residual_scale ∈ within 256 ∧ E.InBounds d

/-! **Bounds of the ends of int_hybrid.** The ends (`Hybrid.Ends`) are _in bounds_ if $0 \le \text{eps} < 2^{69}$, and embedding, head and unused tokens are in bounds (`EndsFit`) with width $d$, $3 d$ inputs, the scale $a = \text{scale}$ and $Q = 2270^2 d$. -/
def Ends.InBounds (N : Ends) : Prop :=
  IsUnsigned 69 N.eps ∧
  EndsFit N.vocab N.d_model (3 * N.d_model) (N.embedding · ·) (N.head · ·)
    N.unused N.scale (2270 ^ 2 * N.d_model)

/-! **Kinds that agree.** Two kinds (`Hybrid.Block.apply`) _agree_ unless they are

- state-space blocks that differ in $H$, $G$ or `norm_eps`;
- attention blocks that differ in $H$ or $K$;
- mixture-of-experts blocks that differ in `experts`, `top_k`, `hidden` or `shared_hidden`. -/
def Kind.Agree : Kind → Kind → Prop
  | .mamba2 M, .mamba2 M' =>
    M.heads = M'.heads ∧ M.groups = M'.groups ∧ M.norm_eps = M'.norm_eps
  | .attention A, .attention A' =>
    A.heads = A'.heads ∧ A.kv_heads = A'.kv_heads
  | .moe E, .moe E' => E.experts = E'.experts ∧ E.top_k = E'.top_k ∧
    E.hidden = E'.hidden ∧ E.shared_hidden = E'.shared_hidden
  | _, _ => True

/-! **Networks of int_hybrid in bounds.** A network (`Network`) of the scheme `int_hybrid` (`Hybrid.scheme`) is _in bounds_ if

- it has at least one layer, and each layer is either one attention or mixture-of-experts block, or a state-space block followed by one such block;
- the kinds of any two blocks agree (`Hybrid.Kind.Agree`);
- the ends are in bounds (`Hybrid.Ends.InBounds`);
- each block is in bounds at the width $d$ of the ends (`Hybrid.Block.InBounds`). -/
local notation "mamba" => true
local notation "otherKind" => false
def InBounds (N : Network scheme) : Prop :=
  let blocks : List Block := N.layers.flatten
  (N.layers ≠ [] ∧ ∀ layer ∈ N.layers,
    layer.map (fun b : Block => b.kind matches .mamba2 _) ∈
      [[otherKind], [mamba, otherKind]]) ∧
  (∀ b ∈ blocks, ∀ b' ∈ blocks, b.kind.Agree b'.kind) ∧
  Ends.InBounds N.ends ∧ ∀ b ∈ blocks, b.InBounds (Ends.d_model N.ends)

end KL.Eval.Hybrid
