-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBoundsBf16.lean: the bounds on a network in bf16. -/
import KL.EvalBf16

namespace KL.Eval.Bf16
open Finset

/-! **Bfloat16 numbers.** A _bfloat16 number_ is $m\, 2^z$ for integers $m$ and $z$ with $|m| \le 255$ and $-133 \le z \le 120$.
A vector, matrix or cube (`Vec`) is _in bfloat16_ for a size if its entries within that size are bfloat16 numbers.
Two further conditions on a rational number $x$ are that it is a sum of $n$ bfloat16 numbers, each with a given property, and that it is an integer multiple of $2^{-b}$. -/
def IsBf16 (x : ℚ) : Prop :=
  ∃ m z : ℤ, |m| ≤ 255 ∧ -133 ≤ z ∧ z ≤ 120 ∧ x = m * 2 ^ z
def InBf16₁ (n : ℕ) (w : Vec ℚ) : Prop := ∀ i < n, IsBf16 (w i)
def InBf16₂ (m n : ℕ) (w : Mat ℚ) : Prop := ∀ i < m, InBf16₁ n (w i)
def InBf16₃ (k m n : ℕ) (w : Cube ℚ) : Prop := ∀ i < k, InBf16₂ m n (w i)
def IsSum (n : ℕ) (P : ℚ → Prop) (x : ℚ) : Prop :=
  ∃ part : ℕ → ℚ, (∀ j < n, IsBf16 (part j) ∧ P (part j)) ∧
    x = ∑ j ∈ range n, part j
def IsMultiple (b : ℕ) (x : ℚ) : Prop := ∃ k : ℤ, x = k / 2 ^ b

/-! **Bounds on a normalization.** An `RMSNorm` (`Bf16.RMSNorm`) is _in bounds_ for $n$ gains and a number $B$ if the following hold:
- its first $n$ gains are bfloat16 numbers (`Bf16.IsBf16`);
- $\text{eps} / 2^{64}$ is a sum of four nonnegative bfloat16 numbers that are multiples of $2^{-64}$, and $1 \le \text{eps} \le 2^{64} (B - 1) + 1$, where $B - 1$ counts as $0$ if $B = 0$;
- if there is a $\text{dim}$, then $\text{dim} / 2^{64}$ is such a sum, and $2^{64} \le \text{dim} \le 2^{64} B$. -/
def RMSNorm.InBounds (N : RMSNorm) (n B : ℕ) : Prop :=
  let IsNumber (x : ℕ) :=
    IsSum 4 (fun y => 0 ≤ y ∧ IsMultiple 64 y) (x / 2 ^ 64)
  InBf16₁ n N.gain ∧
  (IsNumber N.eps ∧ N.eps ∈ Icc 1 (2 ^ 64 * (B - 1) + 1)) ∧
  ∀ dim ∈ N.dim, IsNumber dim ∧ dim ∈ Icc (2 ^ 64) (2 ^ 64 * B)

/-! **Bounds on attention in bf16.** An `Attention` (`Bf16.Attention`) is _in bounds_ for $d$ and a context if the following hold:
- its weights are in bfloat16 (`Bf16.IsBf16`);
- without an explicit map, $K$ is a positive divisor of $H$; an explicit map has length $H$, and its first $H$ entries are less than $K$;
- the length of each explicit rotary table (`Bf16.Position`) is the context, and both numbers of its pair at each position $t$ of the context and $i < 64$ are sums of two bfloat16 numbers, each of absolute value at most $7$. -/
def Attention.InBounds (A : Attention) (d context : ℕ) : Prop :=
  (InBf16₃ A.heads 128 d A.q ∧ InBf16₃ A.kv_heads 128 d A.k ∧
    InBf16₃ A.kv_heads 128 d A.v ∧ InBf16₃ d A.heads 128 A.o) ∧
  (match A.kv_map with
    | none => 0 < A.kv_heads ∧ A.kv_heads ∣ A.heads
    | some map => map.size = A.heads ∧ ∀ h < A.heads, map h < A.kv_heads) ∧
  ∀ q k, A.pos = .secret q k → ∀ T ∈ [q, k], T.size = context ∧
    ∀ t < context, ∀ i < 64,
      let (a, b) := T t i
      IsSum 2 (|·| ≤ 7) a ∧ IsSum 2 (|·| ≤ 7) b

/-! **Bounds on perceptrons and single-expert mixtures.** An `MLP` (`Bf16.MLP`) is _in bounds_ for $d$ if its weights are in bfloat16 (`Bf16.IsBf16`).
A single-expert mixture (`Bf16.MoE`) is _in bounds_ for $d$ if it has an expert, $W^{\text{router}}$ is in bfloat16, and the shared `MLP` and all experts are in bounds. -/
def MLP.InBounds (M : MLP) (d : ℕ) : Prop :=
  InBf16₂ M.hidden d M.gate ∧ InBf16₂ M.hidden d M.up ∧
    InBf16₂ d M.hidden M.down
def MoE.InBounds (E : MoE) (d : ℕ) : Prop :=
  0 < E.experts ∧ InBf16₂ E.experts d E.router ∧ E.shared.InBounds d ∧
    ∀ e < E.experts, MLP.InBounds ⟨E.hidden, E.gate e, E.up e, E.down e⟩ d

/-! **Bounds on Mamba2.** A `Mamba2` (`Bf16.Mamba2`) is _in bounds_ for $d$ if the following hold:
- $G$ divides $H$;
- its normalization is in bounds (`Bf16.RMSNorm.InBounds`) for $G S$ gains and the number $S$, has no $\text{dim}$, and has $\text{eps} \ge 2^{44} S$;
- its weights other than rates are in bfloat16 (`Bf16.IsBf16`), where the convolution (`Bf16.Conv`) `x` has $S$ rows in a group, and `B` and `C` have $128$;
- each rate has absolute value at most $128$, and is a sum of four bfloat16 numbers, each a multiple of $2^{-20}$ of absolute value at most $128$. -/
def Conv.InBounds (C : Conv) (groups n d : ℕ) : Prop :=
  InBf16₃ groups n d C.proj ∧ InBf16₃ groups n 4 C.taps ∧
    InBf16₂ groups n C.bias
def Mamba2.InBounds (M : Mamba2) (d : ℕ) : Prop :=
  let perGroup := M.heads / M.groups
  let S := perGroup * 64
  M.groups ∣ M.heads ∧
  (M.norm.InBounds (M.groups * S) S ∧ M.norm.dim = none ∧
    2 ^ 44 * S ≤ M.norm.eps) ∧
  (M.x.InBounds M.groups S d ∧ M.B.InBounds M.groups 128 d ∧
    M.C.InBounds M.groups 128 d) ∧
  (InBf16₃ M.groups S d M.z ∧ InBf16₃ M.groups perGroup d M.step ∧
    InBf16₃ d M.groups S M.out) ∧
  (InBf16₂ M.groups perGroup M.step_bias ∧ InBf16₂ M.groups perGroup M.skip) ∧
  ∀ g < M.groups, ∀ h < perGroup, |M.rate g h| ≤ 128 ∧
    IsSum 4 (fun y => |y| ≤ 128 ∧ IsMultiple 20 y) (M.rate g h)

/-! **Bounds on a latent mixture.** A latent mixture (`Bf16.LatentMoE`) is _in bounds_ for $d$ and a number $\text{maxExperts}$ if the following hold:
- $1 \le \text{top\_k} \le \text{experts}$;
- $\text{gain} / 2^{64}$ and $\text{shared\_gain} / 2^{64}$ are bfloat16 numbers (`Bf16.IsBf16`) less than $2^{56}$;
- each selection bias is a sum of four bfloat16 numbers, and differs from $-1020 \cdot 2^{120}$ if $\text{experts} < \text{maxExperts}$;
- its other weights are in bfloat16. -/
def LatentMoE.InBounds (E : LatentMoE) (d maxExperts : ℕ) : Prop :=
  E.top_k ∈ Icc 1 E.experts ∧
  (∀ x ∈ [E.gain, E.shared_gain], IsBf16 (x / 2 ^ 64) ∧ x < 2 ^ 120) ∧
  (∀ e < E.experts, IsSum 4 (fun _ => True) (E.selection_bias e) ∧
    (E.experts < maxExperts → E.selection_bias e ≠ -1020 * 2 ^ 120)) ∧
  (InBf16₁ d E.latent_input_gain ∧ InBf16₁ d E.shared_input_gain) ∧
  (InBf16₂ E.experts d E.router ∧ InBf16₂ E.latent d E.latent_in ∧
    InBf16₂ d E.latent E.latent_out) ∧
  (InBf16₂ E.shared_hidden d E.shared_up ∧
    InBf16₂ d E.shared_hidden E.shared_down) ∧
  InBf16₃ E.experts E.hidden E.latent E.up ∧
  InBf16₃ E.experts E.latent E.hidden E.down

/-! **Bounds on a sublayer.** The sublayers (`Bf16.Sublayer`) `Attention` and `Mamba2` are _sequence mixers_.
A sublayer is _in bounds_ by the rule of its kind, for $d$ and the context of given ends (`Bf16.Ends`) and a number $\text{maxExperts}$ (`Bf16.Attention.InBounds`, `Bf16.MLP.InBounds`, `Bf16.Mamba2.InBounds`, `Bf16.LatentMoE.InBounds`). -/
def Sublayer.mixes : Sublayer → Bool
  | .attention _ | .mamba2 _ => true
  | _ => false
def Sublayer.InBounds (E : Ends) (maxExperts : ℕ) : Sublayer → Prop
  | .attention A => A.InBounds E.d_model E.context
  | .mlp M => M.InBounds E.d_model
  | .moe M => M.InBounds E.d_model
  | .mamba2 M => M.InBounds E.d_model
  | .latentMoE M => M.InBounds E.d_model maxExperts

/-! **Bounds on the ends in bf16.** The ends (`Bf16.Ends`) are _in bounds_ for a number $B$ if the following hold:
- $1 \le d \le B$ and $1 \le \text{used\_tokens} \le \text{vocab}$;
- the final normalization is in bounds for $d$ gains and $B$ (`Bf16.RMSNorm.InBounds`);
- the embedding and the output head are in bfloat16 (`Bf16.IsBf16`);
- the output head's rows from $\text{used\_tokens}$ on are $0$. -/
def Ends.InBounds (E : Ends) (B : ℕ) : Prop :=
  (E.d_model ∈ Icc 1 B ∧ E.used_tokens ∈ Icc 1 E.vocab) ∧
  E.norm.InBounds E.d_model B ∧
  InBf16₂ E.vocab E.d_model E.embedding ∧ InBf16₂ E.vocab E.d_model E.head ∧
  ∀ v ∈ Ico E.used_tokens E.vocab, ∀ c < E.d_model, E.head v c = 0

/-! **Bounds on a network in bf16.** A network (`Network`) in bf16 (`Bf16.scheme`) is _in bounds_ for numbers $B$ and $\text{maxExperts}$ if the following hold:
- its ends are in bounds for $B$ (`Bf16.Ends.InBounds`);
- each layer is a block with a sequence mixer (`Bf16.Sublayer.InBounds`), alone or followed by one block without;
- in each block, the normalization is in bounds for $d$ gains and $B$ (`Bf16.RMSNorm.InBounds`), and the sublayer is in bounds for the ends and $\text{maxExperts}$. -/
local notation "mixer" => true
local notation "feedForward" => false
def InBounds (N : Network scheme) (B maxExperts : ℕ) : Prop :=
  let E : Ends := N.ends
  E.InBounds B ∧ ∀ layer : List Block, layer ∈ N.layers →
    layer.map (·.sublayer.mixes) ∈ [[mixer], [mixer, feedForward]] ∧
    ∀ b ∈ layer, b.norm.InBounds E.d_model B ∧
      b.sublayer.InBounds E maxExperts

end KL.Eval.Bf16
