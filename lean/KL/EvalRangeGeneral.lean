-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRangeGeneral.lean: a test for the ranges of int_general, at the helper words of a commitment. -/
import KL.EvalBoundsGeneral
import KL.EvalRangeKit
import KL.EvalRunGeneral
set_option synthInstance.maxSize 1024
namespace KL.Eval.General
open Finset
def RMSNorm.ok (N : RMSNorm) (e : ℤ) (k : ℕ) (ℓ L : ℤ) : Bool := N.residual_gain.any (normOk N.eps · e k 50 ℓ L) && decide (IsUnsigned 34 N.min_rms ∧ N.min_rms ≤ L)
theorem RMSNorm.of {N : RMSNorm} {e k ℓ L} (h : N.ok e k ℓ L) : N.InBounds e k ℓ := by
  simp only [ok, normOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
  obtain ⟨⟨g, e, a, b, c, d, f, i⟩, j, k⟩ := h; exact ⟨a, j, c, g, e, b, L, d, f, k, i⟩
def factorOk (eps T F r : ℤ) : Bool := IsUnsigned 90 eps ∧ IsUnsigned 60 T ∧ IsUnsigned 46 r ∧ r ^ 2 ≤ eps ∧ T < (F + 1) * (r + 1)
theorem factorOk_sound {eps T F r} (h : factorOk eps T F r) : FactorAtMost eps T F := let ⟨a, b, c⟩ := of_decide_eq_true h; ⟨a, b, r, c⟩
def typed (bits d n : ℕ) (W : Mat ℤ) : Bool := have top : ℤ := 2 ^ (bits - 1); each d fun c => have w := W c; upTo n fun i => -top ≤ w i ∧ w i < top
theorem typed_iff {bits d n W} : typed bits d n W ↔ ∀ c < d, ∀ i < n, IsSigned bits (W c i) := by simp [typed, IsSigned]
def short (d n : ℕ) (W : ℕ → Vec ℤ) (ℓ : ℤ) : Bool := each d fun c => have w := W c; dot n w w ≤ ℓ ^ 2
theorem short_iff {d n W ℓ} : short d n W ℓ ↔ ShortRows d n (W ·) ℓ := by simp [short, ShortRows, dot, sq]
def coded' (G : List (List ℤ)) (d n : ℕ) (K : ℤ) (W : Mat ℤ) : Bool := each n fun i => have u := W i
  (upTo G.length fun j => upTo d fun c => -128 ≤ u (d * j + c) ∧ u (d * j + c) < 128) && decide (squared G d u ≤ K)
theorem coded_iff {G d n K W} : coded' G d n K W ↔ ∀ i < n, ShortCodedRow G d K (W i) := by simp [coded', ShortCodedRow, IsSigned, squared_eq]
def HeadScale.ok (n : ℕ) (F r : ℤ) : HeadScale → Bool
  | Scale k => 0 ≤ k ∧ k ≤ F
  | HeadNorm eps T w s => factorOk eps T F r ∧ ∀ h < n, (∀ e < 128, IsUnsigned 22 (w h e)) ∧ ∀ g < n, IsUnsigned 1 (s h g)
theorem HeadScale.of {n F r} : ∀ {x : HeadScale}, x.ok n F r → x.AtMost n F | Scale _, h => (of_decide_eq_true h :) | HeadNorm .., h => (of_decide_eq_true h).imp_left factorOk_sound
def OutScale.ok (bits d n : ℕ) (F r : ℤ) : OutScale → Bool | Scale k => 0 ≤ k ∧ k ≤ F | OutNorm eps T W _ => factorOk eps T F r ∧ typed bits d n W
theorem OutScale.of {b d n F r} : ∀ {x : OutScale}, x.ok b d n F r → x.AtMost b d n F | Scale _, h => (of_decide_eq_true h :) | OutNorm .., h => (of_decide_eq_true h).imp factorOk_sound typed_iff.1
def rooted (A : Mat ℤ) (r : ℤ) : Bool := radiusOk A r (radiusRoot A r)
def headOk (d h : ℕ) (norm : HeadScale) (W : Mat ℤ) (S a : ℕ → ℤ) (F θ B τ ℓ M r : ℤ) (normed : Bool) (w : ℕ → ℤ) : Bool :=
  decide (IsUnsigned 22 ℓ ∧ IsUnsigned 44 M ∧ IsUnsigned 40 r ∧ (∀ i < 64, IsUnsigned 16 (a i) ∧ 1449 * a i * M * τ ≤ 32637 * 2 ^ 41) ∧ r * τ < 2 ^ 23 * (ℓ - 10)) && match normed, norm with
  | true, .HeadNorm _ T weight shared => decide (∀ j < 2, ∀ i < 64, IsUnsigned 19 (w (64 * j + i)) ∧ w (64 * j + i) ^ 2 ≤ 2 ^ 16 * shared h h * weight h (64 * j + i) ∧ 256 * T ≤ M * w (64 * j + i) ∧ a i * T ≤ r * w (64 * j + i)) && have q := (Int.sqrt (4 * (r ^ 2 - 2047 * r)) + 1) / 2; radiusOk 0 r (mat 128 128 fun x y => if x = y then q else 0)
  | true, _ => false
  | false, _ => decide (∀ i ∈ range 64, a i = 0 ∨ F ≤ 256 ∧ 256 * B ≤ M) && have g := gram gaugeOfThree 3 d W 0; rooted (mat 128 128 fun x z => a (x % 64) * a (z % 64) * (θ * g x z + S x * S z)) r
theorem headOk_sound {d h norm W S a F θ B τ ℓ M r normed w} (k : headOk d h norm W S a F θ B τ ℓ M r normed w) : HeadInBounds d h norm (W ·) S a F θ B τ ℓ := by
  unfold headOk at k; obtain ⟨x, k⟩ := Bool.and_eq_true_iff.1 k; obtain ⟨x, y, z, u, v⟩ := of_decide_eq_true x
  refine ⟨x, M, r, y, z, u, v, ?_⟩; split at k; swap; · cases k
  all_goals obtain ⟨p, q⟩ := Bool.and_eq_true_iff.1 k; replace p := of_decide_eq_true p
  · exact .inl ⟨_, _, _, _, rfl, radius_of (fun _ _ _ _ => rfl) q, fun j m i n => ⟨_, p j m i n⟩⟩
  refine .inr ⟨fun i l => (p i (mem_range.2 l)).resolve_left, radius_of (fun x m z n => ?_) q⟩; simp only [mem_product, mem_range] at m n
  simp only [mat_get, gram, vec_get, zero_add, Nat.mul_add_mod, Nat.mod_eq_of_lt m.2, Nat.mod_eq_of_lt n.2]; rfl
def RoPE.ok (R : RoPE) (m : ℕ) (τ : ℤ) : Bool := upTo 2 fun p => each 64 fun i => turnOk m (R.rotation p i 0, R.rotation p i 1) (R.amplitude p i) τ
theorem RoPE.of {R : RoPE} {m τ} (h : R.ok m τ) : R.InBounds m ∧ R.ModulusAtMost m τ := let k p a i b := turn_of (each_iff.1 (upTo_iff.1 h p a) i b); ⟨fun p a i b => (k p a i b).1, fun p a i b => (k p a i b).2⟩

section
variable (H : String → Vec ℤ)
def side (x : String) (d : ℕ) (norm : HeadScale) (W : Cube ℤ) (S a : Mat ℤ) (h : ℕ) : Bool := headOk d h norm (W h) (S h) (a h) (H (x ++ "_factor") 0) (H "often" 0) (H "head_sum" 0) (H "root" 0)
  (H (x ++ "_length") h) (H (x ++ "_most") h) (H (x ++ "_reach") h) (H (x ++ "_squared") h ≠ 0) fun e => H (x ++ "_least") (128 * h + e)
def Attention.aside (A : Attention) : ℤ := match A.out_norm with | .OutNorm _ _ _ u => u.getD 0 * H "second_o_line" 0 * (H "heads_root" 0 * H "peak" 0) | _ => 0
def Attention.stats (A : Attention) (d : ℕ) : Bool := match A.out_norm with
  | .OutNorm _ _ W u => u.any (IsUnsigned 22 ·) ∧ IsUnsigned 16 (H "second_o_line" 0) ∧ short d (A.heads * 128) W (H "second_o_line" 0) | _ => true
def Attention.ok (A : Attention) (d m : ℕ) (ω η : ℤ) : Bool := let Z := (η + 13826) ^ 2 + 9770 * d; let n := A.heads * 128
  let K := H "cap" 0; let θ := H "often" 0; let B := H "head_sum" 0; let P := H "peak" 0; let τ := H "root" 0; let F x := H (x ++ "_factor") 0; let ν := H "heads_root" 0; let ℓ := H "o_line" 0
  (∀ w ∈ A.mask, 1024 ≤ w ∧ w < m) ∧
  (∀ x ∈ [(K, 44), (θ, 16), (P, 15), (τ, 14), (F "q", 20), (F "k", 20), (F "o", 20), (ν, 8), (ℓ, 16)], IsUnsigned x.2 x.1) ∧
  (K * Z ≤ (1024 * maxSum) ^ 2 ∧ Z + 2 ^ 23 ≤ 2 ^ 20 * θ ∧ K * (Z + 2 ^ 23) ≤ 2 ^ 20 * B ^ 2 ∧ 2 ^ 22 ≤ B ∧ B ≤ 8257120) ∧
  (2 ^ 24 * (221184 + ω) + ω * F "o" * ℓ * (ν * P) ≤ H "middle" 0 ∧ H "middle" 0 ≤ 140185576636287 ∧ A.norm.residual_gain = none ∧ IsUnsigned 90 A.norm.eps ∧ 15360 ^ 2 ≤ A.norm.eps ∧ IsUnsigned 34 A.norm.min_rms) ∧
  (∀ h < A.heads, (∀ z < 2, IsUnsigned 22 (A.pair_mixing h z)) ∧ ∑ z ∈ range 2, A.pair_mixing h z * (H "q_length" (h - h % 2 + z) * H "k_length" (h - h % 2 + z)) + (if A.mask = none then 0 else 11456042155) ≤ 2 ^ 34 - 256 ∧
    IsUnsigned 44 (A.pv_scale h) ∧ A.min_reciprocal * m * exp 0 ≤ A.pv_scale h ∧ A.pv_scale h + 4136960 * m < 2 ^ (A.pv_shift - 14) * P) ∧
  (A.q_norm.ok A.heads (F "q") (H "q_root" 0) ∧ A.k_norm.ok A.heads (F "k") (H "k_root" 0) ∧ A.pos.elim (decide (1 ≤ τ)) (·.ok m τ)) ∧
  (n ≤ ν ^ 2 ∧ typed 10 d n A.out ∧ short d n A.out ℓ ∧ A.out_norm.ok 10 d n (F "o") (H "o_root" 0) ∧ A.stats H d) ∧
  (typed 23 A.heads 128 A.first_k ∧ typed 23 A.heads 128 A.first_v ∧ ∀ W ∈ [A.q, A.k, A.v], ∀ h < A.heads, coded' gaugeOfThree d 128 K (W h)) ∧
  each (2 * A.heads) fun i => if i % 2 = 0 then side H "q" d A.q_norm A.q 0 A.q_scale (i / 2) else side H "k" d A.k_norm A.k A.first_k A.k_scale (i / 2)
def tileOk (x : String) (act : Cube ℤ) (a : Vec ℤ) (g : ℕ) : Bool := let word y := H (x ++ y) g
  IsUnsigned 24 (word "peaks") ∧ activationOk (act g ·) (a g) (word "curve") (word "half_silu") (word "grain") (word "farthest") ∧ word "curve" * maxSum < 2 ^ 22 * word "peaks"
def Router.ok (R : Router) (d n : ℕ) : Bool := let ρ := R.routing_coefs; let μ (r : ℕ) (σ π : ℤ) := ρ 0 r + ρ 1 r * σ + ρ 2 r * π; let b := R.sigmoid_rank_weight; let χ := H "flat" 0; let B := H "largest"
  R.logit_offset ≤ 2 ^ 41 ∧ (∀ e < n, (∀ c < d, IsSigned 16 (R.proj e c)) ∧ R.logit_bias e ≤ 2 ^ 42 ∧ 2048 * b + R.selection_bias e ≤ 16382) ∧ (χ = 0 ∨ χ = 1 ∧ b = 0 ∧ ∀ e < n, R.selection_bias e = 0) ∧
  ∀ r < 8, IsUnsigned 16 (B r) ∧ μ r (2 ^ 11) (2 ^ 23) < 2 ^ 24 ∧ ρ 3 r + 2 ^ 23 * (n * ρ 4 r + 8 * ρ 6 r) + ρ 5 r * ∑ s ∈ range 8, μ s (2 ^ 11) (2 ^ 23) < 2 ^ 56 ∧ 1 ≤ ρ 3 r + ρ 4 r + ρ 5 r * μ 0 0 χ ∧
    ∀ σ ∈ [0, 2 ^ 11], ∀ π ∈ [0, 2 ^ 23], 2 ^ 32 * μ r σ π ≤ B r * (ρ 3 r + (ρ 4 r + if r < 2 then ρ 6 r else 0) * π + ρ 5 r * μ r σ π)
def TiledMLP.added (M : TiledMLP) : ℤ := if M.top_k = 0 then 0 else H "routed_down_line" 0 * (∑ r ∈ range 8, H "largest" r) * H "loudest" 0
def TiledMLP.expertsOk (M : TiledMLP) (d : ℕ) (ω : ℤ) : Bool := let n := M.expert_tiles * 128; let K := H "inner_cap" 0
  (8 ≤ M.experts ∧ ω ≤ 136) ∧ IsUnsigned 28 (H "routed_down_line" 0) ∧ IsUnsigned 40 (H "loudest" 0) ∧ M.router.ok H d M.experts ∧ (∀ g < M.expert_tiles, tileOk H "routed_" M.expert_act M.expert_gate_scale g) ∧
  128 * ∑ g ∈ range M.expert_tiles, (M.expert_tile_scale g * H "routed_peaks" g) ^ 2 ≤ H "loudest" 0 ^ 2 ∧
  ∀ e < M.experts, short d n (M.expert_down e) (H "routed_down_line" 0) ∧ coded' gaugeOfTwo d n K (M.expert_gate e) ∧ coded' gaugeOfTwo d n K (M.expert_up e) ∧ typed 10 d n (M.expert_down e)
def TiledMLP.typedOk (M : TiledMLP) : Bool := let R := M.router
  IsUnsigned 46 R.logit_offset ∧ IsUnsigned 22 R.sigmoid_rank_weight ∧ (∀ e < M.experts, IsUnsigned 46 (R.logit_bias e) ∧ IsUnsigned 22 (R.selection_bias e)) ∧ (∀ k ∈ range 7, ∀ r < 8, IsUnsigned 38 (R.routing_coefs k r)) ∧
  ∀ g ∈ range M.expert_tiles, IsUnsigned 11 (M.expert_tile_scale g) ∧ (List.range 128).any (fun j => M.expert_gate_scale g = 96 / (1 + j)) ∧ typed 25 3 43 (M.expert_act g)
def TiledMLP.ok (M : TiledMLP) (d : ℕ) (ω η aside : ℤ) : Bool := let n := M.dense_tiles * 128
  let K := H "inner_cap" 0; let h := H "h_length" 0; let F := H "down_factor" 0; let ν := H "dense_root" 0; let ℓ := H "down_line" 0
  ((∃ p ∈ Icc 1 4, ∃ q ∈ Icc 1 64, M.dense_tiles = p * q) ∧ M.top_k ≤ 8 ∧ M.typedOk) ∧ (∀ x ∈ [(K, 44), (h, 31), (F, 20), (ν, 8), (ℓ, 28), (M.residual_scale, 22)], IsUnsigned x.2 x.1) ∧
  K * ((η + 15362) ^ 2 + 225 * d + 2 ^ 23) ≤ (1024 * maxSum) ^ 2 ∧ (∀ g < M.dense_tiles, tileOk H "" M.act M.gate_scale g ∧ IsUnsigned 11 (M.tile_scale g)) ∧
  (coded' gaugeOfTwo d n K M.gate ∧ coded' gaugeOfTwo d n K M.up ∧ typed 10 d n M.down) ∧ 128 * ∑ g ∈ range M.dense_tiles, H "peaks" g ^ 2 ≤ h ^ 2 ∧
  (n ≤ ν ^ 2 ∧ short d n (fun c => have w := M.down c; vec n fun i => w i * M.tile_scale (i / 128)) ℓ ∧ M.out_norm.ok 8 d n F (H "down_root" 0) ∧
    (match M.out_norm with | .OutNorm eps _ _ u => decide (u = none ∧ (128 * ω * ν * h) ^ 2 + eps < 2 ^ 102) | _ => true) = true) ∧ (0 ≤ M.added H ∧ (M.top_k ≠ 0 → M.expertsOk H d ω)) ∧
  M.residual_scale * H "middle" 0 + ω * (aside + F * ℓ * h + M.added H) ≤ H "end" 0 ∧ H "end" 0 ≤ 35887507618889599 ∧ M.norm.ok 55296 55 (H "end" 0) (H "longest" 0)
variable {H}
theorem Attention.of {A : Attention} {d m ω η} (h : A.ok H d m ω η) : A.InBounds d m ω η (H "middle" 0) (A.aside H) := by
  obtain ⟨a, b, c, e, f, ⟨g, i, j⟩, ⟨k, l, n, o, p⟩, ⟨q, r, s⟩, t⟩ := of_decide_eq_true h
  refine ⟨a, _, _, _, _, _, _, _, _, _, _, H "q_length", H "k_length", b, c, fun h y z u => ⟨fun W v => coded_iff.1 (s W v h y) z u, typed_iff.1 q h y z u, typed_iff.1 r h y z u⟩, ⟨HeadScale.of g, HeadScale.of i, ?_⟩,
    fun h y => ⟨?_, ?_, f h y⟩, ⟨k, typed_iff.1 l, short_iff.1 n, OutScale.of o, fun _ _ W u y => ?_⟩, e⟩
  · cases y : A.pos <;> rw [y] at j; exacts [(of_decide_eq_true j :), (RoPE.of j).2]
  · have := each_iff.1 t (2 * h) (by omega); rw [if_pos (by omega), show 2 * h / 2 = h by omega] at this; exact headOk_sound this
  · have := each_iff.1 t (2 * h + 1) (by omega); rw [if_neg (by omega), show (2 * h + 1) / 2 = h by omega] at this; exact headOk_sound this
  · simp only [stats, aside, y, decide_eq_true_eq, Option.any_eq_true] at p ⊢; obtain ⟨⟨u, rfl, v⟩, w, x⟩ := p; exact ⟨u, _, rfl, v, w, short_iff.1 x, le_rfl⟩
theorem tileOk_sound {x act a g} (h : tileOk H x act a g) : TileInBounds (act g) (a g) (H (x ++ "peaks") g) := let ⟨a, b, c⟩ := of_decide_eq_true h; ⟨a, _, activation_of b, c⟩
theorem TiledMLP.of {M : TiledMLP} {d ω η u} (h : M.ok H d ω η u) : M.InBounds d ω η (H "middle" 0) u := by
  obtain ⟨⟨a, b, c⟩, e, f, g, ⟨i, j, k⟩, l, ⟨m, n, o, p⟩, ⟨q, r⟩, s, t, v⟩ := of_decide_eq_true h
  obtain ⟨c₁, c₂, c₃, c₄, c₅⟩ := of_decide_eq_true c
  refine ⟨⟨a, b, c₁, c₂, c₃, fun k y => c₄ k (mem_range.2 y), fun g y => (c₅ g (mem_range.2 y)).imp_right (.imp (fun y => let ⟨j, y, z⟩ := List.any_eq_true.1 y; ⟨j, ⟨by omega, by have := List.mem_range.1 y; omega⟩, of_decide_eq_true z⟩) typed_iff.1)⟩, _, _, _, _, _, _, _, H "peaks", e, f, fun x y => (g x y).imp_left tileOk_sound,
    fun x y => ⟨coded_iff.1 i x y, coded_iff.1 j x y, fun c z => typed_iff.1 k c z x y⟩, l, ⟨m, short_iff.1 n, OutScale.of o, fun _ _ _ _ y => by rw [y] at p; exact of_decide_eq_true p⟩, ⟨q, fun z => ?_⟩, s, t, RMSNorm.of v⟩
  obtain ⟨a, b, c, e, f, g, i⟩ := of_decide_eq_true (r z); obtain ⟨e₁, e₂, e₃⟩ := of_decide_eq_true e
  exact ⟨a, _, _, H "largest", H "routed_peaks", b, c, ⟨e₁, e₂, _, e₃⟩, fun x y => tileOk_sound (f x y), g,
    fun x y => let ⟨a, b, c, e⟩ := i x y; ⟨short_iff.1 a, fun n m => ⟨coded_iff.1 b n m, coded_iff.1 c n m, fun c z => typed_iff.1 e c z n m⟩⟩, (if_neg z).ge⟩
end

/-- The words of layer i. Those of dense tiles lie by part and group. -/
def inLayer (H : String → Vec ℤ) (i : ℕ) (name : String) : Vec ℤ := let x := H s!"layer{i}/wide/{name}"; let mask := H s!"mask/layer{i}/wide/dense_groups"; let live := (total mask.size mask).toNat
  if name ∈ ["peaks", "curve", "half_silu", "grain", "farthest"] ∧ live ≠ 0 then ⟨x.size, fun g => x (g / live * mask.size + g % live)⟩ else x
def layerOk (H : String → Vec ℤ) (sizes : ℕ × ℕ × ℕ) (rope : Bool → RoPE) (d m : ℕ) (ω η : ℤ) : List Block → Bool
  | [.attention A, .tiledMLP M] => (A.heads = sizes.1 ∧ M.experts = sizes.2.1 ∧ M.expert_tiles = sizes.2.2 ∧ ∀ R ∈ A.pos, ∃ a, R.written = (rope a).written) ∧ 0 ≤ A.aside H ∧ M.ok H d ω η (A.aside H) ∧ A.ok H d m ω η
  | _ => false
def sizesOf : List (List Block) → ℕ × ℕ × ℕ | [.attention A, .tiledMLP M] :: _ => (A.heads, M.experts, M.expert_tiles) | _ => 0
def ropesOf (layers : List (List Block)) : RoPE × RoPE := let all := layers.flatten.filterMap fun | .attention A => A.pos | _ => none
  let first := all.headD ⟨0, 0⟩; (first, (all.find? (·.written ≠ first.written)).getD ⟨0, 0⟩)
/-- H has the committed words by their names. -/
def boundsOk (N : Network scheme) (H : String → Vec ℤ) : Bool := have E : Ends := N.ends; have d := E.d_model; have m := 32 * ((E.context + 31) / 32)
  have z := sizesOf N.layers; have R := ropesOf N.layers; have ω := H "model/wide" 0; have η := H "model/half_root" 0
  (E.bias_block < d / 512 ∧ (z.1 ∈ Icc 1 128 ∧ 2 ∣ z.1) ∧ z.2.1 ∈ Icc 1 256 ∧ z.2.2 ∈ Icc 1 64 ∧ N.layers ≠ []) ∧
  (RootsFit d ω η ∧ E.embedding_norm.ok 1 40 (4227200 * ω) (H "start/wide/longest" 0) ∧ endsOk E.vocab d d E.embedding E.head E.unused E.logit_scale (4096 * ((ω + 27649) ^ 2 + 2 ^ 25)) (H "model/head_cap" 0)) ∧
  (∀ a, (cond a R.1 R.2).ok m (2 ^ 14)) ∧ ∀ x ∈ N.layers.zipIdx, layerOk (inLayer H x.2) z (cond · R.1 R.2) d m ω η x.1
theorem inBounds_ok {N H} (h : boundsOk N H) : InBounds N := by
  obtain ⟨⟨a, b, c, d, e⟩, ⟨f, g, i⟩, j, k⟩ := of_decide_eq_true h
  refine ⟨_, _, _, _, _, _, ⟨a, b, c, d, e, fun x => (RoPE.of (j x)).1⟩, ⟨f, ends_of i, RMSNorm.of g⟩, fun layer m => ?_⟩
  obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m; have := k (_, n) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem l))
  unfold layerOk at this; split at this; swap; · cases this
  obtain ⟨p, q, r, s⟩ := of_decide_eq_true this; exact ⟨_, _, ‹_›, p, _, _, q, Attention.of s, TiledMLP.of r⟩
/-- With the words under "helpers". Untrusted. -/
def helpers (s : Store) (j : Lean.Json) : Except String (String → Vec ℤ) := do
  let all ← j.getObjVal? "helpers"; let words ← (← all.getObj?).toList.mapM fun (name, _) => (name, ·) <$> Loaded.one s all name 1
  let H := Std.HashMap.ofList words; return (H.getD · 0)
def inRange (N : Network scheme) (s : Store) (j : Lean.Json) : Except String Bool := boundsOk N <$> helpers s j
end KL.Eval.General
