-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRangeTransformer.lean: a test for the range rules of int_transformer. -/
import KL.EvalRangeKit
import KL.EvalBoundsTransformer
import KL.EvalRunTransformer
namespace KL.Eval.Int
open Finset
instance (f : Format) (x) : Decidable (f.Has x) := by cases f <;> unfold Format.Has <;> infer_instance
def Format.ends : Format → ℤ × ℤ | int b => (-2 ^ (b - 1), 2 ^ (b - 1) - 1) | uint b => (0, 2 ^ b - 1) | bytes n => ((-128) * ((256 ^ n - 1) / 255), 127 * ((256 ^ n - 1) / 255)) | range low high => (low, high)
theorem Format.has_iff {f : Format} {x} : f.Has x ↔ f.ends.1 ≤ x ∧ x ≤ f.ends.2 := by cases f <;> simp [Has, ends, IsSigned, IsUnsigned, InBytes]
def Format.ok (f : Format) (rows columns : ℕ) (M : Mat ℤ) : Bool := have low := f.ends.1; have high := f.ends.2; each rows fun r => have x := M r; upTo columns fun c => have y := x c; low ≤ y ∧ y ≤ high
@[simp] theorem Format.ok_iff {f : Format} {r c M} : f.ok r c M ↔ f.Holds r c M := by simp [ok, Holds, has_iff]
def groups : Activation → Option ℕ | .piecewise _ l => l.length | _ => none
instance (A : Attention) : Decidable A.Shaped := decidable_of_iff ((A.kvHeads ∣ A.heads ∧ A.pvScale.length = A.heads) ∧ ∀ x ∈ [(A.heads, A.qScale, A.qSpectralBound), (A.kvHeads, A.kScale, A.kSpectralBound)],
    (x.2.1.length = x.1 ∧ ∀ row ∈ x.2.1, row.length = 64) ∧ (match x.2.2 with | .given l => l.length | _ => x.1) = x.1)
  (and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => by cases x.2.2 <;> simp)
instance (M : MLP) : Decidable M.Shaped := decidable_of_iff (128 ∣ M.hidden ∧ M.gateScale.length = M.hidden / 128 ∧ M.downScale.length = M.hidden / 128 ∧ ∀ n ∈ groups M.act, n = M.hidden / 128)
  (by unfold MLP.Shaped; cases M.act <;> simp [groups])

/-! ## keygen -/
def ByteCode.bars : ByteCode → List (List ℤ × ℤ)
  | code10x2 => [([1, 4], 121)] | code9x3 => [([2, 3, 4], 225)] | code11x2 => [([5, -4], 121)] | code11x3 => [([1, -1, 0], 12), ([-3, 7, -3], 20)]
def ByteCode.straight (code : ByteCode) (d τ : ℕ) (u : ℕ → ℤ) : Bool := code.bars.all fun x => have y := gauged [x.1] code.outputs (code.places d) u 0; dot (code.places d) y y ≤ code.places d * x.2 * τ ^ 2
theorem ByteCode.straight_of {code : ByteCode} {d τ u} (h : code.straight d τ u) : code.Straight d τ u := fun x m => by
  have := of_decide_eq_true (List.all_eq_true.1 h x (by cases code <;> exact m)); simp only [sq]; simpa only [sq] using! this
def CodedLinear.ok (C : CodedLinear) (N : RMSNorm) (d τ rows : ℕ) (M : Mat ℤ) : Bool := have cap := C.cap N d; have n := N.code.places d
  C.weights.ok rows (N.code.outputs * n) M && each rows fun r => have u := M r; have y := gauged N.code.gauge.1 N.code.outputs n u
    decide (inner N.code.outputs n y y ≤ cap) && (!C.nonlinearityBound || N.code.straight d τ u)
theorem CodedLinear.takes_of {C : CodedLinear} {N d τ rows M} (h : C.ok N d τ rows M) : C.Takes N d τ rows M := by
  simp only [ok, Bool.and_eq_true, Format.ok_iff, each_iff, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, fun r l => ⟨(h.2 r l).1, fun k => ByteCode.straight_of ((h.2 r l).2.resolve_left (by simp [k]))⟩⟩
def SpectralBound.ok (B : SpectralBound) (h : ℕ) (M : Unit → Mat ℤ) : Bool := match B with
  | .given bounds => have b := (bounds.foldl max 0).toNat.size; have M := M (); have top := bounds.getD h 0 ^ 2 - 2 ^ (b + 11)
    have R := cholesky 128 (mat 128 128 fun x y => (if x = y then top + 2 ^ b else 0) - M x y); have most : ℤ := 128 ^ ((b + 8) / 7) - 2 ^ b
    upTo 128 fun x => upTo 128 fun y => have e := (if x = y then top else 0) - M x y - dot 128 (R x) (R y); (-2 ^ b ≤ R x y ∧ R x y < most) ∧ -2 ^ (b + 4) ≤ e ∧ e < 2 ^ (b + 4)
  | _ => true
theorem SpectralBound.holds_of {B : SpectralBound} {h M} {K : ℕ → ℕ → ℤ} (k : B.ok h M) (e : ∀ x y, K x y = M () x y) : B.Holds h K := by
  rintro l rfl; simp only [ok, upTo_iff, decide_eq_true_eq] at k; generalize cholesky _ _ = R at k
  exact ⟨(R · ·), fun x a y b => by rw [e]; exact k x a y b⟩
/-- The matrix of a head. -/
def scaled (G : List (List ℤ)) (b n : ℕ) (often : ℤ) (scale : List (List ℤ)) (M : Mat ℤ) (first : ℕ → ℤ) (h : ℕ) : Mat ℤ := have g := gram G b n M (128 * h); have s := vec 128 fun x => (scale.getD h []).getD (x % 64) 0
  mat 128 128 fun x y => s x * s y * (often * g x y + first (128 * h + x) * first (128 * h + y))
def Attention.ok (A : Attention) (W : AttentionWeights) (before : RMSNorm) (d : ℕ) : Bool := have c := before.code
  have matrix := scaled c.gauge.1 c.outputs (c.places d) (-(-(A.qkv.maxSum : ℤ) ^ 2 / A.qkv.cap before d))
  (A.qkv.ok before d 1 (128 * A.heads) W.q && A.qkv.ok before d 1 (128 * A.kvHeads) W.k && A.qkv.ok before d 1 (128 * A.kvHeads) W.v) && (upTo (128 * A.kvHeads) fun n => A.firstKv.Has (W.firstK n) ∧ A.firstKv.Has (W.firstV n)) &&
  A.out.ok d (128 * A.heads) W.out && (each A.heads fun h => A.qSpectralBound.ok h fun _ => matrix A.qScale W.q 0 h) && each A.kvHeads fun h => A.kSpectralBound.ok h fun _ => matrix A.kScale W.k W.firstK h
theorem Attention.takes_of {A : Attention} {W N d} (h : A.ok W N d) : A.Takes W N d := by
  simp only [ok, Bool.and_eq_true, Format.ok_iff, each_iff, upTo_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, g⟩, k⟩ := h
  exact ⟨⟨CodedLinear.takes_of a, CodedLinear.takes_of b, CodedLinear.takes_of c⟩, e, fun i l => SpectralBound.holds_of (g i l) fun _ _ => rfl, fun i l => SpectralBound.holds_of (k i l) fun _ _ => rfl, f⟩
def MLP.ok (M : MLP) (W : MLPWeights) (before : RMSNorm) (d : ℕ) : Bool := M.gateUp.ok before d 1 M.hidden W.gate && M.gateUp.ok before d 1 M.hidden W.up && M.down.ok d M.hidden W.down
theorem MLP.takes_of {M : MLP} {W N d} (h : M.ok W N d) : M.Takes W N d := by
  simp only [ok, Bool.and_eq_true, Format.ok_iff] at h; exact ⟨CodedLinear.takes_of h.1.1, CodedLinear.takes_of h.1.2, h.2⟩

/-! ## commit_proof -/
theorem cells_coarse (C : CellCurve) {x : ℤ} (h : 0 < x) : C.at 17 x = C.at 17 (2 ^ 11 * ((x - 1) / 2 ^ 11) + 1) := by
  unfold CellCurve.at; simp only [add_sub_cancel_right]
  rw [show 2 ^ 11 * ((x - 1) / 2 ^ 11) / 2 ^ 17 = (x - 1) / 2 ^ 17 by omega, if_neg h.ne', if_neg (by omega)]
  have a (k : ℤ) : (x - 1 - 2 ^ 17 * k) / 2 ^ (17 - 6) = (2 ^ 11 * ((x - 1) / 2 ^ 11) - 2 ^ 17 * k) / 2 ^ (17 - 6) := by omega
  have b (k : ℤ) : ((x - 1) % 2 ^ 17 + 2 ^ 17 * k) / 2 ^ (17 - 6) = (2 ^ 11 * ((x - 1) / 2 ^ 11) % 2 ^ 17 + 2 ^ 17 * k) / 2 ^ (17 - 6) := by omega
  cases C.units[((x - 1) / 2 ^ 17).toNat]? <;> simp only [Option.elim, a, b]
def points (q : ℕ) : ℤ := (ExpTable.exp16 17).at (if q = 0 then 0 else 2 ^ 11 * (q - 1) + 1)
@[noinline] def peak : ℤ := (List.range 2049).foldl (max · <| points ·) 0
theorem le_peak (h : upTo 2049 (points · ≤ peak)) (x : ℕ) (l : x ≤ 2 ^ 22) : (ExpTable.exp16 17).at x ≤ peak := by
  simp only [upTo_iff, decide_eq_true_eq] at h; rcases x with _ | x; · exact h 0 (by omega)
  have := h (x / 2 ^ 11 + 1) (by omega); simp only [points, ExpTable.at] at this ⊢; rw [cells_coarse _ (by omega)]
  simpa using this
instance (A : Attention) (c) : Decidable (A.HasFixedFields c) := by unfold Attention.HasFixedFields; infer_instance
instance (A : Attention) (S c) : Decidable (A.Agrees S c) := by unfold Attention.Agrees; infer_instance
def Shared.ok (S : Shared) (E : Ends) (chunked : Bool) : Bool := decide ((S.kvHeads ∈ Icc 1 32 ∧ S.ratio ∈ Icc 1 16 ∧ S.experts ≤ 512 ∧ S.expertGroups ≤ 64) ∧ RootsFit E.dModel S.ω S.ρ ∧ IsUnsigned 14 S.τ) &&
  each 64 fun p => turnOk (positions chunked E.context) (S.turn p) (S.amplitude p) S.τ
theorem Shared.fits_of {S : Shared} {E c} (h : S.ok E c) : S.InBounds E c := by
  simp only [ok, Bool.and_eq_true, each_iff, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2.1, h.1.2.2, fun p l => turn_of (h.2 p l)⟩
def headOk (H : Helpers) (D : ℕ) (M : Mat ℤ) (f : ℕ → ℤ) (scale : List (List ℤ)) (h : ℕ) (r ℓ : ℤ) : Bool :=
  decide (IsUnsigned 40 r ∧ IsUnsigned 22 ℓ ∧ r * H.ϱ < 2 ^ 24 * (ℓ - 10)) && (upTo 64 fun c => have s := (scale.getD h []).getD c 0; IsUnsigned 16 s ∧ s * (11172288 * H.ϱ + 1) < 32638 * 2 ^ 24) &&
  (upTo 128 fun x => squared gaugeOfThree D (M (128 * h + x)) ≤ H.κ) && have A := scaled gaugeOfThree 3 D H.μ scale M f h; radiusOk A r (radiusRoot A r)
theorem head_of {H D M f scale h r ℓ} (k : headOk H D M f scale h r ℓ) : HeadFits H D M f scale h r ℓ := by
  simp only [headOk, Bool.and_eq_true, upTo_iff, decide_eq_true_eq, squared_eq] at k
  obtain ⟨⟨⟨⟨a, b, c⟩, d⟩, e⟩, g⟩ := k
  refine ⟨⟨a, b, fun c l => (d c l).1⟩, fun x m => ?_, radius_of (fun x m y n => ?_) g, c⟩ <;> simp only [mem_product, mem_range] at m
  · exact ⟨e _ (by omega), (d _ m.2).2⟩
  · simp only [mem_product, mem_range] at n; simp only [scaled, mat_get, vec_get, Nat.mul_add_mod, Nat.mod_eq_of_lt m.2, Nat.mod_eq_of_lt n.2]; rfl
def Attention.fits (A : Attention) (W : AttentionWeights) (H : Helpers) (S : Shared) (E : Ends) (chunked : Bool) : Bool := have D := E.dModel; have n := positions chunked E.context
  (([(A.heads, W.q), (A.kvHeads, W.k), (A.kvHeads, W.v)].all fun x => A.qkv.weights.ok (128 * x.1) (3 * D) x.2) && A.out.ok D (128 * A.heads) W.out && (upTo (128 * A.kvHeads) fun k => A.firstKv.Has (W.firstK k) ∧ A.firstKv.Has (W.firstV k)) &&
    decide ((∀ x ∈ [(22, A.scoreScale), (22, A.outScale), (90, A.norm.eps), (44, H.κ), (16, H.μ), (14, H.ϱ), (15, H.π)], IsUnsigned x.1 x.2) ∧
      H.κ * ((S.ρ + 13826) ^ 2 + 9770 * D) ≤ (1024 * maxSum) ^ 2 ∧ maxSum ^ 2 ≤ H.μ * H.κ ∧ (if A.pos.isSome then S.τ else 1) ≤ H.ϱ)) &&
  (upTo A.heads fun h => have m := A.pvScale.getD h 0
    (A.scoreScale * H.qLength h * H.kLength (h % A.kvHeads) ≤ 2 ^ 34 - 256 ∧ IsUnsigned 44 m ∧ A.minReciprocal * n * points 0 ≤ m ∧ m + n / 2 * peak < 2 ^ (A.pvShift - 14) * H.π) ∧
      (chunked → A.pos = none → H.qRadius h * 2764 < (H.qLength h - 10) * 2 ^ 35 ∧ ∀ c < 64, (A.qScale.getD h []).getD c 0 * 2764 * (maxSum + 1) < 32638 * 2 ^ 35)) &&
  (each (128 * A.kvHeads) fun k => squared gaugeOfThree D (W.v k) ≤ H.κ) &&
  (each A.kvHeads fun j => headOk H D W.k W.firstK A.kScale j (H.kRadius j) (H.kLength j)) && each A.heads fun h => headOk H D W.q 0 A.qScale h (H.qRadius h) (H.qLength h)
theorem Attention.fits_of {A : Attention} {W H S E c'} (p : upTo 2049 (points · ≤ peak)) (T : A.softmax.curve = .exp16 17) (k : A.fits W H S E c') : A.InBounds W H S E c' := by
  simp only [fits, Bool.and_eq_true, each_iff, upTo_iff, decide_eq_true_eq, squared_eq, List.all_eq_true, Format.ok_iff] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d, e⟩, f⟩, g⟩, i⟩, j⟩ := k
  unfold InBounds; rw [T]
  refine ⟨⟨a, b, c, d⟩, e, ⟨fun x l => head_of (i x l), g⟩, fun h l => ⟨⟨head_of (j h l), (f h l).1.1, (f h l).1.2.1, (f h l).1.2.2.1, fun x m => lt_of_le_of_lt ?_ (f h l).1.2.2.2⟩, (f h l).2⟩⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left (le_peak p x m) (by positivity)) _
def coefs (M : MLP) (g j k : ℕ) : ℤ := match M.act with | .piecewiseBits _ c => ((c.getD g []).getD j []).getD k 0 | _ => 0
def MLP.fits (M : MLP) (curve : ℕ → ℤ) (aid : ℕ → ℤ × ℤ × ℤ) : Bool :=
  decide (M.Shaped ∧ M = { M with gateUp := fixedLinear, shift := 22, down := .int 10
                                  act := .piecewiseBits fixedSteps ((List.range (M.hidden / 128)).map fun g => (List.range 3).map fun j => (List.range 43).map (coefs M g j)) }) &&
  each (M.hidden / 128) fun g => decide (IsUnsigned 22 (M.downScale.getD g 0)) && activationOk (coefs M g) (M.gateScale.getD g 0) (curve g) (aid g).1 (aid g).2.1 (aid g).2.2
theorem MLP.fits_of {M : MLP} {c a} (h : M.fits c a) : M.Fits c := by
  simp only [fits, Bool.and_eq_true, each_iff, decide_eq_true_eq] at h; exact ⟨h.1.1, _, h.1.2, fun g l => ⟨(h.2 g l).1, activation_of (h.2 g l).2⟩⟩
def MLP.short (M : MLP) (W : MLPWeights) (D : ℕ) (κ : ℤ) : Bool := M.down.ok D M.hidden W.down && [W.gate, W.up].all fun X => M.gateUp.weights.ok M.hidden (2 * D) X && each M.hidden fun n => squared gaugeOfTwo D (X n) ≤ κ
@[simp] theorem MLP.short_iff {M : MLP} {W D κ} : M.short W D κ ↔ M.Short W D κ := by simp only [short, Short, Bool.and_eq_true, each_iff, decide_eq_true_eq, squared_eq, List.all_eq_true, Format.ok_iff]
/-- The helpers of a layer, with those that single rules ask for. -/
structure Aid extends Helpers where
  longest : ℤ
  (steps expertSteps : ℕ → ℤ × ℤ × ℤ)
def FeedForward.fits (B : FeedForward) (W : MLPWeights) (router : Mat ℤ) (experts : Vec MLPWeights) (H : Aid) (S : Shared) (D : ℕ) : Bool :=
  decide ((IsUnsigned 44 H.κ' ∧ H.κ' * ((S.ρ + 15362) ^ 2 + 225 * D) ≤ (1024 * maxSum) ^ 2) ∧ ∃ p ∈ Icc 1 4, ∃ g ∈ Icc 1 64, B.mlp.hidden = 128 * (p * g)) && B.mlp.fits H.curve H.steps && B.mlp.short W D H.κ' &&
  B.routed.all fun R => decide (R = ⟨S.experts, .int 16, .sigmoid11 32, R.expert⟩ ∧ 0 < S.experts ∧ R.expert.hidden = 128 * S.expertGroups ∧ 0 < S.expertGroups) &&
    R.router.ok R.experts D router && R.expert.fits H.expertCurve H.expertSteps && upTo R.experts fun e => R.expert.short (experts e) D H.κ'
theorem FeedForward.fits_of {B : FeedForward} {W r x H S D} (h : B.fits W r x H S D) : B.Fits W r x H.toHelpers S D := by
  simp only [fits, Bool.and_eq_true, upTo_iff, decide_eq_true_eq, MLP.short_iff, Format.ok_iff, Option.all_eq_true] at h
  exact ⟨h.1.1.1.1, ⟨h.1.1.1.2, MLP.fits_of h.1.1.2, h.1.2⟩, fun R m => have k := h.2 R m; ⟨k.1.1.1, k.1.1.2, MLP.fits_of k.1.2, k.2⟩⟩
def updates (B : FeedForward) (H : Helpers) (f : ℤ → ℤ) : ℤ := let part (curve : ℕ → ℤ) (M : MLP) := ∑ g ∈ range (M.hidden / 128), M.downScale.getD g 0 * f (curve g)
  part H.curve B.mlp + B.routed.elim 0 (part H.expertCurve ·.expert)
def lengthsOk (A : Attention) (B : FeedForward) (H : Aid) (ω : ℤ) : Bool := let (α, β, ε) := (A.outScale, B.residual.scale, A.norm.eps); let m : ℤ := 128 * A.heads; let N := B.residual.norm
  decide ((IsUnsigned 22 β ∧ IsUnsigned 56 H.ℓ₁ ∧ IsUnsigned 56 H.ℓ₂) ∧ 2 ^ 46 * (β + 1) * (2 ^ 15 + m * α) + 2 ^ 38 * (144 * maxSum + 1) * updates B H.toHelpers (fun _ => 1) ≤ 2 ^ 79 ∧
    2 ^ 24 * (221184 + 2 * ω) + 512 * ω * m * α * H.π ≤ H.ℓ₁ ∧ 64 * β * H.ℓ₁ + ω * updates B H.toHelpers (· * maxSum + 2 ^ 22) ≤ 64 * H.ℓ₂ ∧ (245760 ^ 2 ≤ ε ∧ H.ℓ₁ ^ 2 + ε < (2 ^ 44 - 1) ^ 2) ∧
    N = outerNorm 37 N.eps (N.residualGain.getD 0)) && normOk N.eps (N.residualGain.getD 0) 221184 53 36 H.ℓ₂ H.longest
theorem lengths_of {A B H ω} (h : lengthsOk A B H ω) : LengthsFit A B H.toHelpers ω := by
  simp only [lengthsOk, Bool.and_eq_true, decide_eq_true_eq] at h; obtain ⟨⟨a, b, c, d, e, f⟩, g⟩ := h; exact ⟨a, b, c, d, e, _, _, f, norm_of g⟩
def WeightedEnds.fits (E : WeightedEnds) (ω K L : ℤ) : Bool := let N := E.embedding.norm
  decide (E.head = ⟨.inr (.int 15), some 2078277632, E.head.scale, 11, 31⟩ ∧ E.embedding = ⟨.range (-4227200) 4226943, outerNorm 24 N.eps (N.residualGain.getD 0)⟩ ∧ E.usedTokens = usedOf E.vocab E.unused) &&
  normOk N.eps (N.residualGain.getD 0) 442368 29 17 (4227200 * ω) L && endsOk E.vocab E.dModel E.dModel E.embeddingWeights E.headWeights E.unused E.head.scale (4096 * (ω + 27649) ^ 2) K
theorem WeightedEnds.fits_of {E : WeightedEnds} {ω K L} (h : E.fits ω K L) : E.Fits ω := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1.1, ends_of h.2, ⟨_, _, h.1.1.2.1, norm_of h.1.2⟩, h.1.1.2.2⟩
end KL.Eval.Int

namespace KL.Eval.Transformer
open KL.Eval.Int
def keygenOk (N : Network scheme) : Bool := let E : WeightedEnds := N.ends; let last := normBefore N N.layers.length
  (upTo N.layers.length fun i => match N.layers[i]? with
    | some [.attention A W, .feedForward B own router experts] => decide (A.Shaped ∧ B.mlp.Shaped) && A.ok W (normBefore N i) E.dModel && B.mlp.ok own A.norm E.dModel &&
      B.routed.all fun R => decide R.expert.Shaped && R.router.ok R.experts E.dModel router && upTo R.experts fun e => R.expert.ok (experts e) A.norm E.dModel
    | _ => false) && E.embedding.weights.ok E.vocab E.dModel E.embeddingWeights && E.head.proj.elim (·.ok last E.dModel 2 E.vocab E.headWeights) (fun _ => false) &&
  (upTo E.vocab fun v => !E.unused v || have x := E.headWeights v; upTo (last.code.outputs * last.code.places E.dModel) (x · = 0)) && anglesOk N
theorem keygen_of {N} (h : keygenOk N) : KeygenBounds N := by
  simp only [keygenOk, Bool.and_eq_true, upTo_iff, Format.ok_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  refine ⟨fun i l => ?_, ⟨b, ?_, fun v l u => (d v l).resolve_left (by simp [u])⟩, angles_of e⟩
  · have := a i l; split at this; swap; · cases this
    simp only [Bool.and_eq_true, upTo_iff, Format.ok_iff, decide_eq_true_eq, Option.all_eq_true] at this
    exact ⟨_, _, _, _, _, _, ‹_›, ⟨this.1.1.1.1, Attention.takes_of this.1.1.2⟩, ⟨this.1.1.1.2, MLP.takes_of this.1.2⟩, fun R m => have k := this.2 R m; ⟨k.1.1, k.1.2, fun e l => MLP.takes_of (k.2 e l)⟩⟩
  · rcases u : N.ends.head.proj with C | _ <;> rw [u] at c; exacts [⟨C, rfl, CodedLinear.takes_of c⟩, by cases c]
/-- All helpers of a network. -/
structure Aids where
  shared : Shared
  (headCap longest : ℤ)
  layers : ℕ → Aid
def chunked (N : Network scheme) : Bool := (show List Block from N.layers.flatten).any fun | .attention A _ => A.softmax.blockwise.isSome | _ => false
def commitOk (N : Network scheme) (X : Aids) : Bool := let E : WeightedEnds := N.ends; let S := X.shared; let c := chunked N
  !N.layers.isEmpty && upTo 2049 (points · ≤ peak) && S.ok E.toEnds c && E.fits S.ω X.headCap X.longest && N.layers.zipIdx.all fun
    | ([.attention A W, .feedForward B mlp router experts], i) => have H := X.layers i
      decide (A.HasFixedFields c ∧ A.Shaped ∧ A.Agrees S c) && lengthsOk A B H S.ω && B.fits mlp router experts H S E.dModel && A.fits W H.toHelpers S E.toEnds c
    | _ => false
theorem commit_of {N X} (h : commitOk N X) : CommitBounds N := by
  simp only [commitOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨a, p⟩, b⟩, c⟩, d⟩ := h
  refine ⟨by simpa using a, _, _, Shared.fits_of b, WeightedEnds.fits_of c, fun layer m => ?_⟩
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m; have := d (layer, i) (List.mem_zipIdx_iff_getElem?.2 m); split at this; swap; · cases this
  rename_i e; cases e; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨_, _, _, _, _, _, _, rfl, this.1.1.1, Attention.fits_of p (by rw [this.1.1.1.1]) this.2, FeedForward.fits_of this.1.2, lengths_of this.1.1.2⟩
def inBounds (N : Network scheme) (X : Unit → Aids) : Bool := if (WeightedEnds.toEnds N.ends).keygen then keygenOk N else commitOk N (X ())
/-- **The test is sound**, whatever the helpers are. -/
theorem inBounds_ok {N X} (h : inBounds N X) : InBounds N := by unfold inBounds at h; unfold InBounds; dsimp only; split <;> simp only [*, if_true, if_false, Bool.false_eq_true] at h; exacts [keygen_of h, commit_of h]

/-! ## Helpers (untrusted) -/
def greatest (n : ℕ) (f : ℕ → ℤ) : ℤ := (List.range n).foldl (max · <| f ·) 0
/-- A small radius: from a guess at the largest eigenvalue up, then by halving. -/
def bestRadius (A : Mat ℤ) : ℤ := let ok r := have R := radiusRoot A r; upTo 128 fun i => 0 < R i i
  let v : Vec ℤ := (List.range 40).foldl (init := vec 128 fun i => (2 ^ 30 + i * i * 999 : ℤ)) fun (v : Vec ℤ) _ => have u := vec 128 fun x => dot 128 (A x) v; have m := greatest 128 (|u ·|) / 2 ^ 30 + 1; vec 128 (u · / m)
  let low := Int.sqrt (dot 128 v (vec 128 fun x => dot 128 (A x) v) / max 1 (dot 128 v v)); let high := ((List.range 12).map fun k => low + 2048 + low * 4 ^ k / 2 ^ 20).find? ok
  high.elim 0 fun high => ((List.range 10).foldl (fun (l, h) _ => let m := (l + h) / 2; if l + 1 < h then if ok m then (l, m) else (m, h) else (l, h)) (low, high)).2
def shared (N : Network scheme) (ω ρ τ : ℤ) : Shared := let blocks : List Block := N.layers.flatten
  let A : List Attention := blocks.filterMap fun | .attention A _ => A | _ => none; let R : Option Experts := blocks.findSome? fun | .feedForward B .. => B.routed | _ => none
  let (turn, amplitude) := (A.findSome? fun x => x.pos.bind fun | ⟨.recurrence z a, _⟩ => some (z, a) | _ => none).getD ([], .inl 0)
  ⟨A.head?.elim 0 (·.kvHeads), A.head?.elim 0 fun x => x.heads / x.kvHeads, R.elim 0 (·.experts), R.elim 0 (·.expert.hidden / 128), (turn.getD · 0), amplitude.elim (fun (a : ℕ) _ => 2 ^ 31 * a) fun l => (l.getD · 0), A.any (·.temperature.isSome), ω, ρ, τ⟩
def best (N : Network scheme) : Aids := let E : WeightedEnds := N.ends; let D := E.dModel; let c := chunked N; let n := positions c E.context
  let ω := rootUp D; let ρ := (rootUp (D + 1) + 1) / 2 - 1; let S := shared N ω ρ 0; let τ := greatest 64 (rows 64 fun p => bestTurn n (S.turn p) (S.amplitude p))
  let cap (room : ℤ) := min ((1024 * maxSum) ^ 2 / room) (2 ^ 44 - 1); let κ := cap ((ρ + 13826) ^ 2 + 9770 * D); let μ := -(-maxSum ^ 2 / κ)
  let layers := vec N.layers.length fun i => match N.layers.getD i [] with
    | [.attention A W, .feedForward B ..] => let ϱ := if A.pos.isSome then τ else 1
      let radii heads scale M first := rows heads fun h => bestRadius (scaled gaugeOfThree 3 D μ scale M first h); let q := radii A.heads A.qScale W.q 0; let k := radii A.kvHeads A.kScale W.k W.firstK
      let curves (M : MLP) := vec (M.hidden / 128) fun g => bestCurve (coefs M g) (M.gateScale.getD g 0); let own := curves B.mlp; let other := B.routed.elim own (curves ·.expert)
      let π := (greatest A.heads (A.pvScale.getD · 0) + n / 2 * peak) / 2 ^ (A.pvShift - 14) + 1; let ℓ₁ := 2 ^ 24 * (221184 + 2 * ω) + 512 * ω * (128 * A.heads) * A.outScale * π
      let H : Helpers := ⟨κ, cap ((ρ + 15362) ^ 2 + 225 * D), μ, ϱ, π, ℓ₁, 0, q, fun h => max (q h * ϱ / 2 ^ 24) (if c ∧ A.pos = none then q h * 2764 / 2 ^ 35 else 0) + 11, k, fun h => k h * ϱ / 2 ^ 24 + 11,
        (own · |>.2.2.2), (other · |>.2.2.2)⟩
      let ℓ₂ := B.residual.scale * ℓ₁ - -(ω * updates B H (· * maxSum + 2 ^ 22)) / 64; let steps (x : ℤ × ℤ × ℤ × ℤ) := (x.1, x.2.1, x.2.2.1)
      Aid.mk { H with ℓ₂ } (bestLength B.residual.norm.eps ℓ₂) (steps <| own ·) (steps <| other ·)
    | _ => ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩
  ⟨{ S with τ }, bestHead E.vocab D E.headWeights, bestLength E.embedding.norm.eps (4227200 * ω), layers⟩
/-- The committed words, by their names. -/
def Aids.read (N : Network scheme) : Reads Aids := fun s j => do
  let triples (x : Mat ℤ) (g : ℕ) := (x g 0, x g 1, x g 2)
  let layers ← (← (← j.getObjVal? "layers").getArr?).mapM fun j => Aid.mk <$> (.mk <$> field s j "cap" <*> field s j "inner_cap" <*> field s j "often" <*> field s j "root" <*> field s j "peak" <*> field s j "middle" <*> field s j "end" <*>
    field s j "q_reach" <*> field s j "q_length" <*> field s j "k_reach" <*> field s j "k_length" <*> field s j "curve" <*> field s j "routed_curve") <*> field s j "longest" <*> triples <$> field s j "steps" <*> triples <$> field s j "routed_steps"
  pure ⟨Transformer.shared N (← field s j "wide") (← field s j "half_root") (← field s j "turn"), ← field s j "head_cap", ← field s j "longest", (layers.getD · ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, 0, 0, 0⟩)⟩
/-- With the helpers in the tree, or else the best. -/
def inRange (N : Network scheme) : Reads Bool := fun s j => match j.getObjVal? "helpers" with | .ok x => (fun X => inBounds N fun _ => X) <$> Aids.read N s x | _ => pure (inBounds N fun _ => best N)
theorem inRange_ok {N s j} (h : inRange N s j = .ok true) : InBounds N := by
  unfold inRange at h; split at h; swap; · exact inBounds_ok (Except.ok.inj h)
  generalize Aids.read .. = x at h; cases x; exacts [(nomatch h), inBounds_ok (Except.ok.inj h)]
/-- ranges MEMBER -/
def rangeMain (given : List String) : IO UInt32 := do let (s, j) ← readJson given[1]!; return if ← IO.ofExcept (Load.load s j >>= (inRange · s j)) then 0 else 1
end KL.Eval.Transformer
