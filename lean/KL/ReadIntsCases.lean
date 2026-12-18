-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadIntsCases.lean: the range rules of int_transformer as a frame has them, by the context. -/
import KL.EvalBoundsTransformer
namespace KL.Eval.Int
open Finset
def rowsFor (context : ℕ) : ℕ := if context ≤ 1024 then 1024 else 8192
def Attention.Fixed (A : Attention) (context : ℕ) : Prop :=
  A = { A with
    qkv := fixedLinear, firstKv := .int 23, out := .int 10
    qShift := 24, kShift := 24, vShift := 8, v := ⟨15, 6, .none⟩
    qSpectralBound := .implied, kSpectralBound := .implied
    softmax := ⟨.exp16 17, if context ≤ 8192 then none else some
      ⟨8192, 2048, (List.range 23).map fun e => 2 ^ (22 - e), 22, 5⟩⟩
    pvShift := if context ≤ 1024 then 40 else 43
    minReciprocal := if context ≤ 1024 then 0 else 18
    norm := ⟨A.norm.eps, 122880, 29, ⟨14, 5, .none⟩, .code11x2, none⟩ }
def Shared.rope (S : Shared) (context : ℕ) : RoPE :=
  let a : ℕ := (S.amplitude 0 / 2 ^ 31).toNat
  ⟨.recurrence ((List.range 64).map S.turn)
    (if ∀ p ∈ range 64, S.amplitude p = 2 ^ 31 * (a : ℤ) then .inl a
      else .inr ((List.range 64).map S.amplitude)),
    if context ≤ 8192 then none else some 8192⟩
def Shared.Fits (S : Shared) (E : Ends) : Prop :=
  let n := rowsFor E.context
  (S.kvHeads ∈ Icc 1 32 ∧ S.ratio ∈ Icc 1 16 ∧
    S.experts ≤ 512 ∧ S.expertGroups ≤ 64) ∧
  RootsFit E.dModel S.ω S.ρ ∧ IsUnsigned 14 S.τ ∧
  ∀ p < 64, RotationFits n (S.turn p) (S.amplitude p) ∧ ∀ t < n,
    let z := angles n (S.turn p) (S.amplitude p) t
    z.1 ^ 2 + z.2 ^ 2 ≤ S.τ ^ 2
def Attention.Placed (A : Attention) (S : Shared) (context : ℕ) : Prop :=
  (A.kvHeads = S.kvHeads ∧ A.heads = S.kvHeads * S.ratio) ∧
  (A.pos = none ∨ A.pos = some (S.rope context)) ∧
  A.temperature = (if 8192 < context ∧ A.pos = none ∧ S.late
    then some ⟨8192, 1⟩ else none) ∧
  if context ≤ 8192 then A.mask = none
  else A.mask = some 8192 ∨ A.mask = none ∧ A.pos = none
def Attention.Fits (A : Attention) (W : AttentionWeights) (H : Helpers)
    (S : Shared) (E : Ends) : Prop :=
  let (D, n, T) := (E.dModel, rowsFor E.context, A.softmax.curve.at)
  ((∀ x ∈ [(A.heads, W.q), (A.kvHeads, W.k), (A.kvHeads, W.v)],
      A.qkv.weights.Holds (128 * x.1) (3 * D) x.2) ∧
    A.out.Holds D (128 * A.heads) W.out ∧
    (∀ k < 128 * A.kvHeads,
      A.firstKv.Has (W.firstK k) ∧ A.firstKv.Has (W.firstV k)) ∧
    ∀ x ∈ [(22, A.scoreScale), (22, A.outScale), (90, A.norm.eps), (44, H.κ),
      (16, H.μ), (14, H.ϱ), (15, H.π)], IsUnsigned x.1 x.2) ∧
  (H.κ * ((S.ρ + 13826) ^ 2 + 9770 * D) ≤ (1024 * maxSum) ^ 2 ∧
    maxSum ^ 2 ≤ H.μ * H.κ ∧ (if A.pos.isSome then S.τ else 1) ≤ H.ϱ) ∧
  ((∀ j < A.kvHeads,
      HeadFits H D W.k W.firstK A.kScale j (H.kRadius j) (H.kLength j)) ∧
    ∀ k < 128 * A.kvHeads, gaugedInner gaugeOfThree D (W.v k) (W.v k) ≤ H.κ) ∧
  ∀ h < A.heads,
    let m := A.pvScale.getD h 0
    (HeadFits H D W.q 0 A.qScale h (H.qRadius h) (H.qLength h) ∧
      A.scoreScale * H.qLength h * H.kLength (h % A.kvHeads) ≤ 2 ^ 34 - 256 ∧
      IsUnsigned 44 m ∧ A.minReciprocal * n * T 0 ≤ m ∧
      ∀ x : ℕ, x ≤ 2 ^ 22 → m + n / 2 * T x < 2 ^ (A.pvShift - 14) * H.π) ∧
    (8192 < E.context → A.pos = none →
      H.qRadius h * 2764 < (H.qLength h - 10) * 2 ^ 35 ∧ ∀ c < 64,
        (A.qScale.getD h []).getD c 0 * 2764 * (maxSum + 1) < 32638 * 2 ^ 35)
/-- The frame's tables are as long as the model's. -/
def Level (context : ℕ) : Prop := rowsFor context = positions (8192 < context) context
theorem even_of {c} (h : c ∈ [1024, 8191, 2 ^ 14, 2 ^ 15, 2 ^ 16, 2 ^ 17]) : Level c := by revert c; unfold Level; decide
def Attention.Cased (A : Attention) (c : ℕ) : Prop := A.softmax.blockwise.isSome = decide (8192 < c) ∧ A.pvShift = (if c ≤ 1024 then 40 else 43) ∧ A.minReciprocal = if c ≤ 1024 then 0 else 18
variable {A : Attention} {S : Shared} {E : Ends} {c : ℕ}
theorem flip {α} (a b : α) : (if decide (8192 < c) = true then a else b) = if c ≤ 8192 then b else a := by by_cases h : c ≤ 8192 <;> simp [h, not_lt.2, not_le.1]
theorem rope_eq : S.rotary (8192 < c) = S.rope c := by simp only [Shared.rotary, Shared.rope, flip]
theorem fixed_iff : A.Fixed c ↔ A.HasFixedFields (8192 < c) ∧ A.Cased c := by
  cases A; simp only [Attention.Fixed, Attention.HasFixedFields, Attention.Cased, Attention.mk.injEq, flip, true_and]
  constructor
  · rintro ⟨a, b, d, e, f, g, h, i, rfl, k, m, l, n⟩; exact ⟨⟨a, b, d, e, f, g, h, i, rfl, l, n⟩, by split <;> simp <;> omega, k, m⟩
  · rintro ⟨⟨a, b, d, e, f, g, h, i, o, l, n⟩, -, k, m⟩; exact ⟨a, b, d, e, f, g, h, i, o, k, m, l, n⟩
theorem placed_iff : A.Placed S c ↔ A.Agrees S (8192 < c) := by unfold Attention.Placed Attention.Agrees; rw [rope_eq, flip]; simp only [decide_eq_true_eq]
theorem shared_iff (e : Level E.context) : S.Fits E ↔ S.InBounds E (8192 < E.context) := by unfold Shared.Fits Shared.InBounds; rw [e]
theorem fits_iff {W H} (e : Level E.context) : A.Fits W H S E ↔ A.InBounds W H S E (8192 < E.context) := by unfold Attention.Fits Attention.InBounds; rw [e]; simp only [decide_eq_true_eq]
end KL.Eval.Int
namespace KL.Eval.Transformer
open KL.Eval.Int
def CommitAt (N : Network scheme) : Prop :=
  let E : WeightedEnds := N.ends
  N.layers ≠ [] ∧ ∃ S : Shared, S.Fits E.toEnds ∧ E.Fits S.ω ∧
    ∀ layer ∈ N.layers, ∃ A W B mlp router experts, ∃ H : Helpers,
      layer = [.attention A W, .feedForward B mlp router experts] ∧
      (A.Fixed E.context ∧ A.Shaped ∧ A.Placed S E.context) ∧
      A.Fits W H S E.toEnds ∧ B.Fits mlp router experts H S E.dModel ∧
      LengthsFit A B H S.ω
variable {N : Network scheme} (e : Level N.ends.context)
include e
theorem CommitAt.bounds : CommitAt N → CommitBounds N := fun ⟨a, S, b, c, l⟩ => ⟨a, _, S, (shared_iff e).1 b, c, fun x m =>
  let ⟨A, W, B, p, q, r, H, u, ⟨f, g, h⟩, k, z⟩ := l x m; ⟨A, W, B, p, q, r, H, u, ⟨(fixed_iff.1 f).1, g, placed_iff.1 h⟩, (fits_iff e).1 k, z⟩⟩
theorem CommitBounds.at (cased : ∀ x ∈ N.layers, ∀ A W B p q r, x = [.attention A W, .feedForward B p q r] → A.Cased N.ends.context) : CommitBounds N → CommitAt N := fun ⟨a, chunked, S, b, c, l⟩ => by
  obtain rfl : chunked = decide (8192 < N.ends.context) := by
    obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil _ a; obtain ⟨_, _, _, _, _, _, _, u, ⟨f, -⟩, -⟩ := l x m
    rw [← (cased x m _ _ _ _ _ _ u).1, f]; cases chunked <;> rfl
  exact ⟨a, S, (shared_iff e).2 b, c, fun x m => let ⟨A, W, B, p, q, r, H, u, ⟨f, g, h⟩, k, z⟩ := l x m
    ⟨A, W, B, p, q, r, H, u, ⟨fixed_iff.2 ⟨f, cased x m _ _ _ _ _ _ u⟩, g, placed_iff.2 h⟩, (fits_iff e).2 k, z⟩⟩
end KL.Eval.Transformer
