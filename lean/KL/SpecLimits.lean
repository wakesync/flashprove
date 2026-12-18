-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecLimits.lean: marks of clamps, which hashed words add up (spec/ENDS.md; functions/ends/limits.py). -/
import KL.SpecLayout
namespace KL.Spec
open Finset Function
/-- What each word adds on a row, as the rules read it and as a function. It is 0 where no clamp acts. -/
structure Limits where
  ticks : ℕ := 0
  marks : Batch → ℕ → Ex := fun _ _ => 0
  held : Tensors → (ℕ → ℕ → ℤ) → (tick row : ℕ) → ℤ := 0
/-- **What a body owes for its marks**, under the premises of Body.Packs. -/
def Limits.Told (X : Limits) (M : Body) (B : Batch) : Prop := X.ticks ≤ 256 ∧ ∀ L W (u : ℕ → ℕ → ℤ) e n, B.admits L → Ok e → Based (M.data B ++ B.layout L) W → M.Format W.weights → (M.rules B).Hold W → n ≤ 32 * B.spans →
  (∀ t < n, ∀ c ≤ M.channel.top, W embedded [e B.card, e B.slot, t, c] = u t c ∧ |u t c| ≤ (M.most : ℤ)) →
  let t := (radix [B.span, pos]).val e; let o := B.start L (e B.card) (e B.slot) t; let v r := u (o + r); t < n → ∀ k < X.ticks,
    (X.marks B k).val W e = X.held W.weights v k (t - o) ∧ 0 ≤ X.held W.weights v k (t - o) ∧ X.held W.weights v k (t - o) < 2 ^ 107
theorem Limits.told_none (M B) : Limits.Told {} M B := ⟨Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h⟩
/-- Counts as digits of one number, with these place values. The axes d and d' differ in name only. -/
def digits (places : List ℤ) (d : Var) (c : Ex) : Ex := .sum d (.total ((List.range places.length).map fun j => .tie (var d) (num j) * .num (places.getD j 0)) * c)
def inPlaces (places : List ℤ) (c : ℕ → ℤ) : ℤ := ∑ j ∈ range places.length, places.getD j 0 * c j
/-- Place values when the last of the binary axes counts slowest. -/
def mirrored (base bits : ℕ) : List ℤ := (List.range (2 ^ bits)).map fun j => base ^ ∑ k ∈ range bits, j / 2 ^ k % 2 * 2 ^ (bits - 1 - k)
end KL.Spec
