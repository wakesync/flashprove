-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CondHidden.lean: a class's format, as plain conditions. From an earlier text of ../lean-spec. -/
import KL.CondClass
noncomputable section
open Finset
open scoped Classical
namespace Conditions
def roundedProduct (k : ℕ) (a b : GaussianInt) : GaussianInt :=
  ⟨rounded (a * b).re k, rounded (a * b).im k⟩
def pairOfTable (W : Tensors) (name : String) (index : List ℕ) :
    GaussianInt :=
  ⟨W 0 (name ++ "cos") index, W 0 (name ++ "sin") index⟩
def TurnsEvenly (W : Tensors) (table : String) (pair : List ℕ)
    (m : ℕ) : Prop :=
  let T (t : ℕ) := pairOfTable W table (t :: pair)
  let B (u : ℕ) := pairOfTable W (table ++ "within_") (u :: pair)
  let S := pairOfTable W (table ++ "step_") pair
  let A (s : ℕ) := pairOfTable W (table ++ "span_") (s :: pair)
  let Within (b : ℕ) (z : GaussianInt) :=
    z.re ∈ Set.Ico (-2 ^ b) (2 ^ b) ∧ z.im ∈ Set.Ico (-2 ^ b) (2 ^ b)
  ((∀ u < 32, Within 47 (B u)) ∧ Within 47 S ∧
    ∀ s < m / 32, Within 46 (A s)) ∧
  ((B 0 = 0 ∨ B 0 = 2 ^ 46) ∧ (A 0).im = 0 ∧ (B 0).re ≤ 64 * (A 0).re ∧
    (B 1).norm - (B 0).norm ∈ Set.Ico (-2 ^ 48) (2 ^ 48)) ∧
  (∀ u < 31, B (u + 1) = roundedProduct 46 (B u) (B 1)) ∧
  S = roundedProduct 46 (B 31) (B 1) ∧
  (∀ s < m / 32 - 1, A (s + 1) = roundedProduct 46 (A s) S) ∧
  ∀ s < m / 32, ∀ u < 32, T (32 * s + u) = roundedProduct 77 (A s) (B u)
def Wide.HasWindow (W : Tensors) (i n m : ℕ) : Prop :=
  ∀ a < m / 32, ∀ b < 64, W i "wide/words/far" [a, b] =
    if 32 + n ≤ 32 * a + b then 11456042155 else 0
/-- The tables that the class has. -/
def HasRegularPositions (ints wide windows : Prop) (layers : ℕ) (W : Tensors) (m least : ℕ) : Prop :=
  (∀ k < 64, (ints → TurnsEvenly W "words/" [k] m) ∧ (wide → ∀ a < 2, ∀ y < 2, TurnsEvenly W "wide/words/" [a, y, k] m)) ∧
  (windows → ∀ i < layers, ∃ n ≥ min least m, Wide.HasWindow W (i + 1) n m)
end Conditions
