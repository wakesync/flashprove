-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MambaSame.lean: the lemma sum_two. -/
import KL.SpecKit
namespace KL.Mamba
open Finset
variable (w : String → List ℕ → ℤ) (u : ℕ → ℕ → ℤ) (st : ℕ → ℕ) (n g : ℕ)
def Runs : Prop := ∀ t, st t ≤ t ∧ ∀ r, st t ≤ r → r ≤ t → st r = st t
variable {w u st n g} {t h c s k : ℕ}
theorem sum_two {R} [AddCommMonoid R] (m n : ℕ) (f : ℕ → R) : ∑ a ∈ range m, ∑ b ∈ range n, f (n * a + b) = ∑ j ∈ range (n * m), f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
end KL.Mamba
