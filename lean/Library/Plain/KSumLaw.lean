-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Plain/KSumLaw.lean: the sums and products of the files of code are Mathlib's; proofs name these lemmas in their simp lists.
-/
import ThirdParty.Mathlib.KSum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Finset
@[simp] theorem KSum.sum_eq {α : Type} [AddCommMonoid α] (n : Nat) (f : Nat → α) : KSum.sum n f = ∑ i ∈ range n, f i := rfl
@[simp] theorem KSum.prod_eq {α : Type} [CommMonoid α] (n : Nat) (f : Nat → α) : KSum.prod n f = ∏ i ∈ range n, f i := rfl
