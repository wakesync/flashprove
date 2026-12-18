-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Draw2.lean: a vector of 64-bit items, split into its keys and its low bits.
After Theory/Cube/TksEq, TksDom and TksSeed, with items of 64 bits.
-/
import Theory.Cube.TksFour

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube Cube.Par
open scoped Classical

instance instNonemptyFin64 : Nonempty (Fin (2 ^ 64)) := ⟨⟨0, by positivity⟩⟩

section Seed

/-- A vector of items is its keys2 and its low bits. -/
def itemsSplit2 (n : ℕ) : (Fin n → Fin (2 ^ 64)) ≃ (Fin n → Fin (2 ^ 63)) × (Fin n → Bool) :=
  (Equiv.arrowCongr (Equiv.refl _) (itemSplit 63)).trans (Equiv.arrowProdEquivProdArrow _ _ _)

end Seed

end Cube2
