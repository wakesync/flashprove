-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TksEq.lean: pieces of a draw read off the seed: keys (item div 2), low bits, labels and cubes.
-/
import Theory.Cube.Defs

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

/-! ## Items, labels, first sums, sums -/

/-- The key of an item: its high bits. -/
def keyOf (t : ℕ) (i : Fin (2 ^ (t + 1))) : Fin (2 ^ t) :=
  ⟨i.val / 2, by have h := i.2; have h2 : 2 ^ (t + 1) = 2 ^ t * 2 := pow_succ 2 t; omega⟩

/-- The low bit of an item. -/
def bitOf (t : ℕ) (i : Fin (2 ^ (t + 1))) : Bool := decide (i.val % 2 = 1)

/-- A label from a number below 2^r: its bit q. -/
def labEquiv (r : ℕ) : Fin (2 ^ r) ≃ Lab r := finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

theorem labEquiv_apply {r : ℕ} (x : Fin (2 ^ r)) (q : Fin r) : labEquiv r x q = (x : ℕ).testBit q := by
  have h : ((finFunctionFinEquiv.symm x q : Fin 2) : ℕ) = x / 2 ^ (q : ℕ) % 2 := rfl
  show finTwoEquiv (finFunctionFinEquiv.symm x q) = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one ((x : ℕ) / 2 ^ (q : ℕ)) with h2 | h2
  · rw [show finFunctionFinEquiv.symm x q = 0 from Fin.ext (by rw [h, h2]; rfl), h2]
    rfl
  · rw [show finFunctionFinEquiv.symm x q = 1 from Fin.ext (by rw [h, h2]; rfl), h2]
    rfl

/-- A place's cube and label from its rank. -/
def cubeOf (M r : ℕ) : Fin (M * 2 ^ r) ≃ Fin M × Lab r :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (labEquiv r))

theorem cubeOf_snd {M r : ℕ} (x : Fin (M * 2 ^ r)) (q : Fin r) : (cubeOf M r x).2 q = ((x : ℕ) % 2 ^ r).testBit q := by
  show labEquiv r (finProdFinEquiv.symm x).2 q = _
  rw [labEquiv_apply]
  rfl

end Cube
