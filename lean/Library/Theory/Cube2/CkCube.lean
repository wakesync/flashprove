-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkCube.lean: a helper (nmin) for the weight of a cube, rounded up in integers.
-/
import Theory.Cube2.Ck0

set_option autoImplicit false

namespace Cube2.Ck
open Finset HZ Cube Cube.Ck Cube2

def nmin (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

theorem nmin_eq (a b : ℕ) : nmin a b = min a b := by
  unfold nmin
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp only [cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cond_true]
    omega

end Cube2.Ck
