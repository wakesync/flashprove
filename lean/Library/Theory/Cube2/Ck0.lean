-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Ck0.lean: small tools of the certificate checker: two lemmas on shifts.

-/
import Theory.Cube2.Defs
import Theory.Cube.CheckWalk

set_option autoImplicit false

namespace Cube2.Ck
open Finset HZ Cube Cube.Ck

/-! ## Rounding up by a power of two -/

theorem shl_eq (a k : ℕ) : Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k
theorem shr_eq (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k

end Cube2.Ck
