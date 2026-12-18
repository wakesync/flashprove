-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCore/Md/Arith.lean: the number of bits of a number. Core Lean only.
-/
import HashCore.Md.Tab
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace HashCore.Md
/-- bl(x): the number of bits of x, 0 for 0. -/
def bitlength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

end HashCore.Md
