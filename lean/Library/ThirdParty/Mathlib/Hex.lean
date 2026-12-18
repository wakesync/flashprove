/-
Copyright (c) 2025 Jon Eugster. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Eugster, Arthur Paulino
-/
/-
Adapted from Mathlib (https://github.com/leanprover-community/mathlib4), file Cache/Lean.lean, commit 0df444a3.
Licence: Apache-2.0, see ThirdParty/Mathlib/LICENSE.
Modified by Anthropic, December 2026 (renamed, on numbers).
-/
/- ThirdParty/Mathlib/Hex.lean: the branches of Char.hexDigitToNat?. -/
namespace StatementLanguage.Regex
def hexadecimal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55) else none
end StatementLanguage.Regex
