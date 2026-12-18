/-
Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Markus Himmel
-/
/-
Adapted from Lean (https://github.com/leanprover/lean4), file src/lean/Init/Data/Nat/Gcd.lean, version 4.33.1.
Licence: Apache-2.0, see ThirdParty/Lean/LICENSE.
Modified by Anthropic, December 2026 (without its native code).
-/
/- ThirdParty/Lean/Gcd.lean: Nat.gcd. -/
import Mathlib
namespace KL.Tape
def gcd (a b : ℕ) : ℕ := if _h : a = 0 then b else gcd (b % a) a
decreasing_by exact Nat.mod_lt _ (by omega)
end KL.Tape
