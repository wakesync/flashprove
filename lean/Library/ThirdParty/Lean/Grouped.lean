/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
/-
Adapted from Lean (https://github.com/leanprover/lean4), file src/lean/Std/Data/HashMap/Basic.lean, version 4.33.1.
Licence: Apache-2.0, see ThirdParty/Lean/LICENSE.
Modified by Anthropic, December 2026 (renamed, for keys that are numbers).
-/
/- ThirdParty/Lean/Grouped.lean: List.groupByKey. -/
import Mathlib
namespace KL
/-- The entries by their key. -/
def sorted {α : Type} (key : α → ℕ) (l : List α) : Std.HashMap ℕ (List α) := l.foldr (fun a m => m.alter (key a) fun x => some (a :: x.getD [])) {}
end KL
