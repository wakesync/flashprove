-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Cells_c.lean: the definitions of HashCoreProof/FS/Cells that the program names.
-/
import ThirdParty.Mathlib.KSum
import HashCore.Defs
open scoped KSum
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Classical
namespace HashCore.Game

/-- A hash function on byte strings. -/
abbrev Fn := Bytes → Dig

end HashCore.Game
