-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/TksSeed.lean: the instance that Fin 65536 is nonempty.
-/
import Theory.Cube.TksDom

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical
instance instNonemptyFin65536 : Nonempty (Fin 65536) := ⟨⟨0, by norm_num⟩⟩

end Cube
