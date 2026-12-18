-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkVBox.lean: a helper (allV) of the quick certificate checker.
-/
import Theory.Cube2.CkVCoef
import Theory.Cube2.CkVBlock

set_option autoImplicit false

namespace Cube2.Ck.V
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck

noncomputable section

def allV {α : Type} (p : α → Bool) (l : List α) : Bool := List.rec true (fun a _ ih => cond (p a) ih false) l

end

end Cube2.Ck.V
