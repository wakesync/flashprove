-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lean

namespace Proofs.Blind.Kernel
open Lean Elab Term Meta in
/-- Leaves it to the kernel that a proof has the expected type. -/
scoped elab "same% " e:term:max : term <= expected => do
  let e ← withSynthesize (elabTerm e none)
  mkExpectedTypeHint (← instantiateMVars e) expected
end Proofs.Blind.Kernel
