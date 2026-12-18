-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.ProgramFiles
set_option autoImplicit false
namespace Statements

/-! **Proof strings in the form for programs.** The implementation's programs take proof strings (`ProofStrings`) in two parts. The first has the string of the batch and the setup and copy strings of both secrets. -/
def ProofStrings.shared (π : ProofStrings) : KL.Klv.Shared :=
  let b := List.toByteArray
  ⟨b π.weights.commitString, b π.weights.copy, b π.batch,
    b π.safeguard.commitString, b π.safeguard.copy⟩

end Statements
