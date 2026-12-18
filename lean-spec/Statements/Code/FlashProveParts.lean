-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
set_option autoImplicit false
namespace Statements

/-! **One length variant as a description.** This description has the given length variant and no other, with the same version and files (`descriptionFiles`). -/
def variantAlone (description : flashProveChecker.VerifierDescription)
    (i : ℕ) : flashProveChecker.VerifierDescription :=
  ⟨description.version, 0, fun _ => description.raw (.ofNat _ i),
    description.data⟩

end Statements
