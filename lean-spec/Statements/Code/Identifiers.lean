-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Statements.Code.QueryCounts
import Statements.Code.WrittenForms
import Statements.FinalStatements
import Statements.Renewals
import KL.FinalOnceSetsRun
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The titles of the parts.** The _title_ of a part of a printed class definition is a tag followed by a canonical text: that of the model part (`KL.Dsl.Spec.modelAlone`) for the weights, and that of the constraint blocks of the inner class definition (`KL.Dsl.Spec.inner`) for the safeguard. It is empty if the printed class definition can't be read or the part can't be printed, and doesn't depend on the length variant. -/
def partTitle (_ : KL.Final.Files) (ofSafeguard : Bool)
    (spec : String) : String :=
  if ofSafeguard then KL.Dsl.guardText spec else KL.Dsl.modelText spec

end Statements
