-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.scalesArePrivateAsWritten : Prop :=
  ∀
    (pp : PublicParameters flashProveChecker),
    let s := pp.spec
    ∀ family ∈ s.families, let m := s.proves.elim family family.variant
      m.field "scales" = .secret ↔
        ∃ d, .atom (.file d) ∈ (m.field "constants").parts ∧
          ∃ name entries, s.contents.lookup d = some (.node name entries) ∧
            ∃ key x, (key, x) ∈ entries ∧
              .atom (.text "private") ∈ x.parts

end Statements
