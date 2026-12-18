-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Proofs.Earlier.ModelSpecClaims
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

def Goal.programValidatesModelSpec : Prop :=
  ∀
    (verifierDescription : ParsedVerifierDescription) (i)
    (raw : RawVerifierDescription)
    (read : raw.ReadAs (verifierDescription.variant i)),
    (∀ spec ∈ raw.statement, (verifierDescription.contents i).schedules.states =
      fingerprint spec.toUTF8.toList) ∧
    (∀ s ∈ verifierDescription.settings i, s.1.tokens = raw.tokens)

end Statements
