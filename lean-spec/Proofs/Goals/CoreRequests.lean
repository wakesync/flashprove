-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.requestsExistAtEachLength [KL.Final.Intake] : Prop :=
  ∀
    (pp : SeparatedProverParameters flashProveChecker flashProveTranslator),
    pp.toSeparatedParameters.HasSecrets ∧ ∃! D, pp.onTensors.IsRule D

end Statements
