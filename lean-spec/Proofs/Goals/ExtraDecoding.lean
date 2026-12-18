-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.Fixing
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Goal.scoresAreSoundAlone : Prop :=
    let T : Translator flashProveChecker := flashProveTranslator
    ∃ E E' : TensorExtractor, BindsAndIsSound T E E' ∧
      RarelyFooledRepeatedly (fun C (π : AnyProof T) => π.accepted C)
        (fun C Q π accepted => accepted ∧ ¬ π.MeetsScore E C Q)
        errorForAnyProtocol

end Statements
