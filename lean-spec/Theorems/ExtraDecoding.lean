-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Proofs.Extra.Decoding
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Scores are sound without a fixed commitment to a safeguard.** There are tensor extractors $\mathcal E$ and $\mathcal E'$ with which FlashProve binds and is sound on tensors (`BindsAndIsSound`), such that the following check is rarely fooled over many submissions (`RarelyFooledRepeatedly`) with the error for any verifier description (`errorForAnyProtocol`).

- The only commitment is a digest $C$ for the model.
- A submission is a proof under any parameters (`AnyProof`), and the response says whether it is accepted under $C$ (`AnyProof.accepted`).
- A submission is wrong if it is accepted and doesn't meet its score for $\mathcal E$ and $C$ (`AnyProof.MeetsScore`). -/
theorem scoresAreSoundAlone :
    let T : Translator validityChecker.core := translator.core
    ∃ E E' : TensorExtractor, BindsAndIsSound T E E' ∧
      RarelyFooledRepeatedly (fun C (π : AnyProof T) => π.accepted C)
        (fun C Q π accepted => accepted ∧ ¬ π.MeetsScore E C Q)
        errorForAnyProtocol := by
  with_reducible_and_instances exact @Proved.scoresAreSoundAlone

end Statements
