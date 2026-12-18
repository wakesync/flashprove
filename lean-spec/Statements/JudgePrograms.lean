-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.BatchNames
import Statements.Digests
import Statements.FinalStatements
import Statements.ProgramFiles
import Statements.Renewals
import Statements.Steps
import AsPublished.Cut
import AsPublished.MoreStatements
import KL.Entry
import KL.EvalOuter
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **The check of published proof strings.** The _check of published proof strings_ under two commitments consists of some steps of the check of a batch (`HolographicProtocol.checkBatch`). Under the proof-of-work fallback (`workFallback`), it draws the random string and checks the proof strings of the weights and of the safeguard (`Encoding.checkStrings`). -/
def HolographicProtocol.checkPublished (P : HolographicProtocol)
    (commitments : ForBoth Commitment) (proofStrings : ProofStrings) :
    DeterministicAlgorithm Bool :=
  let check : Check _ := do
    let string ← P.drawString
    let _ ←
      P.weights.checkStrings (ofSafeguard := false) string commitments.weights
        proofStrings.weights
    P.safeguard.checkStrings (ofSafeguard := true) string commitments.safeguard
      proofStrings.safeguard
  DeterministicAlgorithm.underOverride workFallback do pure (← check.run).isSome

end Statements
