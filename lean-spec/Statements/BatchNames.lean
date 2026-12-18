-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HonestService
import Statements.Integers
import Statements.Placements
import KL.FinalSystem
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The batch digest.** Let two commitments and a proof be given. The proof's batch has a _batch digest_ if, under the proof-of-work fallback (`workFallback`), it passes its check (`HolographicProtocol.checkBatch`) with a last transcript that has no pending prover messages (`Transcript`). The batch digest is the transcript state of this last transcript. -/
def HolographicProtocol.batchDigest (P : HolographicProtocol)
    (commitments : ForBoth Commitment) (proof : P.Proof) :
    DeterministicAlgorithm (Option Bytes) := do
  let check := P.checkBatch proof.layout proof.key commitments proof.strings
  let some (_, _, _, ⟨state, []⟩) ← check.run.underOverride workFallback
    | pure none
  pure (some state)

end Statements
