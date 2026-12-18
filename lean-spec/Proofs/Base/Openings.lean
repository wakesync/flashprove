-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.SoundOnRequests

/-! Several openings at once, of some slots or of all, as the implementation's lemmas read them. -/

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def HolographicProtocol.checkOpenings (P : HolographicProtocol)
    (p : P.BatchLayout) (slotsRoot : Bytes) (second : Bool)
    (outcome : P.BatchResult) (evidence : List Bytes) (allSlots := true) :
    Check (List (ℕ × ℕ)) := do
  let verdicts ← evidence.mapM (P.readOpening p slotsRoot second outcome)
  guard (if allSlots
    then (verdicts.map (·.1)).Perm (List.range (P.maxBatchSize p))
    else evidence.length ≤ P.maxBatchSize p)
  pure verdicts

def HolographicProtocol.readOpenings (P : HolographicProtocol)
    (commitments : Commitment × Commitment) (proof : P.Proof)
    (evidence : List Bytes) (allSlots := true) :
    DeterministicAlgorithm (ℕ → Option ℕ) :=
  let ask : Check (List (ℕ × ℕ)) := do
    let (slotsRoot, second, outcome, _) ←
      P.checkBatch proof.1 proof.2.1 commitments proof.2.2
    P.checkOpenings proof.1 slotsRoot second outcome evidence allSlots
  DeterministicAlgorithm.underOverride workFallback do
    let verdicts ← ask.run
    pure fun slot => verdicts.bind (·.lookup slot)

end Statements
