-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedJudgeOnce.lean: statements 4 and 5 for a judge under a key, on one copy. After KL/FinalKeyedServe. -/
import KL.FinalKeyedJudgeServe
import KL.FinalKeyedDrawn
noncomputable section
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal Classical
variable {judge : Judge}
/-- As KeyedServed, on the first files. -/
def Provider.KeyedServedOnce (safeguard : judge.Safeguard) (weights : judge.Weights) (hash : Hash) (view : ServiceView (keyedBatches Unit)) : Prop :=
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment); let bitCheck := judge.keyedBitCheck
  Opens safeguard weights hash commitments ∧ (∀ shown ∈ view.batches, OnFiles view.published shown.2.1.2.1) ∧
  ∀ index file packages, view.batches[index]? = some ((), file, packages) → let proof := judge.sealing.proofOf first () file.1; let shared := file.2.1
    ∃ evidence reports, let readings := (bitCheck.read commitments (bitCheck.shared (proof shared)) evidence).evaluate hash
      (∀ part, (index, (), part) ∈ view.parts → part = some (shared, evidence, reports)) ∧ (∀ slot < judge.schedules.slots, (readings slot).isSome) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if judge.Asked member then ∃ client ∈ own, let mine := proof { shared with client }
        (bitCheck.check commitments member.prompt member.output mine).evaluate hash = true ∧ bitCheck.shared mine = bitCheck.shared (proof shared) ∧
        ∃ reading ∈ readings (bitCheck.slot mine), judge.IsReading weights safeguard member.prompt member.output reading
      else own = none
def keyedErrorOnce (judge : Judge) : ℝ≥0∞ := keyedHidingError ⟨judge.toFiles, none, false⟩
end KL.Final.Judge
