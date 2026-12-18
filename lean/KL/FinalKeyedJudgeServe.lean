-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedJudgeServe.lean: statements 4 and 5 for a judge under the key of its index. After KL/FinalKeyedServe. -/
import KL.FinalKeyedJudge
import KL.FinalKeyedServe
import KL.FinalOwnJudge
import KL.SealsApart
noncomputable section
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Counted
open scoped ENNReal Classical
variable (judge : Judge)
abbrev taggedKernel : Spun p128 := judge.kernel.tagged judge.schedules.describe.length
def indexing : Indexing Unit Tag := ⟨_, judge.sealing.make (), fun made _ => made⟩
/-- The seal at the start, its tag in each batch, and the index's openings in each batch's file. -/
abbrev adding := judge.sealing.recast judge.indexing (.refl _) ℕ
/-- The added programs' hashes count as the adversary's. -/
def keyedError [Lifetime] : ℝ≥0∞ := Lifetime.error (tier judge.schedules.pair + 5 * 2 ^ 47)
variable {judge}
namespace Provider
variable (budget : LinkBudget) (safeguard : judge.Safeguard) (weights : judge.Weights) (hash : Hash)
/-- As ServedWithLinks, by the checks under a key. -/
def KeyedServed (view : ServiceView (keyedTurns Unit)) : Prop :=
  ∃ first ∈ view.published.head?, let commitments := (view.commitment, first.safeguardCommitment); let bitCheck := judge.keyedBitCheck
  Opens safeguard weights hash commitments ∧ view.ServedWithin budget ∧
  (∀ turn file own more, view.batches[turn]? = some (some (), some (.inl file), own :: more) → OnFiles ((view.linkBefore turn).getD view.published) file.2.1) ∧
  ∀ index file packages, view.withoutLinks.batches[index]? = some ((), file, packages) → let proof := judge.sealing.proofOf first () file.1; let shared := file.2.1
    ∃ evidence reports, let readings := (bitCheck.read commitments (bitCheck.shared (proof shared)) evidence).evaluate hash
      (∀ part, (index, (), part) ∈ view.withoutLinks.parts → part = some (shared, evidence, reports)) ∧ (∀ slot < judge.schedules.slots, (readings slot).isSome) ∧
      ∀ member slot own, (member, slot, own) ∈ packages → if judge.Asked member then ∃ client ∈ own, let mine := proof { shared with client }
        (bitCheck.check commitments member.prompt member.output mine).evaluate hash = true ∧ bitCheck.shared mine = bitCheck.shared (proof shared) ∧
        ∃ reading ∈ readings (bitCheck.slot mine), judge.IsReading weights safeguard member.prompt member.output reading
      else own = none
end Provider
namespace Proof
variable (formed : judge.Formed) (standIn : judge.Provider) {safeguard : judge.Safeguard} {weights : judge.Weights} (routine : Routine judge standIn.plans safeguard weights) {budget} (renews : standIn.Renews budget)
theorem plansFree : standIn.planned.unkeyed := honest_unkeyed (Bool.and_eq_true_iff.1 standIn.accepted).1
end Proof
end KL.Final.Judge
