-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPolicy.lean: all answers on the served model and its judges are true together. KL/FinalWholeSpec draws the spec's relation from it. -/
import KL.FinalText
import KL.FinalPieces
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal Classical
noncomputable section
section
variable {Announced : Type} (bitCheck : BitCheck Announced)
abbrev Answers : Type := List ((List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence) × List (List Token × Bool) × (ℕ → Option bitCheck.Reading))
variable {bitCheck} in
/-- The client's check of this request passed, and the bit check read this off its slot. -/
def Answers.Heard (answers : Answers bitCheck) (prompt output : List Token) (reading : bitCheck.Reading) : Prop :=
  ∃ sent files evidence each readings, ((sent, output, files, evidence), each, readings) ∈ answers ∧ (prompt, true) ∈ each ∧ reading ∈ readings (bitCheck.slot files)
/-- The experiment of VerdictsSoundAdaptiveAtEach. But for the error, what was told, the queries up to the telling and all answers are good together. -/
def HoldsOfAllAnswers (variants : List Token → List (List Token)) (Good : Commitment × Announced → QueryLog → Answers bitCheck → Prop) (ε : (queries answers : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries providerQueries count : ℕ) (State : Type) (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ provider : State → AdaptiveParty _ _, (∀ state, (provider state).Bound providerQueries count) →
      Prob (do
          let ((told, state), queryLog) ← committer.withQueryLog
          let answers ← (provider state).interact (bitCheck.answer variants told)
          pure (told, queryLog, answers)) {(told, queryLog, answers) | ¬Good told queryLog answers} ≤ ε (committerQueries + providerQueries) count
end
variable {judges : ℕ} (told : Commitment × ToldAhead judges) (log : QueryLog) (answers : Answers (bitCheckOfTheText judges))
/-- All that is read is true. -/
def PolicyHolds : Prop := ∀ prompt output reading, answers.Heard prompt output reading → TrueOfEach told log prompt output reading
variable {told log answers} in
theorem Proof.policyHolds (right : ∀ prompt output reading, answers.Heard prompt output reading → TrueOfEach told log prompt output reading) : PolicyHolds told log answers := right
end
end KL.Final
