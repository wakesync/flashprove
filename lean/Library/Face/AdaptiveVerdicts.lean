-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/AdaptiveVerdicts.lean: verdicts of many answers under one pair of commitments, for a provider that sees every decision and every reading before its next step.
The answers come in an interaction, as in Face/AdaptiveEach for replies. Definitions.
-/
import Face.TryingEach

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference

/-- A party that interacts with the hash function and with somebody who answers what it sends. At each step it stops, or queries the hash function, or samples a number uniformly from
0, …, `bound`, or sends something and continues with what it is shown in return. -/
inductive AdaptiveParty (Sent Seen : Type) : Type
  | stop : AdaptiveParty Sent Seen
  | query (input : BitString) (next : Digest → AdaptiveParty Sent Seen) : AdaptiveParty Sent Seen
  | sample (bound : ℕ) (next : Fin (bound + 1) → AdaptiveParty Sent Seen) : AdaptiveParty Sent Seen
  | send (sent : Sent) (next : Seen → AdaptiveParty Sent Seen) : AdaptiveParty Sent Seen

/-- No branch of the party holds more than `queries` hash calls, or more than `sendings` sendings. -/
def AdaptiveParty.Bound {Sent Seen : Type} : AdaptiveParty Sent Seen → (queries sendings : ℕ) → Prop
  | .stop, _, _ => True
  | .query _ _, 0, _ => False
  | .query _ next, queries + 1, sendings => ∀ answer, (next answer).Bound queries sendings
  | .sample _ next, queries, sendings => ∀ draw, (next draw).Bound queries sendings
  | .send _ _, _, 0 => False
  | .send _ next, queries, sendings + 1 => ∀ seen, (next seen).Bound queries sendings

/-- The interaction. The result lists, in order, what was sent with what was shown in return. -/
def AdaptiveParty.interact {Sent Seen : Type} (answer : Sent → DeterministicOracleAlgorithm Seen) :
    AdaptiveParty Sent Seen → RandomizedOracleAlgorithm (List (Sent × Seen))
  | .stop => .done []
  | .query input next => .query input fun digest => (next digest).interact answer
  | .sample bound next => .sample bound fun draw => (next draw).interact answer
  | .send sent next =>
      (answer sent).asExperimentStep.bind fun seen => ((next seen).interact answer).bind fun others => .done ((sent, seen) :: others)

/-- **What happens to one answer**: a prompt, output tokens, a client's files and evidence for the bit check. The client's check is run at each variant of the prompt, in order, and the bit check reads the
batch from what the files share and the evidence. The result: each variant with its decision, and the bit check's readings at all places. -/
def BitCheck.answer {Announced : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token)) (commitments : Commitment × Announced)
    (sent : List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence) :
    DeterministicOracleAlgorithm (List (List Token × Bool) × (ℕ → Option bitCheck.Reading)) := do
  let each ← checkEach (fun variant => bitCheck.check commitments variant sent.2.1 sent.2.2.1) (variants sent.1)
  let readings ← bitCheck.read commitments (bitCheck.shared sent.2.2.1) sent.2.2.2
  pure (each, readings)

/-- **Verdicts of many answers, for a provider that sees what each answer brings.** Somebody tells two commitments, one pair for the whole run. A provider then queries the hash function, samples and sends answers, in any
order within its bounds. After each answer it sees the decision at every variant and everything that the bit check read, at all places of the batch. It wins if for some answer some variant passes and
the bit check reads something off that client's place that is not right for that variant under the two secrets, which are extracted ONCE, from the queries made up to the telling. The queries of the checks and
readings are not counted in `providerQueries`; the provider sees neither these queries nor a reason for a refusal. The committer, which passes its state to the provider, sees no decision. The error may depend on the number of answers. -/
def VerdictsSoundAdaptiveAtEach {Announced Weights Safeguard : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token))
    (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard)
    (IsRight : Weights → Safeguard → List Token → List Token → bitCheck.Reading → Prop) (ε : (queries answers : ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries providerQueries answers : ℕ) (State : Type)
    (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ provider : State → AdaptiveParty (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence)
        (List (List Token × Bool) × (ℕ → Option bitCheck.Reading)),
      (∀ state, (provider state).Bound providerQueries answers) →
      Prob (do
          let ((commitments, state), queryLog) ← committer.withQueryLog
          let checked ← (provider state).interact (bitCheck.answer variants commitments)
          pure (extractor commitments.1 queryLog, extractor' commitments.2 queryLog, checked))
        {(extracted, extracted', checked) | ∃ prompt output files evidence each readings variant,
          ((prompt, output, files, evidence), each, readings) ∈ checked ∧ (variant, true) ∈ each ∧
          ∃ r ∈ readings (bitCheck.slot files), ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight weights safeguard variant output r}
        ≤ ε (committerQueries + providerQueries) answers

end VerifiableInference
