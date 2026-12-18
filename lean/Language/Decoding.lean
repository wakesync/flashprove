-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Language/Decoding.lean: the syntax of decoding rules, which say what counts as an output of a model.
-/
set_option autoImplicit false

namespace StatementLanguage

/-- Claimed classes of gaps. The gap of an output token is its distance below the best token, by logit plus noise, in units of
2^-`unitBits` nats; a token with a lower number than the output's counts one unit more. A request of n output tokens claims a level
for the sum of the clipped gaps, a level for the number of gaps above the clip, and whether the last gap is bounded. A level
past the end of its list sets no bound. -/
structure ScoredRule where
  /-- `vocabulary`: All tokens lie below it. `maximumLength`: Of prompt and output together; neither is empty. -/
  (vocabulary maximumLength : Nat)
  /-- The first token of every prompt; none: any token. -/
  startToken : Option Nat := none
  (unitBits clip padding : Nat)
  /-- `sumLevels`: At level k the gaps, each clipped at `clip`, sum to at most (n + `padding`) times entry k.
  `outlierLevels`: At level k at most (1 + ⌊n / `outlierInterval`⌋) times entry k gaps exceed the clip. -/
  (sumLevels outlierLevels : List Nat)
  /-- `endBound`: The bound below which the last gap lies, if the class bounds it. -/
  (outlierInterval endBound : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Decoding
  | scored (rule : ScoredRule)
  /-- No rule: the statement names models, and no outputs. -/
  | unstated
  deriving DecidableEq, Repr, Inhabited

end StatementLanguage
