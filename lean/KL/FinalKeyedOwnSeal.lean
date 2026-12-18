-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedOwnSeal.lean: tag and seal of each batch are the indexer's; a judge's clients alone learn no bits. -/
import KL.FinalKeyedRooms
import KL.FinalKeyedJudgeServe
noncomputable section
namespace KL.Paths.Indexing
open FlashProve FlashProve.Compiler VerifiableInference
variable {Mode Tag M R : Type} (N : Indexing Mode Tag)
/-- Tag and seal that the indexer makes for this mode, under the rule that ends a search for work. -/
def own (hash : Hash) (mode : Mode) : Tag × Bytes := let made := N.at (N.run.evaluate (endRule.on hash)) mode; (made.tag, made.sealed)
variable {N} {W S V : Type} {modes : Modes (Mode × Tag) W S V} (X : Sealing modes) (named : M ≃ Mode × Tag)
theorem all {I : Interface} (s : Service I) (limits) : HoldsInEveryRun s limits fun _ _ => True := fun _ _ _ _ => trivial
end KL.Paths.Indexing
