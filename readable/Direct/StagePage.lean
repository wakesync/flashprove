-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Stage. -/
import Direct.StageBegin
import Direct.StageLast
import Direct.StageRootC
import Direct.StageQuery
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {γ γ' γ'' : Ghost} {w w' w'' : All} {r r' r'' : F} {x : Stage.V} {P P' : Prop}
local notation "c" => cardCount
variable (fine : γ.Fine w)
include fine
end Readable.Direct
