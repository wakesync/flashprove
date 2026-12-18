-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of a stage with exact constraints. -/
import Floats.StageTwins
import Floats.LateClaim
noncomputable section
namespace Readable
open Direct Finset
/-- What the step behind root A returns. -/
class Behind where (α β : Type) (sem : ∀ [Setting], Sem α β)
attribute [instance_reducible, instance] Behind.sem
def exactAny [Behind] := delta% @exactStageWith Behind.α
namespace Direct
twin exactAny
@[reducible] def checks : Behind := ⟨List OwnCheck, _, inferInstance⟩
@[reducible] def nothing : Behind := ⟨Unit, _, inferInstance⟩
abbrev _root_.Readable.exactPlain.V [Setting] := @exactAny.V _ checks
@[den] theorem den_exactStage [Setting] {ω} : den ω (@exactStageWith (List OwnCheck)) exactPlain.V := @exactAny.den _ checks _
@[den] theorem den_bareStage [Setting] {ω} : den ω (@exactStageWith Unit) (@exactAny.V _ nothing) := @exactAny.den _ nothing _
end Readable.Direct
