-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Stage. -/
import Direct.HonestBegin
import Direct.HonestRootC
import Direct.HonestReduce
import Direct.HonestStageReduce
import Direct.HonestStageQuery
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
variable [Setting] {A : Aim} {a a' a'' : Spot'} {g g' g'' : Aside} {r : Hid → F} {x : Stage.V} {light : Prop}
local notation "c" => cardCount
variable (st : a.Stands g r)
include st
end Readable.Direct
