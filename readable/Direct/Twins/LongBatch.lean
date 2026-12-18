-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the parts of Long.batchText. -/
import Direct.Twins.Batch
import Direct.Twins.Long
import Direct.Twins.Spread
import Direct.LongFit
noncomputable section
namespace Readable
open Model Long Direct
variable [M : Model] (plan : KL.Every.Plan) (atOnce : ℕ)
def longPlan [Seating] : R (List Planned) := do schedule (Long.attention longer plan (← shared (M := byHeads) longer plan)) atOnce
def longBody (a b : Bool) (masks : ℕ) [Seating] (own : String → Own) : F (List OwnCheck) := do
  require a "the plan"; require b "the settings"
  modifyThe Stages ({ · with widest := 264, lastMasks := masks })
  stages (longPlan plan atOnce) own
def longMasks : ℕ := if M.cards * positions > 2 ^ 14 then 4096 else 2048
theorem longText_eq (q file) : let length := M.cards * positions; let short := M.settings; let T := longModel plan; ∃ w l,
    @Long.batchText M plan atOnce q file = batchOf (@modelFrame M) 512 spread (@longBody T plan atOnce
      (T.terms.shut = 0 ∧ Readable.volume T.spanAxes = T.spans ∧ longer.chunk ∣ length)
      (short.ok ∧ dims.heads = 8 ∧ plan.marking short ∧ timed plan) (@longMasks M)) q file w l
      (guard := @guardFrame (@instOutline M)) := ⟨_, _, rfl⟩
twin longPlan longBody
end Readable
