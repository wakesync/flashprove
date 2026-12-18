-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the parts of batchText. -/
import Direct.Twins.Schedule
import Direct.Twins.Sharing
import Protocol.Batch
noncomputable section
namespace Readable
open Model Direct
variable [M : Model]
def shortSeating : P Seating := if M.packed then (·.seating) <$> sharing else pure alone
def shortPlan [Seating] : R (List Planned) := do
  require (M.settings.ok ∧ 32 ≤ M.spans ∧ counted) "the settings"; let attend ← attention
  schedule (fun _ => attend) (max (23 * 1024 / positions) 1)
theorem batchText_eq (q file) : batchText q file = batchOf modelFrame 512 shortSeating (stages shortPlan) q file := rfl
twin shortSeating shortPlan
end Readable
