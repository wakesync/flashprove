-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A classifier reads each text again (spec/ENDS.md, section 10). -/
import Protocol.Seating
namespace Readable.Model
open List
variable [M : Outline] [Q : Seating]

/-- With a classifier, the later half of the slots repeats the texts behind a committed prompt, and only the first has clients. -/
def clientSlots : ℕ := if M.terms.prompted.isSome then M.slots / 2 else M.slots
/-- Returns what takes a tensor from the later slots to the first. -/
def repeated (length : ℕ) (token closing : Tensor) : R (Tensor → Tensor) := do
  require (M.slots = 2 * clientSlots ∧ Q.names = [card] ∧ length < positions) "a classifier takes whole slots in pairs"
  let half := axis "half_slot" clientSlots; let index := axis "prompt_token" length
  let own : Tensor ← mapOf [half] [slot] (range half.size); let later : Tensor ← mapOf [half] [slot] (range' half.size half.size)
  let prompt ← committedNumbers index (3 + M.terms.question)
  for start in M.terms.start do rule (prompt.fix [index] 0 - start)
  for (a, ahead) in [(token, ((← mapOf [index] position (range length)) * prompt).summed [index]), (closing, 0)] do
    rule ((later * a - own * (← back a length)).summed [slot] - ahead)
  rule ((own * (← mapOf [index] position (range' (positions - length) length)) * closing).summed (slot :: position))
  pure fun a => (own * (later * a).summed [slot]).summed [half]
end Readable.Model
