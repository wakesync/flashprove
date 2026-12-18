-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntryTold.lean: under a key's text a client learns its bits. -/
import KL.JudgeEntry
import Language.DecodeFacts
namespace KL.Entry
open StatementLanguage
def tellsOwnBits (text : Option String) : Bool := text.any fun a => (Dsl.meant a).any (.ownBits ∈ ·.clientLearns)
theorem tellsOwnBits_iff {statement : Statement} (read : Says.Legible statement) : tellsOwnBits (some (Says.printed statement)) ↔ .ownBits ∈ statement.clientLearns := by
  rw [tellsOwnBits, Option.any_some, read, Option.any_some, decide_eq_true_eq]; rfl
end KL.Entry
