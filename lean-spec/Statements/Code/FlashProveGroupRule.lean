-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalRule
set_option autoImplicit false
namespace Statements

/-! **The aggregate score test of FlashProve.** This repeats the lines by which the verifier program decides on a group. It sets aside the records that have a score, are too long and aren't exact, and runs the implementation's test on the others. The group passes if these pass and none was set aside. -/
def aggregateScoreTest (group : KL.Final.Record) : Bool :=
  let rows := group.lines.map group.read
  let (out, rest) := rows.partition fun r =>
    r.unlisted ∧ (KL.Reading.reply r).1 ≠ "exact"
  let said := KL.Reading.group rest group.salt group.lineAlarm
  if !out.isEmpty ∧ (said.2 ∨ rest.isEmpty) then false else said.2

end Statements
