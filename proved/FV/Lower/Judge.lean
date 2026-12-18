-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers for judge.rs. -/
import FV.Lower.Batch
import KL.JudgeEntry
namespace FV
open KL.Klv.Papers (entries)
open Low.Batch (words)

/-- No valid request is longer. -/
def Low.longest (Z : KL.Ends.Terms) : ℕ := let rows := Z.rows + (if Z.question = 0 then 1 else 0) - Z.question
  min rows (min (Z.prompted.elim rows (KL.Ends.promptRows Z.rows - · - Z.question)) (if Z.shut = 0 then rows else Z.shut - Z.added))

/-- From a judge's sealed file and spec, and the served model's first token. -/
def lowerJudge (sealed : ByteArray) (own : String) (start : Option ℕ) : Option ByteArray := (KL.Klv.readKept sealed).bind fun k =>
  let Z := KL.Entry.Judge.within k.papers.terms own
  let l := [(KL.Says.Judging.ofText own).length, (start.isSome && Z.start.isSome).toNat, Z.start.getD 0, Z.vocabulary, Low.longest Z]
  if Z.start.getD 0 < min Z.vocabulary (2 ^ 32) ∧ (entries (words l)).toList = l then some (words l) else none
end FV
