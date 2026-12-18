-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JudgeEntry.lean: what klv does for a judge: its kept file, and the client's requests (spec/ENDS.md, section 11). -/
import KL.CardsJudge
import KL.Entry
namespace KL.Entry.Judge
open KL.Klv KL.Main KL.Hash KL.Ends KL.Says FlashProve FlashProve.Compiler VerifiableInference StatementLanguage
open Quick.Run (L)
/-- A judge's files have a mark of their own, so klv pair takes none of them. -/
def marked (build : String) : String := "JUDGE " ++ build
def fit (text : String) (T : Papers) (_ : Bridge.Setup) : Bool := T.index ≠ {} ∧ T.lists = [] ∧ (Judging.found (Judging.part text)).isSome ∧ T.scores.testBit 20
/-- Keep on a judge's texts, without the tie (with it: KL/JudgeTie). -/
def keep (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text build : String) : Option ByteArray :=
  (pinned none (fun T laid => let L' := Bridge.laidBy laid; if (hashed src T ∧ fit text T L') ∧ listed proofs T L' then
    keepOn (noted s!"build {marked build}, pin {hex (L pin)}, {label text}, line-up {settings T L'}, whole {wholeOf text}, a judge") readKept T.thin ((Judging.ofText text).ahead T L' once batch text proofs ()) else none) pin src).filter (fits text (marked build) <| noteOf ·)
/-- **The spec names this judge**: its block with the Judge of this name is the block of the judge's key. The answer is the served model's start token. -/
def names (spec : Dsl.Spec) (own name : String) : Option (Option ℕ) :=
  if spec.outerFaults = [] ∧ ∃ x ∈ spec.judges, x.1 = name ∧ Judging.found (Judging.part own) = some x then some spec.start else none
/-- The terms of a key, with the rows that the spec gives the judge. -/
def within (Z : Terms) (own : String) : Terms := { Z with rows := (Judging.ofText own).most }
variable (Z : Terms) (n : ℕ) (start : Option ℕ)
/-- The text as the judge reads it: the first token is renamed if both models have one. -/
def renamed (text : List ℕ) : List ℕ := (start.bind fun _ => Z.start).getD (text.headD 0) :: text.tail
/-- At the class that says nothing, with seed and temperature 0. The last token is the reply. -/
def words (text : List ℕ) : List ℕ := 20 :: List.replicate 9 0 ++ text.dropLast
def asking (text : List ℕ) : List ℕ × List ℕ := let x := renamed Z start text; (Behind.joined (KL.Judge.room Z.start n) (words x), [x.getLastD 0])
abbrev Room (text : List ℕ) : Prop := (request (asking Z n start text).1 (asking Z n start text).2).Valid Z
/-- The provider's own note: for each number of the served batch, a batch of the judge's and a number there, or nothing. -/
abbrev Pairs := List (Option (ℕ × ℕ))
theorem apart {a b build other note} (h : fits a (marked build) note) (plain : other.toList.head? ≠ some 'J') : fits b other note = false := Bool.eq_false_iff.2 fun k => by
  obtain ⟨x, h⟩ := String.startsWith_string_iff.1 (of_decide_eq_true h).1; obtain ⟨y, k⟩ := String.startsWith_string_iff.1 (of_decide_eq_true k).1
  replace k := congrArg (·.drop 6 |>.head?) (k.trans h.symm); revert plain k; simp only [toString, marked, String.toList_append]; cases other.toList <;> simp
end KL.Entry.Judge
