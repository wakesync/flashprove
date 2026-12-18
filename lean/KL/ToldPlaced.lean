-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ToldPlaced.lean: who is served and what is told where a batch has places: shared slots, or a classifier in the later half. -/
import KL.CardsTold
import KL.ClassBack
import KL.BridgeShared
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec
variable (X : Further) (T : Papers) (L : Setup) (m : (layouts T).Mode)
/-- With a classifier, a slot without a text runs this one. -/
def filler (Z : Terms) : List ℕ × List ℕ := (20 :: List.replicate 9 0 ++ [Z.start.getD 0], [0])
/-- With a classifier, valid requests fill up to half of the slots. -/
def placed (texts : List (List ℕ × List ℕ)) : Prop := if T.spans = 0 then texts.length ≤ T.slots / 2 ∧ ∀ t ∈ texts, (request t.1 t.2).Valid T.terms else roomy T m texts
/-- Without the room that the prompt takes. -/
abbrev eased : Papers := { T with terms.prompted := some 0 }
/-- By branch, the whole verdict at each number; with a classifier, it has the answer's bit on the text behind the prompt. -/
noncomputable def wholes : List (Tensors → Tensors → List (List ℕ × List ℕ) → ℕ → ℕ) := if T.spans = 0 then
  ((pair T L).zip (honests (eased T) L)).map fun q => Behind.answered q.1.ends (Behind.ints q.1.ends (T.terms.prompted.getD 0)) q.2 (filler T.terms) else verdicts T L m
/-- What the bit check is shown at a number: 0 in the later half of a classifier's slots. -/
abbrev shownAt (i all : ℕ) : ℕ := if T.terms.prompted.isSome ∧ T.slots / 2 ≤ i then 0 else X.share X.place all
variable {T}
theorem placed_eq (h : T.spans ≠ 0) (m) : placed T m = roomy T m := funext fun _ => if_neg h
theorem wholes_eq (h : T.spans ≠ 0) (m) : wholes T L m = verdicts T L m := if_neg h
end KL.Says.Further
