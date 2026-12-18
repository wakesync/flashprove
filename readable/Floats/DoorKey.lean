-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of the function in bf16: what its constants meet, and what follows from the pages' theorems. -/
import Floats.DoorKept
import Floats.Laid
import Direct.Guarded
import Direct.Constant
import Direct.HonestKey
import KL.FinalOnceTaken
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge KL.Says Direct Direct.Once Roll
variable (K : Key) (N : Labels) (L : Bridge.Setup) (W : Bf16.Whole) (more : Option Further) (d : Dsl.Inputs) (text : String)
/-- Job and meaning, under the stock safeguard or further settings. -/
def exactJob : Roll.Job := more.elim (K.floatJob N W) ((K.floatJob N W).told (K.slim N).unfed · W.ends)
def exactMeant : Meaning := more.elim (pairMeaning (K.slim N).unfed L) (·.meaning (K.slim N).unfed L)
abbrev exactVariant : Variant := K.variant N L (K.exactJob N W more) (K.exactMeant N L more) (more.map (·, text))
/-- **What the constants meet.** -/
def ExactConstant : Prop := let v := K.exactVariant N L W more text; let T := v.files.schedules
  more.elim (K.Measured N L W T.unfed ∧ K.terms.prompted = none ∧ K.terms.test.told = 0)
    (fun X => K.Measured N L W (Further.full T.unfed) ∧ K.WordsTold N L W X text T ∧ X.steps.shown = [] ∧
      X.reads.getD 0 none = none ∧ X.thresholds.getD 0 none = none ∧ X.counts.getD 0 none = none ∧ X.first = none) ∧
  (Cut W.ends (K.slim N).part.own ∧ K.terms.question ≠ 0) ∧ pairBlank T L = [] ∧ v.Tied d text
variable {K N L W more d text} (c : K.ExactConstant N L W more d text)
include c
theorem ExactConstant.ok : Snug (K.slim N) L ∧ W.B = K.sizesOf N L ∧ W.ok ∧ W.ends.toTerms = K.terms := by
  cases more <;> exact ⟨c.1.1.snug, c.1.1.ok ⟨rfl, rfl, rfl⟩⟩
theorem ExactConstant.data : let J := K.exactJob N W more
    (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms (K.slim N).part.own (J.b.rules ++ J.H.promised) := by
  have := floats_kept c.ok.2 c.2.1.1 c.2.1.2; cases more; exacts [this.1, this.2 _]
/-- **Format and shape** are those that the commit proofs state. -/
theorem ExactConstant.stated [M : Bfloat] (laid : L.toLayout = Bfloat.laidOut Bfloat.kinds [] Bfloat.oracles) (fit : guardFits)
    (same : Matches W.ends) : let R := K.exactMeant N L more
    (∀ w, R.Format w ↔ W.Format (Bfloat.weightsIn w)) ∧ ∀ s, R.Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  let U := (K.slim N).unfed
  have k : Lone U L W (K.sizesOf N L) := by cases more <;> exact c.1.1.lone
  obtain ⟨V, V', a, b, e, same⟩ : ∃ V V' : Bf16.Whole, pairAt U L Ends.oneSlot = [V.player] ∧ Bridge.pair U L = [V'.player] ∧
      V'.Format = W.Format ∧ Matches V.ends := by
    have j := k.whole; have := same.cards; generalize K.sizesOf N L = B at j; obtain ⟨_, _, _, _⟩ := B
    revert j; unfold Bridge.pair pairAt Setup.members unshared; cases L.lineup <;> rintro ⟨⟩; cases this
    exact ⟨_, _, rfl, rfl, rfl, { same with }⟩
  have only : L.only .guard = [guardLaid] := laid ▸ Bfloat.lying.only_guard
  have whole w : (pairMeaning U L).Format w ↔ W.Format (Bfloat.weightsIn w) := by
    show Bridge.Whole L.toLayout _ w ↔ _; rw [laid, b, ← e]; exact Bfloat.whole_iff ..
  have ok : V.ends.ok ∧ V.ends.question ≠ 0 := by cases more <;> exact c.1.1.ends _ (by erw [a]; exact .head _)
  cases more
  · exact ⟨whole, fun s => guards_iff fit s only a same ok ((congrArg (·.prompted) ‹Matches W.ends›.manner).symm.trans
      ((congrArg (·.prompted) c.ok.2.2.2).trans c.1.2.1))⟩
  · exact ⟨fun w => .trans ⟨And.left, (Further.loose · (by rw [k.branch]; exact c.2.2.2.free.1))⟩ (whole w), fun s =>
      shaped_iff fit s only a same ok (c.1.2.1.facts _ (by erw [a]; exact .head _)).1.1 c.1.2.2.1 c.1.2.2.2⟩
variable (f : K.Formed N L)
include f
theorem ExactConstant.laid : let J := K.exactJob N W more
    J.Placed (K.slim N).unfed L ∧ J.Lists K N ∧ Blind (K.slim N) (K.exactMeant N L more) := by
  have s := c.ok.1; have o := f.orderly s; have l := f.floatLists (W := W) s
  have l : (K.exactJob N W more).Lists K N := by cases more <;> exact ⟨l.1, l.2, l.3⟩
  exact ⟨l.placed s o.told o.apart, l, by cases more; exacts [s.blind, s.blind_told]⟩
/-- **The key is valid, and plans that make the job's promises serve it.** -/
theorem ExactConstant.key (certs : Certificates) : let J := K.exactJob N W more; let v := K.exactVariant N L W more text
    let T := v.files.schedules; let U := (K.slim N).unfed; K.Sound N L J (K.exactMeant N L more) →
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧ ∀ X, Served T X → let P := X.core T.pair
      P.promised = [(J.vow U L).add (Job.mine U)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = [] → v.Planned X := by
  intro J v T U sound
  have : K.Passing N L J v := by
    cases more; exacts [f.floats certs c.1.1 c.1.2 c.2.2.1 sound, f.floats_told certs c.1.1 c.1.2.1 c.2.2.1 sound]
  exact ⟨this.1, fun X s p => this.2 X s.1.1 ⟨s.2.1.2, s.2.2.1.1⟩ ⟨c.data.1, c.data.2, p⟩⟩
end Readable.Key
