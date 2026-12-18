-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of some inputs: what the theorems on its programs assume. -/
import Direct.Constant
import Direct.Tested
import KL.FinalOnceTaken
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
/-- The key of these inputs, in form, with checked circuits and the text's layout. -/
structure Inputs.Keyed (x : Inputs) (passes : Program → Bool) (K : Key) (N : Labels) (L : Bridge.Setup) : Prop where
  (key : key x passes = .ok K) (formed : K.listing.Formed N L) (fits : x.fits) (spans : K.spans ≠ 48 ∧ K.spans ≠ 64)
  checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file)
  layout : L.lineup = x.lineup ∧ ∀ T, x.texts = .ok T → T.layout = some L.toLayout
/-- The field batch of Key.Sound. -/
def Key.Shows (K : Key) (N : Labels) (L : Bridge.Setup) (J : Roll.Job) (M : Meaning) : Prop := ∃ x future,
  (K.batch.own.map (·.id) = (List.range' 1 x.owns).map ownNumber ∧ x.share = 0) ∧
  J.Shown K N (K.asides N L J M) L (K.batchGiven N x future J.Fits)
/-- One request a slot, and the settings tell the bits that the text shows. -/
def Inputs.Hushes (x : Inputs) (X : Further) : Prop := (x.packed = false ∧ x.lineup matches .ten _) ∧
  ∀ M : Model, x.model = some M → ∃ names : List String, X.items = names.map .inl ∧ names.map X.place = Model.shown
/-- What a run of the text shows of its key. -/
def Key.Numbers (K : Key) : Prop := K.small ∧ K.hides ∧ K.verdicts ≤ 2 ^ 127 ∧ ∀ g, (K.side g).Sized ∧ (K.side g).Rare
end Readable
