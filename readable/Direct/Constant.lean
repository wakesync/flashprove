-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What plans and constants of a key owe. -/
import Direct.Valid
import Proofs.Closed.Protocol
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Final Roll
namespace Variant
variable (v : Variant)
/-- **What ties a key to its spec.** -/
structure Tied (x : Dsl.Inputs) (text : String) : Prop where
  ties : x.Ties v.files.schedules v.layout text ∧ v.key.scores ≠ 0
  stated : let T := v.files.schedules
    if Entry.stated text T v.layout then v.further = none else v.further ≠ none ∧ v.further = Entry.further text x.tokens T v.layout
  free : v.further.all (·.1.fixes.idle) ∧ Statements.hasFreeTensor v.files
  room : Klp.roomy v.files.schedules v.layout
end Variant
/-- **What the constants of a key under the stock safeguard meet.** -/
def Key.Constant (K : Key) (N : Labels) (L : Bridge.Setup) (S : Ends.Model) (Y : Ends.Honesty) (x : Dsl.Inputs) (text : String) : Prop :=
  let J := K.job N L S Y; let v := K.variant N L J (pairMeaning (K.slim N).unfed L) none; let T := v.files.schedules; let U := T.unfed
  (Snug (K.slim N) L ∧ Single L S Y ∧ ¬L.lineup matches .menu ..) ∧ (bif K.shared then packedSizes U L else flatSizes U L) = [] ∧ (K.terms.prompted = none ∧ K.terms.test.told = 0) ∧
    (∀ S ∈ (pairAt U L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) ∧ Roomy U L (bif K.shared then packedBatch U else unshared U L) ∧
    ((∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms U.part.own (J.b.rules ++ J.H.promised)) ∧ pairBlank T L = [] ∧ v.Tied x text
/-- **The same under further settings** that make no number and no pattern public. -/
def Key.ToldConstant (K : Key) (N : Labels) (L : Bridge.Setup) (S : Ends.Model) (Y : Ends.Honesty) (X : Says.Further) (x : Dsl.Inputs) (text : String) : Prop :=
  let J := K.toldJob N L S Y X; let v := K.toldVariant N L S Y X text
  (Snug (K.slim N) L ∧ Single L S Y ∧ ¬L.lineup matches .menu ..) ∧ K.Tells N L S Y X text v.files.schedules ∧
    (X.steps.shown = [] ∧ X.reads.getD 0 none = none ∧ X.thresholds.getD 0 none = none ∧ X.counts.getD 0 none = none ∧ X.first = none) ∧
    ((∀ m, Direct.Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms (K.slim N).unfed.part.own (J.b.rules ++ J.H.promised)) ∧ v.Tied x text
end Readable
