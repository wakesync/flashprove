-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.L0
import Sets.Fastest256K.L1
import Sets.Fastest256K.L2
import Sets.Fastest256K.L3
import Sets.Fastest256K.L4
import Sets.Fastest256K.L5
import Sets.Fastest256K.L6
import Sets.Fastest256K.L7
import Sets.Fastest256K.L8
import Sets.Fastest256K.L9
import Sets.Fastest256K.L10
import Sets.Fastest256K.L11
import Sets.Fastest.Keys
open KL KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Every Consts Fastest
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Fastest256K
def ending (P : Every.Plan) (n : ℕ) : Ends.Model := .spreading Z (Every.body Z P) n (limitsOn Z (byHeads Z P) P.marks.1 P.taker)
theorem marking : keys.all (·.2.2.1.marking Z) := by swift
theorem spreads : ∀ k ∈ keys, Spreads chunked G 500000 k.2.2.1 (ending k.2.2.1 k.2.2.2) (terms k.1) k.2.1 256 := by kern
attribute [local irreducible] layer in
theorem layers : ∀ i < 48, layer i := fun i h => by interval_cases i; exacts [layer0, layer1, layer2, layer3, layer4, layer5, layer6, layer7, layer8, layer9, layer10, layer11, layer12, layer13, layer14, layer15, layer16, layer17, layer18, layer19, layer20, layer21, layer22, layer23, layer24, layer25, layer26, layer27, layer28, layer29, layer30, layer31, layer32, layer33, layer34, layer35, layer36, layer37, layer38, layer39, layer40, layer41, layer42, layer43, layer44, layer45, layer46, layer47]
variable {k} (m : k ∈ keys) (T : Papers) (E : List Bridge.Entry)
include m
theorem model : Model.ofEvery chunked.1 k.2.2.1 k.2.2.2 = ending k.2.2.1 k.2.2.2 := every_model (S := Z) (by clear * -; swift) (List.all_eq_true.1 marking k m)
/-- **A key's sizes**: those of flatSizes and of the honest side, the ends', and the statement's. -/
theorem meets (e : T.terms = terms k.1 ∧ T.slots = k.2.1 ∧ T.verdicts = 256) : let L := spread chunked k.2.2.1 k.2.2.2 E
    ((0 < T.slots ∧ T.slots % L.lineup.cards = 0 ∧ (L.lineup.spread ∨ Bridge.reach T L = 32 ∨ 64 ≤ Bridge.reach T L ∧ Bridge.reach T L ≤ 256) ∧ Bridge.sized T L (unshared T L)) ∧
      L.lineup.served ∧ L.lineup.roomy (unshared T L) ∧ ∀ q ∈ honestyAt T L (unshared T L), q.1.fits q.2.toHonest q.2.most) ∧
    ((∀ X ∈ (pairAt T L oneSlot).map (·.ends), X.ok ∧ X.question ≠ 0) ∧ Klp.roomy T L) ∧ ∀ text, Says.baseOf text = 500000 → Says.suits T L text := by
  have s := spreads k m; rw [← e.1, ← e.2.1, ← e.2.2] at s
  have n : chunked.1.layers.size = 48 := by clear * -; kern
  refine ⟨Fine.every_whole (S := chunked) fine (model m) T E s fun i l => ?_, Fine.every_sides (model m) T E s, fun _ => Fine.every_suits (S := chunked) fine (model m) T E s⟩
  rw [e.1, e.2.1]; exact List.all_eq_true.1 (layers i (n ▸ l)) k m
end Fastest256K
