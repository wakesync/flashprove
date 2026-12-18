-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The family wide under the names of a key. -/
import Direct.MenuWideFamily
import Direct.MenuOrder
import Direct.MenuNear
import Direct.MenuStreams
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
attribute [local instance] classReach superBounds packing
variable [Setting] [b : Booked] [Depth] [M : Outline] {c : Ints.Cells} {B : Batch} [S : Classy B] {L : Starts} {H : Known}
omit b M S in
/-- Public tensors that keep their names. -/
theorem Based.look {P : KL.Menu.Parts} {D : Data} {x : Both} (h : Based D x.W) (k : ∀ q ∈ D, q.1.kind = .data ∧ q.1.key ∉ P.data) : Based D ((Look.of P).both x).W :=
  ⟨((Look.of P).both x).small, fun q m l u => by
    have e : (Look.of P).name q.1 = q.1 := congrArg (Nm.mk _ _) (if_neg fun c => (k q m).2 (by simpa [(k q m).1] using c.2))
    exact (congrFun (((Look.of P).same _ _ fun c => nomatch (k q m).1.symm.trans (of_decide_eq_true c.1).1).trans (congrArg x.W e)) l).trans (h.data q m l u)⟩
variable [Orderly] [Fact Sane] (s : NearScene c B L H) {C : Menu.Common.V}
include s
theorem NearScene.tiles {P : KL.Menu.Parts} (p : ∀ k ∈ P.data, k ∈ ["curve/ends", "head/eye"]) {x} (h : H x) : HasTiles B L ((Look.of P).both x) := by
  have d := s.data x h
  refine ⟨Based.look (d.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m)) fun q m => ?_, Based.look (d.mono (List.subset_append_right ..)) fun q m => ?_, s.admits⟩ <;>
    refine (fun k : _ ∧ q.1.key ∉ ["curve/ends", "head/eye"] => ⟨k.1, fun c => k.2 (p _ c)⟩) ?_ <;> revert q
  · simp only [Spec.tileData, spares]; split_ifs <;> simp
  · simp only [Batch.layout]; split_ifs <;> simp
theorem NearScene.wide (k : Commons B L C) : Makes (Broad.family.V C) (Plays' B · KL.Menu.broad 2 H headByte) := by
  let P := KL.Menu.broadParts; have few := KL.Menu.layers_le.2
  have data x (h : H x) : Based (KL.Broad.data B) ((Look.of P).both x).W := by
    refine Based.look ((s.data x h).mono fun q m => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨KL.Menu.broad, ?_, ?_⟩))) (by simp [KL.Broad.data, P, KL.Menu.broadParts, KL.Menu.Family.placing])
    · simp [KL.Menu.families, KL.Menu.nearby, s.near, s.made]
    · refine List.mem_map.2 ⟨q, m, ?_⟩; revert q; simp [KL.Broad.data, KL.Menu.Parts.name, KL.Menu.Parts.key, KL.Menu.broadParts, KL.Menu.Family.placing]
  refine (@Broader.makes_wide _ (Look.of P).booked _ _ _ _ _ B _ L C (fun y => Broader.Given B y ∧ HasTiles B L y) headByte s.deep s.near rfl (of_decide_eq_true s.checked).1 k
    (fun i lt => (s.booked.wide i lt).look (fun key => by unfold wideKey KL.Menu.Parts.key; cases KL.Menu.Parts.shared key <;> rfl) (by simp [wideWeights, blockWeights, P, KL.Menu.broadParts, KL.Menu.Family.placing]))
    (fun _ => id) (have : Stands KL.Menu.byte (Readable.bare [headByte]) 28 := stands; Dict.valid _) (Zone.Marks.sized (Z := zoneAt "" True)).1).mono fun F h =>
    plays_wide s.deep s.checked s.made.1 s.made.2.2.2.1 (fun x a => ⟨(s.words x a).wide.1, ⟨(s.words x a).wide.2, data x a⟩, s.tiles (fun _ => id) a⟩) h.1
      (Broader.keyed (by rw [s.deep]; omega)) h.2
end Readable.Direct
