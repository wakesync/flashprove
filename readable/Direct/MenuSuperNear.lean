-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The hybrid family on shared slots. -/
import Direct.MenuSuperMix
import Direct.MenuEndsClass
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Super
open KL.Menu (Depth)
attribute [local instance] classReach superBounds packing SuperCut.cut SuperCut.bytes Depth.reach
theorem renamed_same {K : KL.Menu.Parts} (h : K.own = false) (D) : K.renamed D = D :=
  (List.map_congr_left fun _ _ => by simp [KL.Menu.Parts.name, KL.Menu.Parts.key, h]).trans (List.map_id _)
variable [Setting] [Booked] [Depth] [M : Outline] {c : Ints.Cells} {B : Batch} [Classy B] {L : Starts} {H : Known}
variable [Orderly] [Fact Sane] (s : NearScene c B L H) {Y : Sharing.V} {C : Menu.Common.V}
include s
theorem NearScene.hasTiles {x} (k : H x) : HasTiles B L x :=
  ⟨(s.data x k).mono fun _ m => List.mem_append_left _ (List.mem_append_left _ m), (s.data x k).mono (List.subset_append_right ..), s.admits⟩
theorem NearScene.superData {x} (k : H x) : Based (KL.Super.Hybrid.family.data B) x.W := (s.data x k).mono fun _ m =>
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨KL.Menu.super, by simp [KL.Menu.families, KL.Menu.nearby, s.near, s.made],
    by
    change _ ∈ KL.Menu.pickParts.renamed (KL.Menu.superParts.renamed _); rwa [renamed_same rfl, renamed_same rfl]⟩))
theorem NearScene.super (y : LaidOut L Y) (k : Commons B L C) : Makes (Hybrid.behind.V Y) fun back => Makes (Hybrid.family.V
    (fun kinds m w old => Hybrid.stateSpace.V back m w (Hybrid.sums.V back w old.features) kinds old) (Hybrid.attention.V C))
    (Plays' B · KL.Menu.super 1 H headByte) :=
  have seats : KL.Menu.seats B := (of_decide_eq_true s.checked).1; have n := seats.imp_right And.right
  have d x (a : H x) := (s.superData a).mono (List.subset_append_right ..)
  (Mamba.makes_behind n (s.slots ▸ y.first) (congrArg (·.packed) s.slots) fun x a => ⟨d x a, (s.hasTiles a).2⟩).mono fun _ h =>
  (family s.words (K := SuperCut.under) (L := SuperCut.near B) s.deep s.booked (fun _ a => (s.superData a).mono (List.subset_append_left ..)) (by decide +kernel) ⟨rfl, rfl⟩
    fun i lt => have : LayerNo s!"layer{i}" i := ⟨rfl, s.deep ▸ lt⟩
      ⟨_, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl⟩, ⟨mix_owned (Y := this), .cells (by have := KL.Menu.layers_le; have := s.deep; omega) (by decide +kernel)⟩,
        ⟨fun x a => fit_row (s.words x a), lacks, rfl⟩, Super.mixes n (fun x a => ⟨s.words x a, d x a⟩) (h _ _), attends k seats rfl (fun _ _ => .rfl) fun x a => ⟨s.words x a, s.hasTiles a⟩⟩).mono
    fun _ ⟨f, _, _, n, b⟩ => plays_super s.deep s.checked s.made.1 f n b
end Readable.Direct
