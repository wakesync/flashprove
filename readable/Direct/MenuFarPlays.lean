-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The families of a class on requests of several chunks. -/
import Direct.MenuFarScene
import Direct.MenuFarHeads
import Direct.MenuFarAttend
import Direct.MenuFarMixer
import Direct.MenuIntsNear
import Direct.MenuSuperNear
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Super
open KL.Menu (Depth)
open KL.Reach (Deal room farLayer)
attribute [local instance] classReach superBounds SuperCut.cut SuperCut.bytes Depth.reach
variable [Setting] [Booked] [Depth] [M : Outline] [Classy room] [Deal] [Orderly] [Fact Sane] {c : Ints.Cells} {H : Known} {L : Starts} {C : Menu.Common.V}
theorem farHeads_keyed (few : layers < 128) : Keyed' (intsNames (Direct.farHeads c)) Reach.Int.layerKeys := (Direct.farHeads c).keyed (by decide +kernel) (fun i lt => by
  have own {j} {l : List String} (e : j % 128 = i + 1) (h : ∀ k ∈ l, k ∈ Reach.Int.layerKeys ∧ k ∉ intsTail := by decide +kernel) : ∀ n ∈ l.map (Nm.mk .cell j),
    (n.kind = .cell ∧ n.layer % 128 = i + 1 ∧ n.key ∈ Reach.Int.layerKeys) ∧ n.key ∉ intsTail := List.forall_mem_map.2 fun k m => ⟨⟨rfl, e, (h k m).1⟩, (h k m).2⟩
  have inj j : Function.Injective (Nm.mk .cell j) := fun _ _ e => congrArg Nm.key e
  refine ⟨(List.perm_append_comm_assoc ..).nodup_iff.2 (List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨fun _ _ => .map (inj _) (by decide +kernel),
    List.nodup_range.imp fun h _ a b => ?_⟩, List.map_append ▸ .map (inj _) (by decide +kernel), fun _ a _ b e => ?_⟩), List.forall_mem_append.2 ⟨own (by omega),
      List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun l _ => own (by unfold farLayer; omega), own (by omega)⟩⟩⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; obtain ⟨_, -, e⟩ := List.mem_map.1 b; have := congrArg Nm.layer e; simp only [farLayer] at this; omega
  · rw [← List.map_append] at b; obtain ⟨_, -, a⟩ := List.mem_flatMap.1 a; obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; obtain ⟨_, -, rfl⟩ := List.mem_map.1 b
    have := congrArg Nm.layer e; simp only [farLayer] at this; omega) few
variable (s : FarScene c H)
include s
theorem FarScene.given {G x} (k : H x) (m : G ∈ [KL.Reach.ints c, KL.Reach.super]) : Based (KL.Menu.tileData room ++ G.data room) x.W ∧
    ∀ q ∈ KL.Menu.tileData room ++ G.data room, q.1.kind = .data :=
  have u : KL.Menu.tileData room ++ G.data room ⊆ (KL.Menu.body (KL.Reach.families c)).data room := List.append_subset.2 ⟨List.subset_append_left ..,
    fun _ j => List.mem_append_right _ (List.mem_flatMap.2 ⟨G, by simp only [KL.Reach.families, s.made, if_true]; simp at m ⊢; tauto, j⟩)⟩
  ⟨(s.data x k).mono u, fun q j => (of_decide_eq_true s.checked).2.2.2.2 q (u j)⟩
omit s in
theorem tiles_room {D} {x : Both} (h : Based (KL.Menu.tileData room ++ D) x.W) : HasTiles room L x :=
  ⟨h.mono (List.subset_append_left ..), h.mono (List.nil_subset _), fun _ _ _ _ k => absurd k (by decide)⟩
omit s in
theorem makes_farInts {ps} (far : Depth.far) (ch : KL.Reach.checked c) (deep : layers = KL.Menu.layers) (alone : C.layout = alone.V) (k : Commons room L C)
    (p : List.Forall₂ FarPieced (List.range Deal.pieces) ps) (b : ∀ i < layers, BookedAt id s!"layer{i}" "ints" (i + 1) (intsWeights s!"layer{i}")) :
    let H : Known := fun y => IntsWording y ∧ Based (KL.Menu.tileData room ++ (Sized.numbers ++ Deal.data)) y.W
    Makes (Far.heads.V c ps) fun h => Makes (Integer.family.V h C) fun F =>
      Forms room F (Reach.Int.family c) H headByte ∧ Blocks room F (intsShown room (Direct.farHeads c)) 0 H embedded := by
  have ch := of_decide_eq_true ch
  have e : farReach = classReach := by unfold classReach; rw [reach_far far]
  have heads := makes_farHeads (L := L) far ch.1.1 ch.2.1.1 alone p; rw [e] at heads
  exact heads.mono fun _ a => makes_intsFamily room L deep k (.inr ⟨ch.1.2.1, .inr rfl⟩)
    (fun x layer i _ u v z => (a x layer i u v z).mono fun _ _ => .imp_right (·.mono (fun _ => .imp_left fun y => ⟨y.1, e ▸ tiles_room y.2, y.2.mono fun _ m => by simp [m]⟩) .rfl
      (fun _ _ => .rfl) fun _ => id)) b (fun _ y => ⟨y.1, y.2.mono fun _ m => by simp [m]⟩) ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ (Dict.valid (byteDict ++ _))
    (Zone.Marks.sized (Z := zoneAt "" True)).1
theorem FarScene.ints {ps} (alone : C.layout = alone.V) (k : Commons room L C) (p : List.Forall₂ FarPieced (List.range Deal.pieces) ps) :
    Makes (Far.heads.V c ps) fun h => Makes (Integer.family.V h C) (Plays' room · (KL.Reach.ints c) 0 H headByte) := by
  let P := KL.Reach.intsParts c
  let H' : Known := fun y => IntsWording y ∧ Based (KL.Menu.tileData room ++ (Sized.numbers ++ Deal.data)) y.W
  have sees x (h : H x) : PartBits P x.W ∧ H' ((Look.of P).both x) := by
    have w := (s.words x h).ints (P := P); have g := s.given h (.head _)
    rw [show (KL.Reach.ints c).data room = _ from renamed_same rfl _] at g
    exact ⟨w.1, w.2, Based.look g.1 fun q m => ⟨g.2 q m, List.not_mem_nil⟩⟩
  exact (@makes_farInts _ (Look.of P).booked _ _ _ _ _ _ _ _ _ _ s.far s.checked s.deep.1 alone k p fun i lt => (s.booked.ints i lt).look (fun _ => rfl)
    (by simp [intsWeights, blockWeights, P, KL.Reach.intsParts, KL.Menu.intsParts, KL.Menu.Family.placing])).mono fun _ h => h.mono fun F f =>
      plays_farInts s.deep.1 s.checked sees f.1 (farHeads_keyed (by have := KL.Menu.layers_le.2; rw [s.deep.1]; omega)) f.2
theorem FarScene.super {ps} (k : Commons room L C) (p : List.Forall₂ FarPieced (List.range Deal.pieces) ps) : Makes Far.mixer.V fun m =>
    Makes (Far.attention.V C ps) fun a => Makes (Hybrid.family.V m a) (Plays' room · KL.Reach.super 1 H headByte) := by
  have ok := (of_decide_eq_true s.checked).1.1
  have d x (h : H x) : Based (KL.Menu.tileData room ++ (KL.Super.Hybrid.ExpertRules.data ++ (Reach.MambaRules.data ++ Deal.data))) x.W := by
    have g := (s.given h (.tail _ (.head _))).1
    rwa [show KL.Reach.super.data room = _ from (renamed_same rfl _).trans (renamed_same rfl _)] at g
  refine (makes_farMixer s.far ok fun x h => ⟨s.words x h, (d x h).mono fun _ m => by simp [m]⟩).mono fun _ mix => (attendsFar k p ok).mono fun _ a =>
    (family s.words (K := SuperCut.upon) (L := (SuperCut.far ·)) (st := KL.Super.Hybrid.Far.storedKeys) s.deep.1 s.booked (fun x h => (d x h).mono fun _ m => by simp [m]) (by decide +kernel)
      ⟨rfl, rfl⟩ fun i lt => ?_).mono fun _ ⟨f, _, _, n, b⟩ => plays_farSuper s.deep.1 s.checked ⟨f.1, f.2, f.3⟩ n b
  have : LayerNo s!"layer{i}" i := ⟨rfl, s.deep.1 ▸ lt⟩; obtain ⟨_, o, m⟩ := mix s!"layer{i}" i
  exact ⟨_, _, _, _, _, _, _, _, rfl, ⟨rfl, rfl⟩, ⟨o, attend_owned (by have := KL.Menu.layers_le.2; have := s.deep.1; omega)⟩, ⟨fun x h => (fit_home (s.words x h) (.head _) rfl).mono (by part_of), of_decide_eq_true (p := ∀ q ∈ _, _) (by computes), rfl⟩, m,
    a _ i _ H rfl fun x h => ⟨s.words x h, tiles_room (d x h), (d x h).mono fun _ m => by simp [m]⟩⟩
theorem FarScene.plays (alone : C.layout = alone.V) (k : Commons room L C) : Makes Far.pieces.V fun ps =>
    (Makes (Far.heads.V c ps) fun h => Makes (Integer.family.V h C) (Plays' room · (KL.Reach.ints c) 0 H headByte)) ∧
      Makes Far.mixer.V fun m => Makes (Far.attention.V C ps) fun a => Makes (Hybrid.family.V m a) (Plays' room · KL.Reach.super 1 H headByte) :=
  makes_pieces.mono fun _ p => ⟨s.ints alone k p, s.super k p⟩
end Readable.Direct
