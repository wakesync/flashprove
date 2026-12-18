-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The family ints of a class on shared slots. -/
import Direct.MenuInts
import Direct.MenuWideScene
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
attribute [local instance] classReach superBounds packing
variable [Setting] [b : Booked] [Depth] [M : Outline] (c : Ints.Cells) (B : Batch) [Classy B] {L : Starts} {H : Known} [Orderly] {C : Menu.Common.V}
def nearHeads : HeadRules := letI : Llama.Dial := ⟨some c⟩
  ⟨fun n => n.kind = .cell ∧ n.key ∈ Sized.stores, fun i => intsHeadKeys.map (cellKey i), (IntsCut.headTables B ·), (IntsCut.headRules B ·), fun _ => [],
    fun _ _ m => decide_eq_true ⟨rfl, m⟩⟩
variable {c B}
theorem attends_near (ok : c.ok 36) (seats : KL.Menu.seats B) (k : ∀ y, H y → IntsWording y ∧ HasTiles B L y) :
    IntsHeaded B L C (Integer.heads.V c) (nearHeads c B) H := fun x layer j _ s b input => by
  have := usual_whole (nearHeads c B).usual (j + 1)
  have e : (blockOf x layer).toAxles = intsAxles := s.axles
  have : Kinded (intsZone layer "block") (blockOf x layer).m := inferInstanceAs (Kinded _ (kindView layer "ints" "block"))
  have : HeadVars (intsZone layer "block") (wholeBy (nearHeads c B).stored (j + 1)) (blockOf x layer).toAxles intsQueries intsKeys := e ▸ headed_ints
    (by simp [Masks.Lacks, wholeBy, Sized.under, Sized.whole, KL.Menu.wide, Sized.queryMask, Sized.headMask, Sized.denseMask])
    fun _ h => by simp [wholeBy, nearHeads, Sized.stores] at h
  have booked : HeadsBooked' (j + 1) intsQueries (blockOf x layer) intsKeys := .of (Q := [[intsAxles.query], intsHeads]) (P := [intsHeads]) (h := by rw [e]; exact b)
    (m := by rw [e]; rfl) (e := ⟨rfl, rfl⟩)
  refine (Does.intsHeads B L (j + 1) (K := wholeBy (nearHeads c B).stored (j + 1)) (Z := intsZone layer "block") (x := blockOf x layer) ok s.toPlaced'.moved seats
    (by rw [e]; rfl) booked fun y (u : H y ∧ Zoned _ y _ input _) =>
    ⟨(fit_intsWhole (B := B) (k y u.1).1).mono (by simp), u.2, (k y u.1).1.intsLayer (layer := layer), fun _ => (k y u.1).1.intsTurns, (k y u.1).2⟩).mono fun o l ⟨p, T⟩ => ⟨p.1, ?_⟩
  refine T.mono (fun _ => id) .rfl (fun y _ => ?_) (by simp [HeadRules.own, Kinds.tabs, nearHeads])
  simp only [Kinds.known, HeadRules.own, keptHeads, Sized.promisedWhole, nearHeads, List.take, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, true_and, masked_all]
  rfl
variable [Fact Sane]
theorem makes_nearInts (deep : layers = KL.Menu.layers) (ok : c.ok 36) (seats : KL.Menu.seats B) (k : Commons B L C)
    (b : ∀ i < layers, BookedAt id s!"layer{i}" "ints" (i + 1) (intsWeights s!"layer{i}")) : letI : Llama.Dial := ⟨some c⟩
    let H : Known := fun y => (IntsWording y ∧ Based Sized.numbers y.W) ∧ HasTiles B L y
    Makes (Integer.family.V (Integer.heads.V c) C) fun F => Forms B F Sized.family H headByte ∧ Blocks B F (intsShown B (nearHeads c B)) 0 H embedded :=
  letI : Llama.Dial := ⟨some c⟩
  makes_intsFamily B L deep k seats (attends_near ok seats fun _ h => ⟨h.1.1, h.2⟩) b (fun _ => And.left) ⟨integral_ints, rfl⟩
    (have : Stands KL.Menu.byte (Readable.bare [headByte]) 28 := stands; Dict.valid _) (Zone.Marks.sized (Z := zoneAt "" True)).1
theorem NearScene.ints (s : NearScene c B L H) (k : Commons B L C) :
    Makes (Integer.family.V (Integer.heads.V c) C) (Plays' B · (KL.Menu.ints ⟨some c⟩) 0 H headByte) := by
  have ch := of_decide_eq_true s.checked; let P := KL.Menu.intsParts ⟨some c⟩
  have ok : c.ok 36 := by
    have := (of_decide_eq_true ch.2.2.1.1).1 35 (.head _)
    exact (of_decide_eq_true this.1).1
  have few : layers < 128 := by have := KL.Menu.layers_le.2; rw [s.deep]; omega
  have keys : ∀ key ∈ intsHeadKeys, key ∈ Sized.layerKeys ∧ key ∉ intsTail := by decide +kernel
  have mem : KL.Menu.ints ⟨some c⟩ ∈ KL.Menu.families ⟨some c⟩ := by simp [KL.Menu.families, KL.Menu.nearby, s.near, s.made]
  let H' : Known := fun y => (IntsWording y ∧ Based Sized.numbers y.W) ∧ HasTiles B L y
  have sees x (h : H x) : PartBits P x.W ∧ H' ((Look.of P).both x) := have w := (s.words x h).ints (P := P)
    ⟨w.1, ⟨w.2, Based.look ((s.data x h).mono fun q m => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, List.mem_singleton.1 m ▸ .head _⟩)))
      (List.forall_mem_singleton.2 ⟨rfl, List.not_mem_nil⟩)⟩, s.tiles (fun _ m => absurd m List.not_mem_nil) h⟩
  exact (@makes_nearInts _ (Look.of P).booked _ _ c B _ L _ C _ s.deep ok ch.1 k fun i lt => (s.booked.ints i lt).look (fun _ => rfl)
    (by simp [intsWeights, blockWeights, P, KL.Menu.intsParts, KL.Menu.Family.placing])).mono fun F f => plays_ints s.deep s.checked s.made.1 sees f.1
      ((nearHeads c B).keyed (by decide +kernel) (fun i lt => ⟨.map (fun _ _ e => congrArg Nm.key e) (by decide +kernel), List.forall_mem_map.2 fun key m =>
        ⟨⟨rfl, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt lt few), (keys key m).1⟩, (keys key m).2⟩⟩) few) f.2
end Readable.Direct
