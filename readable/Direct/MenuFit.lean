-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The masks and switches of the families' rules are those of the zones. -/
import Direct.MenuKinds
import Direct.MenuViewRules
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
variable [Setting] [Depth] [O : Orderly] [M : Outline] {B : Batch} [S : Classy B] {Z : Zone} {x : Both} {p : Prop} {layer kind name : String} {i : ℕ} {v : Var}
  {K : Masks}
instance fit1 : Names (Readable.bare intsHeads) ["head0", "head1", "head2"] := by unfold intsHeads; infer_instance
instance fit2 : (zoneAt layer p).Marks intsHeads := by unfold intsHeads; infer_instance
instance fit3 : Names (Readable.bare intsExperts) ["expert0", "expert1"] := by unfold intsExperts; infer_instance
instance fit4 : (zoneAt layer p).Marks intsExperts := by unfold intsExperts; infer_instance
instance fit5 : Names (Readable.bare intsRouted) ["routed0", "routed0_groups"] := by unfold intsRouted; infer_instance
instance fit6 : (zoneAt layer p).Marks intsRouted := by unfold intsRouted; infer_instance
instance fit7 : Names (Readable.bare (intsDense layer)) ["n0", "n0_groups"] := by unfold intsDense; infer_instance
instance fit8 [LayerNo layer i] : (zoneAt layer p).Marks (intsDense layer) := by unfold intsDense; infer_instance
instance fit9 : Names (Readable.bare (wideDense layer)) ["wide_dense", "wide_dense_groups"] := by unfold wideDense; infer_instance
instance fit10 [LayerNo layer i] : (zoneAt layer p).Marks (wideDense layer) := by unfold wideDense; infer_instance
instance fit11 {A l} [Names (Readable.bare A) l] : Names (Readable.bare (wideChosen layer :: A)) ("wide_rank" :: l) := by unfold wideChosen; infer_instance
instance fit12 [LayerNo layer i] : (zoneAt layer p).Marks [wideChosen layer] := by unfold wideChosen; infer_instance
instance fit13 {A l} [Names (Readable.bare A) l] : Names (Readable.bare (superByte layer :: A)) ("byte" :: l) := by unfold superByte; infer_instance
instance fit14 [LayerNo layer i] : (zoneAt layer p).Marks [superByte layer] := by unfold superByte; infer_instance
include S in
theorem volume_cards {u : Axis} {A} (h : u.size = M.cards) : Readable.volume (Readable.bare (u :: A)) = 8 * Readable.volume A := by
  rw [volume_bare, volume_cons, h, S.cards.2]
section
open KL.Sized
attribute [local instance] IntsCut.cut
instance fit15 : Stands channel (Readable.bare channels) 6 := ⟨rfl, volume_channels⟩
instance fit16 : Stands gA (Readable.bare [boundedOf "query" 16]) 11 := stands
instance fit17 : Stands hA (Readable.bare intsHeads) 12 := stands
instance fit18 : Stands KL.Sized.dense (Readable.bare (intsDense layer)) 16 := stands
instance fit19 : Stands group (Readable.bare intsRouted) 16 := stands
instance fit20 : Stands IntsCut.groups (Readable.bare intsRouted) 39 := stands
instance fit21 : Stands KL.Sized.expert (Readable.bare (Menu.share :: intsExperts)) 15 := ⟨rfl, volume_cards rfl⟩
instance fit22 : Stands KL.Sized.expert (Readable.bare (owner :: intsExperts)) 15 := ⟨rfl, volume_cards rfl⟩
end
section
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
open KL.Super.Hybrid
theorem routedNeurons_eq : Hybrid.routedNeurons = [boundedOf "m0" (8192 / Depth.grain), axis "m1" (Depth.grain / 128), axis "m2" 4, axis "m3" 32] := by
  simp [Hybrid.routedNeurons, Hybrid.plain, List.mapIdx_cons, axis, Hybrid.Bounds.neuron, Hybrid.Bounds.grain]; decide +kernel
theorem sharedNeurons_eq : Hybrid.sharedNeurons = [axis "s0" 1, boundedOf "s0_groups" 32, axis "s1" 8, axis "s2" 32] := rfl
theorem volume_grain : Readable.volume [axis "m1" (Depth.grain / 128), axis "m2" 4, axis "m3" 32] = Depth.grain := by
  have := Nat.div_mul_cancel Depth.few.2; simp [axis]; omega
instance fit23 : Names (Readable.bare Hybrid.routedNeurons) ["m0", "m1", "m2", "m3"] := by rw [routedNeurons_eq]; infer_instance
instance fit24 : Names (Readable.bare Hybrid.sharedNeurons) ["s0", "s0_groups", "s1", "s2"] := by rw [sharedNeurons_eq]; infer_instance
instance fit25 : (zoneAt layer p).Marks Hybrid.routedNeurons :=
  have := KindZone.marks (Z := zoneAt layer p) [axis "m1" (Depth.grain / 128), axis "m2" 4, axis "m3" 32]; by rw [routedNeurons_eq]; infer_instance
instance fit26 : (zoneAt layer p).Marks Hybrid.sharedNeurons :=
  have := KindZone.marks (Z := zoneAt layer p) [axis "s1" 8, axis "s2" 32]; by rw [sharedNeurons_eq]; infer_instance
instance fit27 : Stands d (Readable.bare channels) 6 := ⟨rfl, volume_channels⟩
instance fit28 : Stands group (Readable.bare [boundedOf "group" 8]) 8 := stands
instance fit29 : Stands head (Readable.bare [boundedOf "member0" 8, axis "member1" 2]) 9 := stands
instance fit30 : Stands KL.Super.Hybrid.query (Readable.bare [boundedOf "query0" 4, axis "query1" 4]) 17 := stands
instance fit31 : Stands keyHead (Readable.bare [boundedOf "key_head" 32]) 16 := stands
instance fit32 : Stands pick (Readable.bare [boundedOf "pick" Depth.picks.2]) 23 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel O.sizes.1.le).symm⟩
instance fit33 : Stands KL.Super.Hybrid.expert (Readable.bare [boundedOf "expert" 64]) 22 := stands
instance fit34 : Stands neuron (Readable.bare Hybrid.routedNeurons) 24 := ⟨rfl, by
  rw [volume_bare, routedNeurons_eq, volume_cons, volume_grain]
  exact (Nat.sub_add_cancel (Nat.mul_pos (zero_lt_one.trans O.sizes.2.1) O.sizes.2.2)).symm⟩
instance fit35 : Stands KL.Super.Hybrid.shared (Readable.bare Hybrid.sharedNeurons) 25 := ⟨rfl, by rw [sharedNeurons_eq]; simp [boundedOf, axis, KL.Super.Hybrid.shared, Shape.shared]⟩
instance fit36 : Stands KL.Super.Hybrid.piece (Readable.bare [superByte layer]) 37 := stands
instance fit37 : Stands Nemotron.Axis.home [Hybrid.home] 21 := ⟨rfl, (mul_one _).trans S.cards.2⟩
instance fit38 : Stands Nemotron.Axis.home [owner] 21 := ⟨rfl, (mul_one _).trans S.cards.2⟩
end

namespace Wording
variable {κ s} [Sharing' κ] (h : Wording κ s x) [KindZone Z]
include h
include S in
theorem gate_wide [Z.Marks channels] : Gate Z v (Readable.bare channels) ((Spec.Ex.leaf KL.Menu.wide.name [.on [v]]).val x.W) :=
  gate_channels (h.star (key := "d0") (.head _))
theorem gate_byte [Z.Marks [boundedOf "head_byte" 3]] : Gate Z v (Readable.bare [boundedOf "head_byte" 3]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/head_byte*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "head_byte") (mask := "head_byte") (n := 3) (A := []) (C := []) (h.star (key := "head_byte") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_query [Z.Marks [boundedOf "query" 16]] : Gate Z v (Readable.bare [boundedOf "query" 16]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/query*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "query") (mask := "query") (n := 16) (A := []) (C := []) (h.star (key := "query") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_heads [Z.Marks [boundedOf "head0" 8]] : Gate Z v (Readable.bare intsHeads) ((Spec.Ex.leaf ⟨.weight, 0, "mask/head0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "head0") (mask := "head0") (n := 8) (A := []) (C := [axis "head1" 2, axis "head2" 2]) (h.star (key := "head0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_routed [Z.Marks [boundedOf "routed0_groups" 64]] : Gate Z v (Readable.bare intsRouted) ((Spec.Ex.leaf ⟨.weight, 0, "mask/routed0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "routed0_groups") (mask := "routed0_groups") (n := 64) (A := [axis "routed0" 1]) (C := []) (h.star (key := "routed0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_group [Z.Marks [boundedOf name 8 "group"]] : Gate Z v (Readable.bare [boundedOf name 8 "group"]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/group*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := name) (mask := "group") (n := 8) (A := []) (C := []) (h.star (key := "group") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_member [Z.Marks [boundedOf "member0" 8]] : Gate Z v (Readable.bare [boundedOf "member0" 8, axis "member1" 2]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/member0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "member0") (mask := "member0") (n := 8) (A := []) (C := [axis "member1" 2]) (h.star (key := "member0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_query0 [Z.Marks [boundedOf "query0" 4]] : Gate Z v (Readable.bare [boundedOf "query0" 4, axis "query1" 4]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/query0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "query0") (mask := "query0") (n := 4) (A := []) (C := [axis "query1" 4]) (h.star (key := "query0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_keyHead [Z.Marks [boundedOf "key_head" 32]] : Gate Z v (Readable.bare [boundedOf "key_head" 32]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/key_head*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "key_head") (mask := "key_head") (n := 32) (A := []) (C := []) (h.star (key := "key_head") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_pick [Z.Marks [boundedOf "pick" Depth.picks.2]] : Gate Z v (Readable.bare [boundedOf "pick" Depth.picks.2]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/pick*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "pick") (mask := "pick") (n := Depth.picks.2) (A := []) (C := []) (h.star (key := "pick") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_expert [Z.Marks [boundedOf "expert" 64]] : Gate Z v (Readable.bare [boundedOf "expert" 64]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/expert*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "expert") (mask := "expert") (n := 64) (A := []) (C := []) (h.star (key := "expert") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_neuron [Z.Marks [boundedOf "m0" (8192 / Depth.grain)]] : Gate Z v (Readable.bare (Hybrid.routedNeurons (B := superBounds))) ((Spec.Ex.leaf ⟨.weight, 0, "mask/m0*"⟩ [.on [v]]).val x.W) :=
  routedNeurons_eq ▸ .cycle (name := "m0") (mask := "m0") (n := (8192 / Depth.grain)) (A := []) (C := [axis "m1" _, axis "m2" 4, axis "m3" 32]) (h.star (key := "m0") (by repeat constructor)) ⟨rfl, volume_grain⟩ (KindZone.all _)
theorem gate_shared [Z.Marks [boundedOf "s0_groups" 32]] : Gate Z v (Readable.bare (Hybrid.sharedNeurons (B := superBounds))) ((Spec.Ex.leaf ⟨.weight, 0, "mask/s0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "s0_groups") (mask := "s0_groups") (n := 32) (A := [axis "s0" 1]) (C := [axis "s1" 8, axis "s2" 32]) (h.star (key := "s0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_wideHeads [Z.Marks [boundedOf "wide_head0" 32]] : Gate Z v (Readable.bare [boundedOf "wide_head0" 32, axis "head1" 2]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_head0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "wide_head0") (mask := "wide_head0") (n := 32) (A := []) (C := [axis "head1" 2]) (h.star (key := "wide_head0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_wideQueries [Z.Marks [boundedOf "wide_head0" 32]] : Gate Z v (Readable.bare [axis "one_query" 1, boundedOf "wide_head0" 32, axis "head1" 2]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_head0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "wide_head0") (mask := "wide_head0") (n := 32) (A := [axis "one_query" 1]) (C := [axis "head1" 2]) (h.star (key := "wide_head0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_otherHeads [Z.Marks [boundedOf "other_wide_head0" 32 "wide_head0"]] : Gate Z v (Readable.bare [boundedOf "other_wide_head0" 32 "wide_head0", axis "other_head1" 2]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_head0*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "other_wide_head0") (mask := "wide_head0") (n := 32) (A := []) (C := [axis "other_head1" 2]) (h.star (key := "wide_head0") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
theorem gate_wideGroup [Z.Marks [boundedOf "wide_group" 64]] : Gate Z v (Readable.bare [boundedOf "wide_group" 64]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_group*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "wide_group") (mask := "wide_group") (n := 64) (A := []) (C := []) (h.star (key := "wide_group") (by repeat constructor)) ⟨rfl, rfl⟩ (KindZone.all _)
include S in
theorem gate_wideShare [Z.Marks [boundedOf "wide_expert" 32]] : Gate Z v (Readable.bare [boundedOf "wide_expert" 32, Menu.share]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_expert*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "wide_expert") (mask := "wide_expert") (n := 32) (A := []) (C := [Menu.share]) (h.star (key := "wide_expert") (by repeat constructor)) ⟨rfl, (mul_one _).trans S.cards.2⟩ (KindZone.all _)
include S in
theorem gate_wideOwner [Z.Marks [boundedOf "wide_expert" 32]] : Gate Z v (Readable.bare [boundedOf "wide_expert" 32, Model.owner]) ((Spec.Ex.leaf ⟨.weight, 0, "mask/wide_expert*"⟩ [.on [v]]).val x.W) :=
  .cycle (name := "wide_expert") (mask := "wide_expert") (n := 32) (A := []) (C := [Model.owner]) (h.star (key := "wide_expert") (by repeat constructor)) ⟨rfl, (mul_one _).trans S.cards.2⟩ (KindZone.all _)
variable [Y : LayerNo layer i]
include Y
theorem gate_bytes (ne : "bytes" ≠ s := by decide) [m : Z.Marks [superByte layer]] :
    Gate Z v (Readable.bare [superByte layer]) ((Spec.Ex.leaf ⟨.weight, i + 1, "mask/bytes*"⟩ [.on [v]]).val x.W) :=
  have : Z.Marks [boundedOf "byte" 3 (layer ++ "/bytes")] := m; .cycle (name := "byte") (mask := layer ++ "/bytes") (n := 3) (A := []) (C := []) (h.star' (key := "bytes") (by decide) ne) ⟨rfl, rfl⟩ nofun
theorem gate_chosen (ne : "wide/chosen" ≠ s := by decide) [m : Z.Marks [wideChosen layer]] :
    Gate Z v (Readable.bare [wideChosen layer]) ((Spec.Ex.leaf ⟨.weight, i + 1, "mask/wide/chosen*"⟩ [.on [v]]).val x.W) :=
  have : Z.Marks [boundedOf "wide_rank" 8 (layer ++ "/wide/chosen")] := m
  .cycle (name := "wide_rank") (mask := layer ++ "/wide/chosen") (n := 8) (A := []) (C := []) (h.star' (key := "wide/chosen") (by decide) ne) ⟨rfl, rfl⟩ nofun
omit h
theorem gate_dense (h : IntsWording x) [Z.Marks (intsDense layer)] :
    Gate Z v (Readable.bare (intsDense layer)) ((Spec.Ex.leaf ⟨.weight, i + 1, "mask/dense*"⟩ [.on [v]]).val x.W) := 
  have : Z.Marks [boundedOf "n0" 4 (layer ++ "/dense"), boundedOf "n0_groups" 64 (layer ++ "/dense_groups")] := ‹_›
  .split (name := "n0") (name' := "n0_groups") (mask := layer ++ "/dense") (mask' := layer ++ "/dense_groups")
    (Y.name ▸ h.split (by decide) i Y.lt) (by rw [String.append_assoc]; rfl)
theorem gate_wideDense (h : WideWording x) [Z.Marks (wideDense layer)] :
    Gate Z v (Readable.bare (wideDense layer)) ((Spec.Ex.leaf ⟨.weight, i + 1, "mask/wide/dense*"⟩ [.on [v]]).val x.W) := 
  have : Z.Marks [boundedOf "wide_dense" 4 (layer ++ "/wide/dense"), boundedOf "wide_dense_groups" 64 (layer ++ "/wide/dense_groups")] := ‹_›
  .split (name := "wide_dense") (name' := "wide_dense_groups") (mask := layer ++ "/wide/dense") (mask' := layer ++ "/wide/dense_groups")
    (Y.name ▸ h.split (by decide) i Y.lt)
    (by rw [String.append_assoc]; rfl)
include S in
omit Y in
theorem gate_live {u} (h : Wording id s x) (e : u = Menu.share ∨ u = Model.owner) [Z.Marks [boundedOf "expert0" 16]] :
    Gate Z v (Readable.bare (u :: intsExperts)) ((Spec.Ex.leaf ⟨.weight, 0, "live/experts"⟩ [.on [v]]).val x.W) := by
  have k := Gate.cycle (Z := Z) (v := v) (name := "expert0") (mask := "expert0") (A := [u]) (C := [axis "expert1" 4]) h.live
  rcases e with rfl | rfl <;> exact k ⟨(mul_one _).trans S.cards.2, rfl⟩ (KindZone.all _)
end Wording
/-- One more variable without a mask. -/
theorem Fit'.plain [KindZone Z] {D} (h : Fit' K Z x D) (v A) {l} [Names A l] (no : K.find v = none := by rfl)
    (free : ∀ s ∈ limited, stem s ∉ l.map stem := by decide +kernel) : Fit' K Z x ((v, A) :: D) := h.free no (KindZone.all A free)
/-- Tokens, keys and tiles. -/
abbrev tileSeats [Menu.Reach] (B : Batch) [Classy B] : Dict :=
  (tileVar B, [row, fold]) :: (Nemotron.Axis.keyspan B, [keySpan]) :: (Nemotron.Axis.key, [Model.key]) :: Seats.dict B
theorem Fit'.seats [Menu.Reach] [KindZone Z] (s : ∀ e, Ok e → K.switch.val x.W e = if Z.up then 1 else 0)
    (no : ∀ q ∈ K.axes, 5 < q.1.name ∧ q.1.name ≠ 19) : Fit' K Z x (tileSeats B) := 
  have n (v : Var) (h : v.name ≤ 5 ∨ v.name = 19) : K.find v = none := List.find?_eq_none.2 fun q m => by have := no q m; simp; omega
  (((tokens s fun q m => (no q m).1).plain _ _ (n _ (.inl le_rfl))).plain _ _ (n _ (.inl (Nat.le_succ 4)))).plain _ _ (n _ (.inr rfl))

/-! ## From a key's tensors -/
/-- The class's names. -/
@[reducible] def classBooks (shapes : List Model.Shape) (has : String → Nm → List Axes → Prop) (Format : Tensors → Prop) : Booked where
  has := has
  on name n g A := ∃ x ∈ shapes, ∃ cut, x.name = name ∧ (name, n, cut) ∈ bookings layers ∧ A = x.rows ++ x.columns ∧ g = (Menu.groupsOf cut A).map Readable.bare
  worded W := HasWording wordOf W.weights ∧ Format W.weights
/-- All weights of layers and ends have their names. -/
structure AllBooked [Booked] : Prop where
  ints : ∀ i < layers, BookedAt id s!"layer{i}" "ints" (i + 1) (intsWeights s!"layer{i}")
  super : ∀ i < layers, BookedAt id s!"layer{i}" "super" (256 + (i + 1)) (superWeights (B := superBounds) s!"layer{i}")
  wide : ∀ i < layers, BookedAt wideKey s!"layer{i}" "wide" (i + 1) (wideWeights s!"layer{i}")
  embedding : Booked.on "embedding/lines" ⟨.weight, 0, "embedding/lines"⟩ [Readable.bare ownedLines, Readable.bare channels] (ownedLines ++ channels)
  head : let A := boundedOf "head_byte" 3 :: channels
    Booked.on "head/lines" ⟨.weight, 0, "head/lines"⟩ [Readable.bare embeddingLines, Readable.bare A] (embeddingLines ++ A)
  unused : Booked.on "head/unused" ⟨.weight, 0, "head/unused"⟩ [Readable.bare embeddingLines] embeddingLines
omit O
/-- The masks that the declarations name. -/
def Limited : Prop := (∀ q ∈ modelMasks, Limit q.2.1 q.2.2.1) ∧ ∀ i < layers, ∀ q ∈ layerMasks, Limit (s!"layer{i}" ++ "/" ++ q.1) q.2
end Readable.Direct
