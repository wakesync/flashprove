-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes, kinds and weights of a class, by name. -/
import Direct.TensorBounds
import Direct.ClassBooking
import Direct.Twins.MenuSchedule
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Model
open KL.Menu (Depth)
variable [Setting] {A : Axes} {name mask layer family kind : String} {n : ℕ}
def Lit (mask : String) (i : ℕ) : Prop := (Readable.maskNamed mask 0).On i
/-- The mask reads its n words, which are a run of ones. -/
class Bound (mask : String) (n : ℕ) : Prop where
  (words : ∀ i < n, maskValue (Readable.maskNamed mask n).words i = wordOf ("mask/" ++ mask) i) (fits : (Readable.maskNamed mask n).Fits n)
def boundedOf (name : String) (n : ℕ) (mask := name) : Axis := { axis name n with masks := [Readable.maskNamed mask n] }
@[simp] theorem bare_bounded : Readable.bare (boundedOf name n mask :: A) = axis name n :: Readable.bare A := rfl
omit [Setting] in
@[simp] theorem bare_axis : Readable.bare (axis name n :: A) = axis name n :: Readable.bare A := rfl
theorem Bound.word [h : Bound mask n] {i} (lt : i < n) : wordOf ("mask/" ++ mask) i = ind (Lit mask i) := (h.words i lt).symm.trans (h.fits.value lt)
theorem makes_bounded [Fact Sane] : Makes (bounded.V name n mask) fun a => a = boundedOf name n mask ∧ Bound mask n :=
  makes_newMask.bind fun _ ⟨e, h, q⟩ => .pure (by subst e; exact ⟨rfl, h.2, q⟩)
def channelTail : Axes := [axis "d1" 2, axis "d2" 2, axis "d3" 2, axis "d4" 2, axis "d" 32]
def intsHeads : Axes := [boundedOf "head0" 8, axis "head1" 2, axis "head2" 2]
def intsExperts : Axes := [boundedOf "expert0" 16, axis "expert1" 4]
def intsAxles : Axles := ⟨"ints", "", boundedOf "query" 16, intsHeads, intsExperts⟩
def intsDense (layer : String) : Axes := [boundedOf "n0" 4 (layer ++ "/dense"), boundedOf "n0_groups" 64 (layer ++ "/dense_groups")]
def intsRouted : Axes := [axis "routed0" 1, boundedOf "routed0_groups" 64]
def wideAxles : Axles := ⟨"wide", "wide/", axis "one_query" 1, [boundedOf "wide_head0" 32, axis "head1" 2, axis "head2" 2], [boundedOf "wide_expert" 32]⟩
def wideDense (layer : String) : Axes :=
  [boundedOf "wide_dense" 4 (layer ++ "/wide/dense"), boundedOf "wide_dense_groups" 64 (layer ++ "/wide/dense_groups")]
def wideChosen (layer : String) : Axis := boundedOf "wide_rank" 8 (layer ++ "/wide/chosen")
def superByte (layer : String) : Axis := boundedOf "byte" 3 (layer ++ "/bytes")
@[reducible] def superBounds [Depth] : Hybrid.Bounds := ⟨boundedOf "group" 8, boundedOf "member0" 8, boundedOf "key_head" 32, boundedOf "query0" 4,
  boundedOf "pick" Depth.picks.2, boundedOf "expert" 64, boundedOf "m0" (8192 / Depth.grain), [axis "s0" 1, boundedOf "s0_groups" 32], Depth.grain, 1, []⟩
variable [M : Outline]
def switchOf (m : View) (n : ℕ) : Mask := let s := m.switch.switch.get!; ⟨s!"{s.1}/{n}", n, { s.2 with step := 0 }, s⟩
def viewOf (layer family kind : String) : View := let name := s!"{layer}/{family}/{kind}"; let m : View := ⟨name, Readable.maskNamed name 1, slot⟩
  { m with slot := { slot with masks := [switchOf m M.slots] } }
omit M in
def Up (layer family kind : String) : Prop := Lit s!"{layer}/{family}/{kind}" 0
omit M in
abbrev Switch (layer family kind : String) : Prop := Bound s!"{layer}/{family}/{kind}" 1
/-- A weight's axes: the first with a bound, or else the first, takes the switch. -/
def laidOn (m : View) (A : Axes) : Axes := let i := (A.findIdx? (·.masks ≠ [])).getD 0
  A.set i { A[i]! with masks := A[i]!.masks ++ [switchOf m A[i]!.size] }
def shapeOf (m : View) (path : String) (rows columns : Axes) (bytes : ℕ) : Model.Shape :=
  ⟨path, (laidOn m (rows ++ columns)).take rows.length, (laidOn m (rows ++ columns)).drop rows.length, 8 * bytes⟩
/-! ## Weights: key, kind, the axes index by index, and all axes -/
abbrev Listing := List (String × String × List Axes × Axes)
/-- Those of ints and wide, with the indices of queries and keys, of experts by cards, and the groups of neurons. -/
def blockWeights (A : Axles) (Q H : List Axes) (E : Axis → Axes) (N N' : Axes) : Listing :=
  let D := channels; let c := [[pair], coordinate]; let three := [[Menu.byte KL.Ints.codeFinest], D]; let two := [inGroup, [Menu.byte KL.Ints.codeFine], D]
  let wide := Menu.coded KL.Ints.codeFinest; let fine := Menu.coded KL.Ints.codeFine; let own := owner :: A.experts
  [("q", "block", Q ++ c ++ three, A.queries ++ wide), ("k", "block", H ++ c ++ three, A.keys ++ wide), ("v", "block", H ++ c ++ three, A.keys ++ wide),
    ("first_k", "block", H ++ c, A.keys), ("first_v", "block", H ++ c, A.keys), ("o", "block", D :: Q ++ c, D ++ A.queries),
    ("gate", "block", N :: two, N ++ inGroup ++ fine), ("up", "block", N :: two, N ++ inGroup ++ fine), ("down", "block", [D, N, inGroup], D ++ (N ++ inGroup)),
    ("router", "experts", [E Menu.share, D], Menu.share :: A.experts ++ D), ("routed_gate", "experts", E owner :: N' :: two, own ++ (N' ++ inGroup) ++ fine),
    ("routed_up", "experts", E owner :: N' :: two, own ++ (N' ++ inGroup) ++ fine),
    ("routed_down", "experts", [E owner, D, N', inGroup], own ++ D ++ (N' ++ inGroup))]
def intsWeights (layer : String) : Listing :=
  blockWeights intsAxles [[intsAxles.query], intsHeads] [intsHeads] (· :: intsExperts) (intsDense layer) intsRouted
def wideQueries : List Axes := [[axis "one_query" 1, boundedOf "wide_head0" 32, axis "head1" 2], [axis "head2" 2]]
def wideHeads : List Axes := [[boundedOf "wide_head0" 32, axis "head1" 2], [axis "head2" 2]]
def wideWeights (layer : String) : Listing :=
  blockWeights wideAxles wideQueries wideHeads ([boundedOf "wide_expert" 32, ·]) (wideDense layer) [boundedOf "wide_group" 64] ++
  [("second_o", "o", channels :: wideQueries ++ [[pair], coordinate], channels ++ wideAxles.queries),
    ("second_down", "down", [channels, wideDense layer, inGroup], channels ++ (wideDense layer ++ inGroup))]
open Hybrid in
def superWeights [B : Bounds] (layer : String) : Listing :=
  let H := [[B.group], [B.member, axis "member1" 2]]; let X := H ++ [headChannels]; let BC := [[B.group], [side], states]; let W := [[three], D]
  let Q := [[B.query, axis "query1" 4], [B.keyHead], Hybrid.entries]; let K := [[B.keyHead], Hybrid.entries]; let L := quarters ++ inQuarter
  let E := [[home], [B.expert]]; let own := [[owner], [B.expert]]; let N := routedNeurons; let S := sharedNeurons
  let cut (key : String) := [(key ++ "_keep", [[axis "eighth" 8]]), (key ++ "_least", [[axis "eighth" 8]])]
  [("state_space", [("x", X ++ W), ("x_taps", X ++ [[tap]]), ("x_bias", X), ("bc", BC ++ W), ("bc_taps", BC ++ [[tap]]), ("bc_bias", BC), ("z", X ++ W),
      ("z_scale", X), ("step", H ++ W), ("step_scale", H), ("step_bias", H), ("rate", H), ("skip", H), ("floor", H)]),
    ("attention", [("q", Q ++ W), ("k", K ++ [D]), ("v", K ++ [D]), ("o", D :: Q)] ++ cut "o"),
    ("experts", [("router", E ++ [D]), ("router_scale", E), ("bonus", E), ("expert_scale", E), ("latent", [L, D]), ("grade", own ++ [N]),
      ("down", own ++ [[strand], inQuarter, N]), ("routed_out", [D, L]), ("shared_up", S :: W), ("shared_down", [D, S]), ("shared_down_scale", [D])] ++
      cut "shared_down" ++ [("up", own ++ [N, [superByte layer], L])]),
    ("narrow", ("out", D :: X) :: cut "out"), ("wide", ("wide_out", D :: X) :: cut "wide_out")].flatMap fun (kind, l) =>
    l.map fun (key, g) => (key, kind, g, g.flatten)
theorem shape_eq {m : View} {path rows columns bytes} : View.shape.V m path rows columns bytes = pure (shapeOf m path rows columns bytes) := rfl
variable [Fact Sane]
theorem makes_view : Makes (view.V layer family kind) fun m => m = viewOf layer family kind ∧ Switch layer family kind :=
  makes_newMask.bind fun _ ⟨e, h, q⟩ => .pure (by subst e; exact ⟨rfl, h.2, q⟩)
local macro "bounds" : tactic => `(tactic| ((repeat (refine makes_bounded.bind ?_; rintro _ ⟨e, -⟩; subst e)); exact .pure rfl))
omit M in
theorem makes_streamChannels : Makes streamChannels.V fun A => A = boundedOf "d0" 16 :: channelTail ∧ Bound "d0" 16 :=
  makes_bounded.bind fun _ ⟨e, h⟩ => .pure ⟨e ▸ rfl, h⟩
omit M in
theorem makes_inParts : Makes (inParts.V name (2 ^ 15) 128 mask) (· = [boundedOf name 4 mask, boundedOf (name ++ "_groups") 64 (mask ++ "_groups")]) := by
  simp only [inParts.V, List.mapM_cons, List.mapM_nil, String.append_empty]; bounds
omit M in
theorem makes_intsDense : Makes (Integer.dense.V layer) (· = intsDense layer ++ inGroup) :=
  makes_inParts.bind fun _ e => .pure (by simp only [e, intsDense, toString, String.append_assoc]; rfl)
omit M in
theorem makes_wideDense : Makes (Broad.dense.V layer) (· = wideDense layer ++ inGroup) :=
  makes_inParts.bind fun _ e => .pure (by simp only [e, wideDense, toString, String.append_assoc]; rfl)
omit M in
theorem makes_intsRouted : Makes Integer.routed.V (· = intsRouted ++ inGroup) := by
  simp only [Integer.routed.V, inParts.V, List.mapM_cons, List.mapM_nil]; bounds
omit M in
theorem makes_wideRouted : Makes Broad.routed.V (· = boundedOf "wide_group" 64 :: inGroup) := by bounds
omit M in
theorem makes_wideChosen : Makes (Broad.chosen.V layer) (· = wideChosen layer) := makes_bounded.mono fun _ => And.left
omit M in
theorem makes_superByte : Makes (Hybrid.byte.V layer) (· = superByte layer) := makes_bounded.mono fun _ => And.left
theorem makes_headInputs : Makes headInputs.V (· = boundedOf "head_byte" 3 :: channels) := by bounds
theorem makes_intsAxles (eight : M.cards = 8) : Makes Integer.axles.V (· = intsAxles) := by rw [Integer.axles.V, eight]; bounds
theorem makes_wideAxles (eight : M.cards = 8) : Makes Broad.axles.V (· = wideAxles) := by rw [Broad.axles.V, eight]; bounds
theorem makes_superBounds [Depth] (eight : M.cards = 8) : Makes Hybrid.bounds.V (· = superBounds) := by
  simp only [Hybrid.bounds.V, eight, inParts.V, List.mapM_cons, List.mapM_nil]; bounds
end Readable.Menu.Said
