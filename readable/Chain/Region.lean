-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a layer's held tables and the public arrays of long attention mean. -/
import Chain.Distances
import Chain.Held
import Chain.Worlds
import Dyadic.Turns
import Dyadic.ToP
import Protocol.Chain.Layer
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Function
open Far (queries keyCard keySlot farAt)
open Bf16 (Frame exactly warmth)
twin_structureD Readable.Chain.Region Readable.Chain.Common
twinD Readable.Chain.common Readable.Chain.held Readable.Chain.codes Readable.Chain.reach Readable.Chain.Region.bound
open Chain
variable [M : Readable.Far] (i : ℕ)
local notation "K" => M.setting
local notation "Z" => M.frame
def heldNames : List Nm := ("rows" :: (if isTotal then [] else ["keys"]) ++ ["copies", "q_codes", "k_codes"]).map (⟨.cell, i, ·⟩)
abbrev queryGroups : List Axes := tokGroups ++ [Bfloat.heads, coordinates]
abbrev sourceGroups : List Axes := tokGroups ++ [[source], coordinates]
variable [Setting]
abbrev OnHeads := Sited (channelDict (Frame.head Z) Bfloat.heads) queryGroups (card :: [] ++ tokens.tail ++ (Bfloat.heads ++
    coordinates))
abbrev OnSources := Sited (channelDict (Frame.source Z) [source]) sourceGroups (card :: [] ++ tokens.tail ++ source ::
    coordinates)
variable [Booked] [S : Lengthy] (x : Both)
def Chain.Region.V.toP (r : Dy.Chain.Region.V) : Readable.Chain.Region.V :=
  ⟨r.number, r.q.toP, r.k.toP, r.rows.toP, r.picked.toP, r.live.toP, r.far.toP, r.bounds.map (·.toP), r.keys.toP⟩
structure Chain.Common.V.Is (C : Dy.Chain.Common.V) : Prop where
  rotation : C.rotation.axes = [trig, side, other] ∧ Dy.Is x [(Bf16.trig, [trig]), (Bf16.side, [side]), (Bf16.other,
      [other])] C.rotation
    ((datum "rotation" [Bf16.trig, Bf16.side, Bf16.other]).val x.W)
  warming : Dy.Is x ((warmth, [heat]) :: tokDict) C.warming ((Spec.Ex.sum Far.last (.leaf ⟨.data, 0, "heated"⟩
    [.on [batch.card, batch.slot, Far.last], .on [warmth]] * datum "is_last" [batch.span, Spec.pos, Far.last])).val x.W)
  toFirst : Dy.Is x [(keyCard slotted, home.take 1), (keySlot slotted, home.tail), (batch.card, [card]), (batch.slot,
      [slot])] C.toFirst
    ((Spec.Ex.leaf ⟨.data, 0, "to_first"⟩ [.on [batch.card, batch.slot], .on [keyCard slotted, keySlot slotted]]).val x.W)
/-- The region is that of layer i. -/
structure Chain.Region.V.Is (r : Dy.Chain.Region.V) (i : ℕ) (x : Both) : Prop where
  q : Sits x (channelDict (Frame.head Z) Bfloat.heads) r.q (Far.codes i (queries Z slotted i))
  k : Sits x (channelDict (Frame.source Z) [source]) r.k (Far.codes i (Far.keys Z slotted i))
  rows : Sits x ((Frame.head Z, Bfloat.heads) :: tokDict) r.rows (Far.rows Z slotted i)
  picked : Dy.Is x [(batch.card, [card]), (Frame.head Z, Bfloat.heads), (Frame.source Z, [source])] r.picked ((Far.picked Z
      slotted i).val x.W)
  far : Dy.Is x [(batch.card, [card])] r.far fun e => farAt x.W i (e batch.card)
  bits : (∀ i l, l.length = 5 → Bit (x.θ i l)) → ∀ q ∈ (heldRules K Z slotted i).bits, x.Bits q
  bounds : (∀ a ∈ r.bounds, a.Good) ∧ ((∀ a ∈ r.bounds, ∀ η, InRange η → Vanishes (a.val x.θ η)) ↔ ∀ z ∈ limits K Z slotted i,
      x.Zero z)
def Chain.Region.V.Laid (r : Dy.Chain.Region.V) : Prop := r.toP.Fine ∧
  (isTotal = false → Fields r.rows [("plus", 7), ("minus", 7), ("left", 7), ("square", 45), ("room", 62)] true) ∧
  r.picked.Good ∧ ∀ θ, (∀ i l, l.length = 5 → Bit (θ i l)) → ∀ η, InRange η → Bit (r.picked.val θ η)
def Reaches : Prop := (∀ q ∈ (heldRules K Z slotted i).bits, x.Bits q) ∧ (tieRules K Z slotted i).Hold x.W ∧
  (exactly ((Far.common Z slotted i).drop 3)).Hold x.W
end Readable.Direct.Dy
