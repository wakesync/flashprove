-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of a class whose requests lie on all cards. -/
import Direct.MenuEndsFit
import Direct.LongReveal
import Protocol.Hiding.Far.Ends
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Readable.Menu.Far
open KL.Menu (Depth)
open KL.Reach (Deal room)
variable [Setting] [Depth] {D : Llama.Dial} [M : Outline] [Deal]
/-- A slot of all cards holds a request. -/
abbrev farBatch : Batch := ⟨1, request.size, 8 * own.size, false⟩
class Dealing : Prop where
  chunks : Deal.n ∈ [2, 4, 8, 16]
variable [K : Classy room] [N : Dealing]
theorem far_sizes : request.size = 16 / Deal.n ∧ own.size = 32 * Deal.n ∧ 0 < request.size ∧ 0 < own.size := by
  have := N.chunks; have a := K.cards.2; have b := K.slots.1; have c := K.spans.1
  simp only [request, own, Far.seat, axis, card, cardAxis, slot, volume_cons, volume_nil, a, ← b, ← c]
  generalize Deal.n = n at *; revert n; decide
instance farOwnName : Name own "request_span" := ⟨rfl, rfl, rfl⟩
variable [Worded'] [T : ClassSuits D farBatch]
local notation "𝔼" => classEnds D farBatch
instance : @EndsFit spread 𝔼 :=
  have z := far_sizes; have c := K.cards.2
  have : Stands farBatch.slot [slot (M := spread)] 1 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel z.2.2.1).symm⟩
  have : Stands farBatch.card [] 0 := ⟨rfl, rfl⟩
  have : Stands farBatch.span [card, own] 2 := ⟨rfl, by simp [Batch.span, card, cardAxis, c]; omega⟩
  have : Stands (𝔼).row [card, own, Model.pos] 40 := ⟨rfl, by
    show M.cards * (own.size * (32 * 1)) = 32 * (8 * own.size) - 1 + 1; rw [c]; omega⟩
  have x : Listed [(farBatch.slot, [slot (M := spread)]), (farBatch.card, []), (farBatch.span, [card, own]), (Spec.pos, [Model.pos])] _ _ := inferInstance
  have y : Listed [(farBatch.slot, [slot (M := spread)]), (farBatch.card, []), ((𝔼).row, [card, own, Model.pos])] _ _ := inferInstance
  @EndsFit.mk spread 𝔼 (@Seats.mk spread _ _ [[], [slot (M := spread)], [card, own, Model.pos]] ⟨x.vars, x.names.wider, x.size⟩
      (.one (.tail _ (.head _)) (.one (.head _) (.two (A := [card, own]) (B := [Model.pos]) (.tail _ (.tail _ (.head _))) (by simp) .nil))) (.swap ..) (Names.wider (A := [own])))
    (agrees_class (B := room)) [] [card, own, Model.pos] rfl ⟨y.vars, y.names.wider, y.size⟩
theorem onCards_far (shut : M.terms.shut = 0) : @OnCards spread 𝔼 _ :=
  @OnCards.mk spread 𝔼 _ rfl rfl rfl shut (mul_one _) far_sizes.2.2.2 (Names.wider (x := .of_eq (l := ["earlier_request_span", "earlier_pos"])
    (by show [stem s!"earlier_{"request_span"}", stem s!"earlier_{"pos"}"] = _; decide +kernel)
    (List.forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩)))
theorem turns_far (far : Depth.far = true) : turns (M := spread) request.size = turns (M := spread) (𝔼).atOnce (𝔼).fewer := by
  have e : (𝔼).eased = false := show (Depth.parted && !Depth.far) = false by simp [far]
  have a : (𝔼).atOnce = request.size := by
    show (if Depth.far then (if true = true then max (4096 / (8 * own.size)) 1 else _) else _) = _
    have := N.chunks; rw [if_pos far, if_pos rfl, far_sizes.1, far_sizes.2.1]; generalize Deal.n = n at *; revert n; decide
  rw [Ends.Model.fewer, a, e]; rfl
/-- **The ends of a class**, for requests of several chunks. -/
theorem ended_far [Booked] [@Mannered spread] [@Guarded _ spread] [Limit "head_byte" 3] {H : Known} {Q} (far : Depth.far = true)
    (book : EndsBooked) (shut : M.terms.shut = 0) (q : SpreadOn (M := spread) 𝔼 Q) (all : M.unshown = [] ∧ M.terms.prompted = none)
    (ok : (𝔼).ok) (base : ∀ x, H x → Based (𝔼).data x.W ∧ x.Reads ⟨.weight, 0, "model/gain"⟩ (.flat "model/gain" [1]))
    {there storedThere storedBack pieces refused source back forth refusal view capped} :
    let E : Menu.Ends.V := ⟨spread, turns (M := spread) request.size, there, storedThere, storedBack, pieces, refused⟩
    Moves (B := room) (ns := request.size) (nw := own.size) (ax := [own]) E 𝔼 H source back forth refusal view capped →
    Ended E Q room (ending (ns := request.size) (nw := own.size) (ax := [own]) 𝔼 source back forth refusal view) H
      (·.Good (M := spread) []) (·.True (M := spread) []) inputByte capped :=
  have := topped_class (B := room) (D := D) (A := farBatch) (nw := own.size) (ax := [own]) ⟨rfl, far_sizes.2.2.1⟩
  have := onCards_far (D := D) shut
  ended_of (L := fun _ _ _ => false) rfl book (SpreadOn.seated (M := spread) q _) all.2 (fun x a => ⟨.flat ok (base x a).1, gain_word (base x a).2⟩) (turns_far far)
    (fun _ lt s => have s : Scored (M := spread) 𝔼 _ [card, own, Model.pos] _ _ := (SpreadOn.axes (M := spread) q).2.1 ▸ s
      ⟨s.good (M := spread) lt, s.true_iff (M := spread) lt rfl⟩) fun _ => q.reveal (M := spread) all
end Readable.Direct
