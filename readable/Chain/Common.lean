-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The public arrays of long attention. -/
import Chain.Region
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Function
open Far (queries keyCard keySlot farAt)
open Bf16 (Frame exactly warmth)
variable [M : Readable.Far] [S : Lengthy]
instance : Name heat "heat" := ⟨rfl, rfl, rfl⟩
instance : Stands warmth [heat] 82 := ⟨rfl, rfl⟩
instance : Stands Far.last [axis "is_last" 2] 83 := ⟨rfl, rfl⟩
instance : Names home ["home", "home_slot"] := by unfold home; infer_instance
theorem slotted_ok : slotted.ok := S.seats ▸ S.ok.2.2.1
theorem seated_get {n} (h : n < M.cards * M.slots) : seated[n]? = some (slotted.number (n / M.slots) (n % M.slots)) := by
  rw [seated, List.getElem?_map, List.getElem?_range h]; rfl
theorem idxOf_seated {f} (h : f < slotted.count) : seated.idxOf f = slotted.seat f := by
  have o := slotted_ok; have lt : slotted.seat f < _ := o.group_lt h (Far.Seats.place_lt (Nat.mod_lt _ o.2.2.2.2.1))
  have m : f ∈ seated := List.mem_of_getElem? ((seated_get lt).trans (congrArg _ (o.number_seat f)))
  have := (List.getElem?_idxOf m).symm.trans (seated_get (by simpa [seated] using List.idxOf_lt_length_of_mem m))
  have u := o.seat_number (c := seated.idxOf f / M.slots) (Nat.mod_lt (seated.idxOf f) S.slots)
  rw [← Option.some.inj this] at u
  rw [← Nat.div_add_mod (seated.idxOf f) M.slots, ← u.1, ← u.2]; exact Nat.div_add_mod ..
variable [Setting] [Booked]
theorem Does.common : Does Dy.Chain.common.V fun C l => l = [] ∧ ∀ x, Known' x.W → C.Is x := by
  unfold Dy.Chain.common.V
  refine .made (makes_marking Names.bare) fun _ a => .made (makes_marking Names.bare) fun _ b => .made (makes_numbers Names.bare
      (by simp) (by decide))
    fun _ c => .made (makes_mapOf Names.bare (by simp [seated]; rfl)) fun _ d => .pure ⟨rfl, fun x ⟨V, k, s⟩ => ?_⟩
  replace s (key) := s ⟨.data, 0, key⟩ rfl
  have o := slotted_ok; have p : M.slots - 1 + 1 = M.slots := Nat.sub_add_cancel S.slots
  have seat {c t} (u : c ≤ M.cards - 1) (v : t ≤ M.slots - 1) : M.slots * c + t < slotted.count := by
    have := S.cards; show _ < M.cards * M.slots; nlinarith [show c + 1 ≤ M.cards by omega]
  refine ⟨⟨c.1, .shows c fun η e m => ?_⟩, .sum _ (.congr (.mul (.shows a fun η e m => ?_) (.shows b fun η e m => ?_)) fun _ _ _
      => (Ex.val_mul ..).symm)
    (Dict.valid _), .shows d fun η e m => ?_⟩
  · have := k.rotation _ (Nat.lt_succ_of_le (m.ok Bf16.trig)) _ (Nat.lt_succ_of_le (m.ok Bf16.side)) _ (Nat.lt_succ_of_le (m.ok
      Bf16.other))
    simp only [index, m.one Bf16.trig trig, m.one Bf16.side side, m.one Bf16.other other, volume_nil, volume_cons, one_mul,
        add_assoc] at this ⊢
    simp [datum, s, this]; rfl
  · have u := seat (m.ok batch.card) (m.ok batch.slot); have v : e Far.last < 2 := Nat.lt_succ_of_le (m.ok _)
    have w : e warmth < 256 := Nat.lt_succ_of_le (m.ok _); have := k.heated _ u _ v _ w
    have n : index [card, slot, axis "is_last" 2, heat] η = 256 * (2 * (M.slots * e batch.card + e batch.slot) + e Far.last) + e
        warmth := by
      simp only [index, m.one batch.card card, m.one batch.slot slot, m.one Far.last (axis "is_last" 2), m.one warmth heat]
      show M.slots * (2 * (256 * 1)) * _ + (2 * (256 * 1) * _ + (256 * 1 * _ + (1 * _ + 0))) = _; ring
    have z : Spec.Ix.val e (.on [batch.card, batch.slot, Far.last]) = 2 * (M.slots * e batch.card + e batch.slot) + e Far.last
        := by
      simp [Ix.val_on, val_radix_cons, KL.volume, KL.tops, Batch.slot, p]; ring
    simp [n, s, z, this, show heat.size = 256 from rfl, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, v, w, seated_get u,
        Far.truth,
      Far.Seats.part, Far.Seats.request, Far.Seats.owner, S.flat, Nat.mod_def (Far.Seats.number ..), mul_comm Chain.parts]
  · have v : e Far.last < 2 := Nat.lt_succ_of_le (m.ok _); have := k.last _ (m.ok batch.span) _ (Nat.lt_succ_of_le (m.ok
      Spec.pos)) _ v
    have n : index (position ++ [axis "is_last" 2]) η = 2 * (32 * e batch.span + e Spec.pos) + e Far.last := by
      simp only [position_eq, index_append, index, m.one batch.span span, m.one Spec.pos Model.pos,
          m.one Far.last (axis "is_last" 2)]
      simp [axis, Model.pos]
    simp [n, datum, s, this, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, v, Far.truth, eq_comm (a := e Far.last),
      show slotted.rows = positions from mul_comm ..]
  · have u := seat (m.ok batch.card) (m.ok batch.slot); have := k.first _ u _ (seat (m.ok (keyCard slotted)) (m.ok (keySlot
      slotted)))
    have z := idxOf_seated ((Nat.div_mul_le_self _ Chain.parts).trans_lt
      (o.number_lt (Nat.div_lt_of_lt_mul (u.trans_eq (mul_comm ..))) (Nat.mod_lt (e batch.slot) S.slots)))
    simp only [home, index, m.one batch.card card, m.one batch.slot slot, m.one _ _ (.head _), m.one _ _ (.tail _ (.head _))]
    simp [s, show slot.size = M.slots from rfl, axis, show batch.slot.top + 1 = M.slots from p, p, this, seated_get u, z,
        Far.truth,
      Far.Seats.request, Far.Seats.owner, S.flat]
end Readable.Direct.Dy
