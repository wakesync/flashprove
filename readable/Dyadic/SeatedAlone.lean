-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Requests that have a slot to themselves. -/
import Dyadic.SafeguardLay
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [M : Bfloat] [S : Slotted] {x : Both} {D : Dict} {a : Tensor.V} {g : Env → ℤ}
def slotDict : Dict := [(ends.slot, [slot]), (ends.card, [card])]
theorem Dict.Valid.perm {E : Dict} (V : D.Valid) (p : D.Perm E) : E.Valid := ⟨(p.map _).nodup_iff.1 V.vars, (p.flatMap_right _).nodup_iff.1 V.nodup,
  fun a m => V.bare a ((p.flatMap_right _).mem_iff.2 m), fun q m => V.size q (p.mem_iff.2 m)⟩
theorem row_first : (D ++ rowDict ends).Perm ((ends.row, position) :: (D ++ slotDict)) := by
  show (D ++ (slotDict ++ [(ends.row, position)])).Perm _
  rw [← List.append_assoc]; exact List.perm_append_comm
theorem slot_sub : D ++ slotDict ⊆ D ++ rowDict ends := fun _ m => row_first.symm.subset (.tail _ m)
theorem volume_position : Readable.volume position = ends.rows := by rw [position_eq]; exact (mul_comm ..).trans (by simp [Model.pos, axis]; rfl)
theorem Match.row {η e} (m : Match (D ++ rowDict ends) η e) : index position η = e ends.row := (m.get (row_first.symm.subset (.head _))).symm
/-- The sum over the earlier rows of the slot, under weights w(row, earlier row). -/
theorem Is.earlier (c : Dict.Clear (D ++ rowDict ends)) (h : Is x (D ++ rowDict ends) a g) {b φ} {w : Env → ℕ → ℤ} (u : Has b x.θ φ)
    (s : ∀ ξ e, Match (D ++ rowDict ends) ξ e → φ ξ = w e (index (earlierAxes position) ξ)) :
    Is x (D ++ rowDict ends) (Tensor.summed.V (b * Tensor.rename.V a position (earlierAxes position)) (axis "lag1" 1 :: earlierAxes position))
      fun e => ∑ j ∈ range ends.rows, w e j * g (update e ends.row j) := by
  have V := c.1.perm row_first; have vol := volume_position
  have N : Names (axis "lag1" 1 :: earlierAxes [span, Model.pos]) ["lag1", "earlier_span", "earlier_pos"] :=
    .of_eq (by simp only [earlierAxes, span, Model.pos, axis, List.map]; decide +kernel) (by simp [Bare, earlierAxes, axis])
  rw [position_eq] at s V vol ⊢
  have size : ∀ p ∈ [span, Model.pos].zip (earlierAxes [span, Model.pos]), p.1.size = p.2.size := by simp [earlierAxes, axis]
  have ne : Model.pos ≠ span := fun e => Names.disjoint [Model.pos] [span] (by decide +kernel) _ (.head _) (e ▸ .head _)
  refine .of ((u.mul (h.has.rename Names.bare (fun a m => N.bare a (.tail _ m)) size)).summed (Names.nodup _) N.bare) fun η e m => ?_
  rw [sumOn_index (g := fun j => ((w e j * g (update e ends.row j) : ℤ) : F)) (Names.nodup _) m.range fun ξ r k => ?_]
  · rw [← vol]; simp [earlierAxes, axis]
  have m' : Match (D ++ rowDict ends) ξ e := ⟨r, m.ok, fun q y => ⟨(m.same q y).1.trans (index_congr fun a z => (k a fun n =>
    c.2 a (List.mem_flatMap.2 ⟨q, y, z⟩) ((N.sub.trans (.map _ (by decide +kernel))).subset (List.mem_map_of_mem n))).symm), (m.same q y).2⟩⟩
  have := (m'.mono slot_sub).cons V (ξ := ξ ∘ newName [span, Model.pos] (earlierAxes [span, Model.pos]))
    (fun w z => size_newName size w ▸ r _ (size_newName size w ▸ z)) fun a z => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at z
      simp [newName, earlierAxes, List.lookup, beq_false_of_ne z.1, beq_false_of_ne z.2]
  rw [h.2 _ _ (this.mono (position_eq ▸ row_first.subset)), s ξ e m']
  simp [index, newName, earlierAxes, List.lookup, beq_false_of_ne ne, show ξ (axis "lag1" 1) = 0 from Nat.lt_one_iff.1 (r _ Nat.one_pos)]
  exact .inl rfl
/-- backInSlot, where byPosition reads a mark at the depth d. -/
theorem makes_backInSlot {by' : Tensor.V → Tensor.V} {d : Env → ℕ} {lag} (h : ∀ (y : Atom.V) x D, Dict.Clear (D ++ rowDict ends) →
      Shows y (position ++ [axis "lag1" 1]) (fun η => if lag ≤ index (position ++ [axis "lag1" 1]) η then 1 else 0) →
      Is x (D ++ rowDict ends) (by' y) fun e => if lag ≤ d e then 1 else 0) :
    Makes (backInSlot.V by' a lag) fun b => ∀ x D g, Dict.Clear (D ++ rowDict ends) → Is x (D ++ rowDict ends) a g →
      Is x (D ++ rowDict ends) b fun e => if lag ≤ d e then g (update e ends.row (e ends.row - lag)) else 0 := by
  have b : Bare (position ++ [axis "lag1" 1]) := Names.bare
  refine (makes_mapOf (List.forall_mem_append.2 ⟨b, by simp [earlierAxes, axis]⟩) (by simp [positions, axis])).bind fun pick s =>
    (makes_marking b).bind fun y t => .pure fun x D g c u => ?_
  have k := h y x D c (by simpa using t)
  have lt {η e} (m : Match (D ++ rowDict ends) η e) : e ends.row < ends.rows := by have := m.ok ends.row; have := Fit.rows (E := ends); simp at *; omega
  refine (Is.earlier c u (w := fun e j => (if j = e ends.row - lag then 1 else 0) * if lag ≤ d e then 1 else 0) ((s.2 _).mul k.has) fun ξ e m => ?_).congr
    fun _ e m => by simp [(Nat.sub_le ..).trans_lt (lt m)]
  rw [k.2 ξ e m, index_append, m.row]
  simp [axis, show ξ ⟨"lag1", 1, false, 0, []⟩ = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos), positions, volume_position, lt m]
theorem seated_alone [T : Suits] (p : M.packed = false) (L) : Seated ends alone.V L := by
  have first (a s j) : ends.toBatch.first L a s j = 0 := if_neg (by rw [show ends.packed = false from p]; simp)
  have d (e) : depth ends L e = e ends.row := by simp [depth, Batch.start, first]
  refine ⟨T.terms, volume_position, fun _ s => .shows s fun η e m => by simp [d, m.row (D := [])],
    (makes_marking Names.bare).bind fun y s => .pure fun x => .shows s fun η e m => ?_,
    fun a lag => makes_backInSlot fun y x D _ s => .shows s fun η e m => ?_, fun a => .pure fun x D g c h => ?_⟩
  · rw [d, m.row (D := []), show Outline.terms.start = ends.start from rfl]; cases ends.start <;> simp
  · simp [d, index_append, m.row, axis, show η ⟨"lag1", 1, false, 0, []⟩ = 0 from Nat.lt_one_iff.1 (m.range _ Nat.one_pos)]
  · refine (((h.mono row_first.subset).sum ends.row (c.1.perm row_first)).mono slot_sub).congr fun _ _ _ => ?_
    simp [Fellow, first, Nat.sub_add_cancel (Fit.rows (E := ends))]
end Readable.Direct.Dy
