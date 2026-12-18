-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checks of a reader who holds one request pass. -/
import Prover.Batch
noncomputable section
namespace Readable.Direct
open KL Model Finset Function
variable [Setting] [M : Outline] {Q : Seating.V} {x : Output.V} {own : String → Own} {h : Holder} {numbers : ℕ → ℕ → F}
  {key : String} {slot name : ℕ} {a : Arrays}
variable (Q) in
/-- The reader holds the request with this slot and name, as a client (number) or as a reader of bits (reveal). -/
structure Sits' (a : Arrays) (key : String) (slot name : ℕ) : Prop where
  parts : Q.parts = 1
  seat : (key = "number" ∧ slot < clientSlots ∧ a "verdict" [] = 0 ∨ key = "reveal" ∧ slot < M.slots) ∧ name < Readable.volume Q.names
  hot : ∀ k ∈ ["number", "reveal"], ∀ j < requests.V Q, a k [j] = if k = key ∧ j = Readable.volume Q.names * slot + name then 1 else 0
theorem Sits'.all (s : Sits' Q a key slot name) : requests.V Q = M.slots * Readable.volume Q.names := by simp [requests.V, s.parts]
theorem Sits'.lt (s : Sits' Q a key slot name) : slot < M.slots := by
  have : clientSlots ≤ M.slots := by unfold clientSlots; split <;> omega
  have := s.seat.1; omega
theorem Sits'.at (s : Sits' Q a key slot name) {k} (m : k ∈ ["number", "reveal"]) {i ξ} (lt : i < M.slots) (r : InRange ξ) :
    a k [Readable.volume Q.names * i + index Q.names ξ] = if k = key ∧ i = slot ∧ index Q.names ξ = name then 1 else 0 := by
  have u := index_lt r (A := Q.names) (Nat.zero_lt_of_lt s.seat.2)
  rw [s.hot k m _ ((below lt u).trans_eq s.all.symm)]
  exact if_congr (and_congr_right' ⟨Readable.digit_inj u s.seat.2, fun e => by rw [e.1, e.2]⟩) rfl rfl
/-- A sum over slots and names picks the seat. -/
theorem Sits'.pick (s : Sits' Q a key slot name) (n : Q.names.Nodup) {k} (m : k ∈ ["number", "reveal"]) {first size} (le : first + size ≤ M.slots)
    (f : ℕ → List ℕ → F) {η} (r : InRange η) (e : index Q.names η = name) : ∑ i ∈ range size, overAll (sizes Q.names) (fun is =>
      a k [Readable.volume Q.names * (first + i) + flat.V Q.names is] * f i is) =
      if k = key ∧ first ≤ slot ∧ slot < first + size then f (slot - first) (Q.names.map η) else 0 := by
  have one i (lt : i ∈ range size) : overAll (sizes Q.names) (fun is => a k [Readable.volume Q.names * (first + i) + flat.V Q.names is] * f i is) =
      if i = slot - first then if k = key ∧ first ≤ slot then f i (Q.names.map η) else 0 else 0 := by
    rw [overAll_sizes (η := 0) n, sumOn_index (g := fun j => if j = name then if k = key ∧ first + i = slot then f i (Q.names.map η) else 0 else 0) n .zero,
      sum_ite_eq', if_pos (mem_range.2 s.seat.2), ← ite_and]
    · exact if_congr (by constructor <;> (rintro ⟨⟩; simp_all <;> omega)) rfl rfl
    · intro ξ u _; rw [flat_map', s.at m (by have := mem_range.1 lt; omega) u]
      by_cases c : index Q.names ξ = name
      · simp [c, List.map_congr_left (index_inj u r (Nat.zero_lt_of_lt s.seat.2) (c.trans e.symm))]
      · simp [c]
  rw [sum_congr rfl one, sum_ite_eq', ← ite_and]
  exact if_congr (by rw [mem_range]; constructor <;> (rintro ⟨⟩; simp_all <;> omega)) rfl rfl
theorem maskOf_eq (s : Sits' Q (h.arrays own) key slot name) (n : Q.names.Nodup) {η} (r : InRange η) (e : index Q.names η = name) :
    maskOf Q own numbers h = maskAt Q numbers (own key).number slot (Q.names.map η) := by
  have k {k} m := s.pick n (k := k) m (first := 0) (zero_add _).le (maskAt Q numbers (own k).number) r e
  simp only [zero_add, Holder.arrays, Nat.zero_le, s.lt, and_true, Nat.sub_zero] at k
  simp only [maskOf, List.map, List.sum_cons, k (.head _), k (.tail _ (.head _))]
  rcases s.seat.1 with u | u <;> simp [u.1]
omit [Setting] M in
theorem inBox_names {A : Axes} {η} (p : Proper A) (r : InRange η) : InBox (A.map η) (sizes A) := by
  rw [sizes, InBox, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]; exact fun w m => r w (p.2.2 w m)
theorem Sendable.slots (G : Sendable Q x) (s : Sits' Q a key slot name) : x.first + x.slots.size ≤ M.slots :=
  Nat.le_of_mul_le_mul_left (G.room.trans_eq (s.all.trans (mul_comm ..))) G.names.volume_pos
variable (Q) in
/-- The notes on the output's masks. -/
def NotedOutput (x : Output.V) (holder key first : ℕ) : Prop := let n := Readable.volume Q.apart
  ∀ i < x.slots.size, Setting.future [holder, x.first + i, 0] = [key, first + n * i, n * x.slots.size, x.groups.length]
theorem short_mask (G : Sendable Q x) (s : Sits' Q (h.arrays own) key slot name) (m : x.holder ∈ ["number", "reveal"]) {id first}
    (noted : NotedOutput Q x (own x.holder).number id first) : short Q x (h.arrays own) (maskOf Q own numbers h)
      (fun η => numbers (2 * id + 2) (first + index (Output.told.V Q x) η)) = 0 := by
  obtain ⟨η, r, -, e⟩ := exists_index G.names.1 .zero s.seat.2
  rw [short, s.pick G.names.1 m (G.slots s) _ r e]; split; swap; · rfl
  obtain ⟨rfl, le, lt⟩ := ‹_ ∧ _›; obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨c, u⟩ := G.received (x.groups ≠ []) (x.first + i) _ (inBox_names G.names r)
  rw [maskOf_eq s G.names.1 r e, maskAt, noted i (by omega), Nat.add_sub_cancel_left, sub_eq_zero]
  simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, ne_eq, List.length_eq_zero_iff, u]
  refine sum_congr rfl fun a p => sum_congr rfl fun j q => congrArg (c a j * numbers (2 * id + 2) ·) ?_
  have := placeAt_told G (mem_range.1 p) (show i < _ by omega) (mem_range.1 q)
  rw [Output.told.V, index, this.1, this.2, volume_cons]; ring
/-- The seats of the outputs. -/
def seats (outputs : List Output.V) : List (String × ℕ) := outputs.flatMap fun x => (List.range x.slots.size).map fun i => (x.holder, x.first + i)
theorem held_eq (s : Sits' Q a key slot name) (G : Sendable Q x) (m : x.holder ∈ ["number", "reveal"]) {read : String → LeafV} (e : ∀ k, (read k).entry = a k) :
    Output.atHolder.V Q x read 1 = (seats [x]).count (key, slot) := by
  obtain ⟨η, r, -, u⟩ := exists_index G.names.1 .zero s.seat.2
  have n : (seats [x]).Nodup := by simpa [seats] using List.nodup_range.map fun _ _ => by simp
  refine (by simp only [Output.atHolder.V, e] : _ = _).trans ((s.pick G.names.1 m (G.slots s) 1 r u).trans ?_)
  rw [n.count]; push_cast
  refine if_congr ⟨fun k => ?_, fun k => ?_⟩ rfl rfl <;> simp only [seats, List.flatMap_singleton, List.mem_map, List.mem_range, Prod.mk.injEq] at *
  exacts [⟨slot - x.first, by omega, k.1, by omega⟩, let ⟨_, _, a, _⟩ := k; ⟨a, by omega⟩]
end Readable.Direct
