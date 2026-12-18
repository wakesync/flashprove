-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarSeats.lean: requests that take several slots, their parts. -/
import KL.SpecLayout
namespace KL.Far
open Spec
/-- A batch whose slots are chunks. The longest request has so many of them. With packed, a layout says who has which. -/
structure Seats extends Batch where
  parts : ℕ
/-- By a chunk's number: that of its request's first chunk, and its live rows. -/
structure Plan where
  (owner alive : ℕ → ℕ)
instance : Inhabited Plan := ⟨⟨id, id⟩⟩
namespace Seats
variable (B : Seats) (P : Plan)
def rows : ℕ := 32 * B.spans
def length : ℕ := B.parts * B.rows
def count : ℕ := B.cards * B.slots
/-- Early and late parts lie side by side. -/
def order (j : ℕ) : ℕ := if B.parts % 2 = 1 then j else if j % 2 = 0 then j / 2 else B.parts - 1 - j / 2
def place (p : ℕ) : ℕ := if B.parts % 2 = 1 then p else if 2 * p < B.parts then 2 * p else 2 * (B.parts - 1 - p) + 1
/-- The number of the chunk in a card's slot, and back. -/
def number (c s : ℕ) : ℕ := let i := c * B.slots + s; B.parts * (i / B.parts) + B.order (i % B.parts)
def seat (n : ℕ) : ℕ := B.parts * (n / B.parts) + B.place (n % B.parts)
def cardOf (n : ℕ) : ℕ := B.seat n / B.slots
def slotOf (n : ℕ) : ℕ := B.seat n % B.slots
def owner (n : ℕ) : ℕ := if B.packed then P.owner n else n / B.parts * B.parts
def alive (n : ℕ) : ℕ := if B.packed then P.alive n else B.rows
/-- The request that a slot holds, named by its first chunk, and the part of it. -/
def request (c s : ℕ) : ℕ := B.owner P (B.number c s)
def part (c s : ℕ) : ℕ := B.number c s - B.request P c s
/-- The index of row t of the request that begins with chunk f. -/
def at' (f t : ℕ) : List ℕ := [B.cardOf (f + t / B.rows), B.slotOf (f + t / B.rows), t % B.rows]
/-- A chunk begins a request, or goes on with that of a full chunk before it in its group. -/
def admits : Prop := ∀ n < B.count, (B.owner P n = n ∨ n % B.parts ≠ 0 ∧ B.owner P n = B.owner P (n - 1) ∧ B.alive P (n - 1) = B.rows) ∧ B.alive P n ≤ B.rows
/-- The first n rows from chunk f on are those of its request, and alive. -/
def Holds (f n : ℕ) : Prop := ∀ t < n, f + t / B.rows < B.count ∧ B.owner P (f + t / B.rows) = f ∧ t % B.rows < B.alive P (f + t / B.rows)
def ok : Prop := 0 < B.cards ∧ B.cards ≤ 8 ∧ 0 < B.slots ∧ 0 < B.spans ∧ 0 < B.parts ∧ B.parts < 17 ∧ B.parts ∣ B.count ∧ B.length ≤ 2 ^ 20 ∧ B.count ≤ 2 ^ 12
instance : Decidable B.ok := by unfold ok; infer_instance
variable {B P} {c s n t p j : ℕ}
theorem order_lt (h : j < B.parts) : B.order j < B.parts := by unfold order; split_ifs <;> omega
theorem place_lt (h : p < B.parts) : B.place p < B.parts := by unfold place; split_ifs <;> omega
theorem place_order (h : j < B.parts) : B.place (B.order j) = j := by unfold place order; split_ifs <;> omega
theorem order_place (h : p < B.parts) : B.order (B.place p) = p := by unfold place order; split_ifs <;> omega
theorem owner_le (a : B.admits P) (hn : n < B.count) : B.owner P n ≤ n ∧ n / B.parts * B.parts ≤ B.owner P n := by
  induction n with
  | zero => have := (a 0 hn).1; simp at this ⊢; omega
  | succ n ih =>
    rcases (a _ hn).1 with e | ⟨m, e, -⟩; · rw [e]; exact ⟨le_rfl, Nat.div_mul_le_self ..⟩
    rw [e, Nat.succ_div_of_mod_ne_zero m]; have := ih (by omega); exact ⟨by simp only [Nat.add_sub_cancel]; omega, this.2⟩
/-- A request's chunks follow one another. -/
theorem owner_between (a : B.admits P) (hn : n < B.count) (h : B.owner P n ≤ j) (h' : j ≤ n) : B.owner P j = B.owner P n ∧ (j < n → B.alive P j = B.rows) := by
  induction n with
  | zero => obtain rfl : j = 0 := by omega
            simp
  | succ n ih =>
    rcases h'.eq_or_lt with rfl | l; · simp
    rcases (a _ hn).1 with e | ⟨-, e, k⟩; · omega
    simp only [Nat.add_sub_cancel] at e k
    have := ih (by omega) (e ▸ h) (by omega)
    exact ⟨this.1.trans e.symm, fun _ => if q : j = n then q ▸ k else this.2 (by omega)⟩
namespace ok
variable (h : B.ok)
include h
theorem rows_pos : 0 < B.rows := Nat.mul_pos (by omega) h.2.2.2.1
theorem group_lt (hn : n < B.count) (hp : p < B.parts) : B.parts * (n / B.parts) + p < B.count := by
  obtain ⟨k, e⟩ := h.2.2.2.2.2.2.1
  have : n / B.parts < k := Nat.div_lt_of_lt_mul (e ▸ hn)
  rw [e]; nlinarith
theorem number_lt (hc : c < B.cards) (hs : s < B.slots) : B.number c s < B.count := h.group_lt (by unfold count; nlinarith) (order_lt (Nat.mod_lt _ h.2.2.2.2.1))
theorem seat_lt (hn : n < B.count) : B.cardOf n < B.cards ∧ B.slotOf n < B.slots :=
  ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h.group_lt hn (place_lt (Nat.mod_lt _ h.2.2.2.2.1))), Nat.mod_lt _ h.2.2.1⟩
theorem number_seat (n) : B.number (B.cardOf n) (B.slotOf n) = n := by
  have := place_lt (Nat.mod_lt n h.2.2.2.2.1)
  simp only [number, cardOf, slotOf, Nat.div_add_mod', seat]
  rw [Nat.mul_add_div h.2.2.2.2.1, Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, order_place (Nat.mod_lt n h.2.2.2.2.1), add_zero, Nat.div_add_mod]
theorem seat_number (hs : s < B.slots) : B.cardOf (B.number c s) = c ∧ B.slotOf (B.number c s) = s := by
  have := order_lt (Nat.mod_lt (c * B.slots + s) h.2.2.2.2.1)
  have e : B.seat (B.number c s) = B.slots * c + s := by
    simp only [number, seat]
    rw [Nat.mul_add_div h.2.2.2.2.1, Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, place_order (Nat.mod_lt _ h.2.2.2.2.1), add_zero, Nat.div_add_mod, mul_comm]
  rw [cardOf, slotOf, e, Nat.mul_add_div h.2.2.1, Nat.div_eq_of_lt hs, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]; exact ⟨rfl, rfl⟩
omit h in
theorem fixed (flat : B.packed = false) (P) : B.admits P := fun n _ => by
  simp only [owner, alive, flat, Bool.false_eq_true, if_false, le_refl, and_true]
  by_cases z : n % B.parts = 0; · exact .inl (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero z))
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by rcases n with _ | n; simp at z; rfl⟩
  exact .inr ⟨z, by rw [Nat.succ_div_of_mod_ne_zero z]; rfl⟩
variable (a : B.admits P) (hc : c < B.cards) (hs : s < B.slots)
include a hc hs
theorem request_add : B.request P c s + B.part P c s = B.number c s := Nat.add_sub_cancel' (owner_le a (h.number_lt hc hs)).1
theorem part_lt : B.part P c s < B.parts := by
  have := (owner_le a (h.number_lt hc hs)).2; have := Nat.lt_div_mul_add (a := B.number c s) h.2.2.2.2.1; have := h.2.2.2.2.1; unfold part request; omega
/-- Row t of a slot is this row of its request. -/
theorem at_row (ht : t < B.rows) : B.at' (B.request P c s) (B.part P c s * B.rows + t) = [c, s, t] := by
  have d : (B.part P c s * B.rows + t) / B.rows = B.part P c s := by rw [mul_comm, Nat.mul_add_div h.rows_pos, Nat.div_eq_of_lt ht]; rfl
  rw [at', d, h.request_add a hc hs, (h.seat_number hs).1, (h.seat_number hs).2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
end ok
end Seats
end KL.Far
