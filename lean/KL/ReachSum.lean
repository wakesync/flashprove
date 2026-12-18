-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSum.lean: a row's sum over its own segment and those of the far pieces. -/
import KL.ReachMenu
import KL.ReachMath
namespace KL.Reach
open Finset Function Spec Nemotron Deal
open Ints (Here)
variable [Deal]
/-- up is the switch of the far pieces. -/
def gathered (up own : Ex) (f : ℕ → Ex) : Ex := own + up * .total ((List.range pieces).map fun l => given l (f l))
/-- The first key of segment x of piece l. -/
def farStart (l a x : ℕ) : ℕ := 2048 * (4 * keys l a + (2 * (l % 2) + x))
variable {W : World} {e : Env} {a s r l x : ℕ} {far : Bool} (ok : Deal.ok)
theorem time_is (hr : r < 8192) : time a s r / 8192 = chunk a s ∧ time a s r % 8192 = r := by unfold time; omega
theorem reads_own (hr : r < 8192) : Reads far (time a s r) (time a s 0) r := .inl (by unfold time; omega)
include ok
theorem reads_far (hr : r < 8192) (hl : l < pieces) (hx : x < 2) : Reads true (time a (asks l a) r) (farStart l a x) 2047 := by
  have := keys_lt (a := a) ok hl; exact .inr ⟨_, by unfold halves time; simp; omega, rfl, rfl⟩
/-- Each segment is the row's own or one of a piece. -/
theorem reads_cases (hs : s ≤ 1) (hr : r < 8192) {o k} (h : Reads far (time a s r) o k) : o = time a s 0 ∧ k = r ∨ far ∧ ∃ l < pieces, asks l a = s ∧ ∃ x < 2, o = farStart l a x ∧ k = 2047 := by
  have t := time_is (a := a) (s := s) hr
  rcases h with h | ⟨σ, m, h⟩; · exact .inl (by unfold time at *; omega)
  cases far; · cases m
  simp only [halves, if_true, t.1] at m
  obtain ⟨l, u, v, w⟩ := piece_of (a := a) (j := σ / 4) ok hs (by omega) (p := σ / 2 % 2) (by omega)
  exact .inr ⟨rfl, l, u, v, σ % 2, by omega, by unfold farStart; omega, h.2⟩
/-- Where a far key lies. -/
theorem far_key (ha : a ≤ 7) (hl : l < pieces) (x k) : let j := keys l a; let b := cardOf (request a) j
    (b ≤ 7 ∧ slotOf j ≤ 1 ∧ request b = request a) ∧ time b (slotOf j) (4096 * (l % 2) + 2048 * x + k) = farStart l a x + k := by
  have u := keys_lt (a := a) ok hl; have c := chunk_lt (a := a) (s := asks l a) ok; have z := seated (ρ := request a) (j := keys l a) ok (by omega)
  exact ⟨⟨z.2.2.2 (request_lt ok ha), z.2.2.1, z.1⟩, by rw [time, z.2.1, farStart]; omega⟩
theorem val_gathered (hW : Based data W) (H : Here room a s r e) {up own : Ex} {f : ℕ → Ex} {F : ℕ → ℕ → ℤ} (sw : up.val W e = if far then 1 else 0) (h : own.val W e = F (time a s 0) r)
    (k : far → ∀ l < pieces, asks l a = s → ∀ x < 2, (f l).val W (update e room.slot x) = F (farStart l a x) 2047) : (gathered up own f).val W e = segs far (time a s r) F := by
  have p := place H.ok; rw [H.card, H.slot, H.row] at p
  have t := time_is (a := a) (s := s) p.2.2
  rw [gathered, Ex.val_add, Ex.val_mul, sw, h, segs, t.1, t.2, halves, t.1]
  cases far; · simp [time]
  rw [Ex.val_total, List.map_map, sum_map_range, sum_congr rfl (g := fun l => if s = asks l a then ∑ x ∈ range 2, F (2048 * (4 * keys l a + (2 * (l % 2) + x))) 2047 else 0) fun l m => ?_,
    sum_pieces ok p.2.1 fun j q => ∑ x ∈ range 2, F (2048 * (4 * j + (2 * q + x))) 2047, if_pos rfl, if_pos rfl, one_mul, mul_comm 4, sum_range_mul fun σ => F (2048 * σ) 2047,
    sum_congr rfl fun j _ => (sum_range_mul (fun y => F (2048 * (4 * j + y)) 2047) 2 2).symm]; · rfl
  rw [comp, val_given hW H.ok (mem_range.1 m), H.card, H.slot]
  exact if_ctx_congr .rfl (fun u => sum_congr rfl fun x y => k rfl l (mem_range.1 m) u.symm x (mem_range.1 y)) fun _ => rfl
omit ok [Deal] in
theorem _root_.KL.Ints.Here.aside (H : Here room a s r e) (hx : x < 2) : Here room a x r (update e room.slot x) := ⟨H.ok.update (Nat.le_of_lt_succ hx), by simp [H.card], by simp, by simpa [row] using H.row⟩
end KL.Reach
