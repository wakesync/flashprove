-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MontMat.lean: a matrix of bits, times numbers modulo q: its products with their two words are whole numbers. -/
import KL.WordOk
namespace KL.Word.Mont
open KL.Run Finset
variable {c : Modulus}
@[inline] def part (high : Bool) (a : Mont c) : W := ⟨if high then a.1.hi else a.1.lo, 0, (UInt64.toNat_lt _).trans (by decide)⟩
def lifted (u : Array W → Vec W) (w : Array (Mont c)) : Vec (Mont c) := let a := u (w.map (part false)); let b := u (w.map (part true)); let k := ofWord c ⟨0, 1, by decide⟩; let e := #[1]
  .of fun i => times c (a.dot i 0 e 0 0 1) (1 : Mont c).1 (1 : Mont c).2 + times c (b.dot i 0 e 0 0 1) k.1 k.2
theorem lifted_get {u : Array W → Vec W} {g : ℕ → W} {n i} (h : n < 2 ^ 60) (bit : ∀ t, g t = 0 ∨ g t = 1) (e : ∀ w, (u w).get i = sumFrom (fun t => g t * w.getD t 0) n 0 0) (w : Array (Mont c)) :
    (lifted u w).get i = sumFrom (fun t => (if g t = 1 then 1 else 0) * w.getD t 0) n 0 0 := meant_inj <| by
  have by' (a : W) (b : Mont c) : (times c a b.1 b.2).meant = a.val * ((2 ^ 128 : ℕ) : ZMod c.q.val)⁻¹ * b.meant := by rw [meant, times_val, meant]; ring
  have map (v t) : (w.map (part v)).getD t 0 = part v (w.getD t 0) := by by_cases k : t < w.size <;> simp [k]; cases v <;> rfl
  have val (v) : ∀ n < 2 ^ 60, let s := ∑ t ∈ range n, g t * part v (w.getD t 0); s.val ≤ n * 2 ^ 64 ∧ s.val = ∑ t ∈ range n, if g t = 1 then (part v (w.getD t 0)).val else 0 := fun n k => by
    induction n with
    | zero => exact ⟨Nat.zero_le _, rfl⟩
    | succ n ih =>
      have ih := ih (by omega); have : (part v (w.getD n 0)).val < 2 ^ 64 := UInt64.toNat_lt _
      simp only [sum_range_succ] at ih ⊢
      rcases bit n with z | z <;> simp only [z, zero_mul, one_mul, add_zero, zero_ne_one, if_false, if_true, val_add]
      exacts [⟨by omega, ih.2⟩, by rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨by omega, by rw [ih.2]⟩]
  simp only [lifted, Vec.of, Vec.dot_ok, sumFrom_zero, range_one, sum_singleton, meant_add, by', meant_word, mul_zero, add_zero, e, map, show (#[1] : Array W).getD 0 0 = 1 from rfl, mul_one, (val _ n h).2]
  refine .trans ?_ (map_sum same ..).symm
  simp only [Nat.cast_sum, sum_mul, ← sum_add_distrib, show meant (1 : Mont c) = 1 from map_one same]
  refine sum_congr rfl fun t _ => ?_
  split
  · have (a b : ℕ) (z : ZMod c.q.val) : (a + 2 ^ 64 * 0 : ℕ) * z * 1 + (b + 2 ^ 64 * 0 : ℕ) * z * (0 + 2 ^ 64 * 1 : ℕ) = (a + 2 ^ 64 * b : ℕ) * z := by push_cast; ring
    rw [one_mul]; exact this ..
  · rw [zero_mul, map_zero, Nat.cast_zero]; ring
def mat (c : Modulus) (M : Mat W) (h : M.bits ∧ M.size true < 2 ^ 60 ∧ M.size false < 2 ^ 60 ∧ M.tile * M.size false < 2 ^ 60) : Mat (Mont c) where
  f i j := if M.f i j = 1 then 1 else 0
  size := M.size
  times left := lifted (M.times left)
  ok left w i := (lifted_get (by cases left <;> simp only [h]) (fun t => by split <;> exact M.bits_ok h.1 ..) (M.ok left · i) w).trans (by cases left <;> rfl)
  bits := true
  bits_ok _ _ _ := by split <;> simp
  tile := M.tile
  tiled := lifted M.tiled
  tiled_ok w i := lifted_get h.2.2.2 (fun _ => M.bits_ok h.1 ..) (M.tiled_ok · i) w
end KL.Word.Mont
