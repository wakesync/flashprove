-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Plain/Quick/QLib_c.lean: code that the program names. Mathlib-free.
-/
import Quick.Lib
import Plain.Quick.SumCore
namespace Quick
open HashCore HashCore.F

theorem loopGo_succ' {σ : Type} (f : Nat → σ → σ) (k i : Nat) (s : σ) : loopGo f (k + 1) i s = f (i + k) (loopGo f k i s) := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih => rw [loopGo, ih, loopGo]; congr 1; omega
@[simp] theorem loop_zero {σ : Type} (f : Nat → σ → σ) (s : σ) : loop 0 f s = s := rfl
theorem loop_succ {σ : Type} (n : Nat) (f : Nat → σ → σ) (s : σ) : loop (n + 1) f s = f n (loop n f s) := by
  simpa [loop] using loopGo_succ' f n 0 s

theorem pushN_eq {α : Type} (a : Array α) (n : Nat) (f : Nat → α) : pushN a n f = a ++ (Array.range n).map f := by
  induction n with
  | zero => simp [pushN]
  | succ n ih => rw [pushN, loop_succ, ← pushN, ih, Array.range_succ]; simp
theorem fill_eq {α : Type} (n : Nat) (f : Nat → α) : fill n f = (Array.range n).map f := by simp [fill, pushN_eq]
@[simp] theorem fill_size {α : Type} (n : Nat) (f : Nat → α) : (fill n f).size = n := by simp [fill_eq]
@[simp] theorem fill_getElem {α : Type} (n : Nat) (f : Nat → α) (i : Nat) (h : i < (fill n f).size) : (fill n f)[i] = f i := by
  simp [fill_eq]
@[simp] theorem fresh_eq (a : F) : fresh a = a := rfl

theorem cast_mod (n : Nat) : ((n % p : Nat) : F) = n := F.ext (by rw [F.val_natCast_c, F.val_natCast_c, Nat.mod_mod])

namespace Acc
set_option exponentiation.threshold 400
theorem val_def' (s : Acc) : s.val = (s.n : F) := rfl
@[simp] theorem val_room (s : Acc) : s.room.val = s.val := by
  rw [val_def', val_def', ← cast_mod, (room_ok s).2, cast_mod]
@[simp] theorem val_zero : zero.val = 0 := by simp [val_def', zero, n]
@[simp] theorem val_ofF (a : F) : (ofF a).val = a := by
  rw [val_def']; conv => rhs; rw [← F.cast_val_c a, val_def]
  simp [ofF, n]
@[simp] theorem fin_eq (s : Acc) : s.fin = s.val :=
  F.ext (by rw [val_def', F.val_natCast_c, ← (room_ok s).2, ← red_val _ (room_ok s).1, ← redJ_eq]; rfl)
theorem words (a : F) : a.w0.toNat < 2 ^ 55 ∧ a.w1.toNat < 2 ^ 55 ∧ a.w2.toNat < 2 ^ 55 := by
  have := a.ok; rw [p_lit] at this; omega
theorem rawU_n (s : Acc) (h : s.Sm) (x0 x1 x2 u : UInt64) (h0 : x0.toNat < 2 ^ 55) (h1 : x1.toNat < 2 ^ 55) (h2 : x2.toNat < 2 ^ 55) :
    (s.rawU x0 x1 x2 u).n = s.n + (x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat) * (u.toNat % 2 ^ 54) := by
  obtain ⟨g0, g1, g2, g3, -⟩ := h
  have e : (u * kR).toNat = 2 ^ 10 * (u.toNat % 2 ^ 54) := by
    rw [UInt64.toNat_mul, show kR.toNat = 1024 from rfl]; omega
  have hu : u.toNat % 2 ^ 54 < 2 ^ 54 := Nat.mod_lt _ (by decide)
  generalize u.toNat % 2 ^ 54 = v at *
  obtain ⟨l0, k0⟩ := mul54 (y := x0) e
  obtain ⟨l1, k1⟩ := mul54 (y := x1) e
  obtain ⟨l2, k2⟩ := mul54 (y := x2) e
  have b0 := Nat.mul_lt_mul'' hu h0
  have b1 := Nat.mul_lt_mul'' hu h1
  have b2 := Nat.mul_lt_mul'' hu h2
  rw [show (x0.toNat + 2 ^ 54 * x1.toNat + 2 ^ 108 * x2.toNat) * v = v * x0.toNat + 2 ^ 54 * (v * x1.toNat) + 2 ^ 108 * (v * x2.toNat) by grind]
  generalize v * x0.toNat = y0, v * x1.toNat = y1, v * x2.toNat = y2 at *
  simp only [rawU, n]
  rw [add_n rfl l0 (by omega), add_n rfl (add_n k0 l1 (by omega)) (by omega), add_n rfl (add_n k1 l2 (by omega)) (by omega),
    add_n rfl k2 (by omega)]
  omega
theorem val_macU (s : Acc) (a : F) (u : UInt64) : (s.macU a u).val = s.val + a * ((u.toNat % 2 ^ 54 : Nat) : F) := by
  have := rawU_n _ (room_ok s).1 _ _ _ u (words a).1 (words a).2.1 (words a).2.2
  rw [← val_def] at this
  rw [← val_room s, val_def', show (s.macU a u).n = _ from this, F.natCast_add, F.natCast_mul, F.cast_val_c, val_def']
theorem val_macU_lt (s : Acc) (a : F) {u : UInt64} (h : u.toNat < 2 ^ 54) : (s.macU a u).val = s.val + a * (u.toNat : F) := by
  rw [val_macU, Nat.mod_eq_of_lt h]
end Acc

end Quick
