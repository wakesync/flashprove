-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PrimePow.lean: powers modulo c. -/
import KL.Mont
namespace KL
open Word
def powMod (c b e : ℕ) : ℕ :=
  if e = 0 then 1 % c else
    let r := powMod c (b * b % c) (e / 2)
    if e % 2 = 1 then b * r % c else r
decreasing_by omega
theorem powMod_eq (c b e : ℕ) : powMod c b e = b ^ e % c := by
  fun_induction powMod c b e with
  | case1 b => simp
  | case2 b e _ r h ih =>
    rw [show r = _ from ih, ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_two, ← pow_mul, ← pow_succ']; congr 2; omega
  | case3 b e _ r h ih =>
    rw [show r = _ from ih, ← Nat.pow_mod, ← pow_two, ← pow_mul]; congr 2; omega
/-- x ^ 2 ^ n times b to the last n bits of w. -/
def climb {c : Modulus} (b : @& Mont c) (w : UInt64) : ℕ → Mont c → Mont c
  | 0, x => x
  | n + 1, x => let y := x * x; climb b w n (if w >>> n.toUInt64 &&& 1 = 1 then y * b else y)
theorem climb_eq {c : Modulus} (b : Mont c) (w) : ∀ n ≤ 64, ∀ x, (climb b w n x).meant = x.meant ^ 2 ^ n * b.meant ^ (w.toNat % 2 ^ n)
  | 0, _, x => by simp [climb, Nat.mod_one]
  | n + 1, h, x => by
    have : (w >>> n.toUInt64 &&& 1).toNat = w.toNat / 2 ^ n % 2 := by simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show n < 64 by omega)]
    rw [climb, climb_eq b w n (by omega), Nat.mod_pow_succ, ← this]
    split <;> rename_i g
    · rw [g, Mont.meant_mul, Mont.meant_mul]; simp only [UInt64.toNat_one]; ring
    · rw [← UInt64.toNat_inj, UInt64.toNat_one] at g
      rw [show (w >>> n.toUInt64 &&& 1).toNat = 0 by omega, Mont.meant_mul]; ring
def powFast (c b e : ℕ) : ℕ := match Modulus.of c with
  | some m => if c = m.q.val ∧ e < 2 ^ 128 then let b : Mont m := (b : ℤ); (climb b e.toUInt64 64 (climb b (e / 2 ^ 64).toUInt64 64 1)).out.val else powMod c b e
  | none => powMod c b e
@[csimp] theorem powMod_fast : @powMod = @powFast := funext₃ fun c b e => by
  unfold powFast; split; swap; rfl
  split; swap; rfl
  obtain ⟨rfl, h⟩ := ‹_ ∧ _›
  rw [Mont.out_val, climb_eq _ _ _ le_rfl, climb_eq _ _ _ le_rfl, show Mont.meant 1 = 1 from map_one Mont.same, one_pow, one_mul, ← pow_mul, ← pow_add, Mont.meant_int, Int.cast_natCast, ← Nat.cast_pow, ZMod.val_natCast, powMod_eq]
  congr 2; simp; omega
end KL
