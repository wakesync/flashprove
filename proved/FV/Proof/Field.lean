-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prime field's elements. Every 128-bit word stands for its residue z, so no spec has a premise on ranges. -/
import FV.Ok
import FV.Gen.Funs
import HashCoreProof.F128.Prime
open Aeneas Aeneas.Std Result Tie fv HashCore.F128
namespace FV.Field

/-- The field of the Lean verifier. -/
abbrev Z := ZMod p128
/-- The element that a word stands for. -/
def z (a : field.F) : Z := (a.val : ℕ)

@[simp] theorem z_zero : z 0#u128 = 0 := Nat.cast_zero
@[simp] theorem z_one : z 1#u128 = 1 := Nat.cast_one
theorem z_val (a : field.F) : (z a).val = a.val % p128 := ZMod.val_natCast ..

/-! ## Words -/

theorem c64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2^64 := by simp [UScalar.cast_val_eq]
theorem c128 (x : U64) : (UScalar.cast .U128 x).val = x.val := by simp
theorem sz : U128.size = 2^128 := by simp [U128.size, U128.numBits]
theorem mx : UScalar.max .U128 = 2^128 - 1 := by simp [U128.max_eq]
section open core UScalar
theorem wa : ∀ a b, val (num.U128.wrapping_add a b) = (val a + val b) % 2^128 := (·.bv.toNat_add ·.bv)
theorem ws : ∀ a b, val (num.U128.wrapping_sub a b) = (val a + (2^128 - val b)) % 2^128 := (·.bv.toNat_sub' (y := ·.bv))
theorem wa64 : ∀ a b, val (num.U64.wrapping_add a b) = (val a + val b) % 2^64 := (·.bv.toNat_add ·.bv)
end
theorem lt128 (x : U128) : x.val < 2^128 := x.bv.isLt
theorem lt64 (x : U64) : x.val < 2^64 := x.bv.isLt
theorem ltSize (x : Usize) : x.val < 2^64 :=
  x.bv.isLt.trans_le (Nat.pow_le_pow_right (by decide) System.Platform.numBits_le)
theorem gap_val : field.GAP.val = 38654705663 := by unfold field.GAP; rfl
theorem P_val : field.P.val = p128 := by unfold field.P; rw [p128_eq]; rfl
theorem gap_cast : (2 : Z) ^ 128 = field.GAP.val := by
  have : 2 ^ 128 = p128 + field.GAP.val := by rw [gap_val, p128_eq]; rfl
  have := congrArg (Nat.cast (R := Z)) this
  rwa [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_pow, Nat.cast_ofNat] at this

theorem carry_eq {x y w : U128} {c : Bool}
    (h : if x.val + y.val > UScalar.max .U128 then w.val + U128.size = x.val + y.val ∧ c = true else w.val = x.val + y.val ∧ c = false) :
    w.val + 2^128 * c.toNat = x.val + y.val := by
  rw [sz] at h; split at h <;> obtain ⟨e, rfl⟩ := h <;> simp <;> omega

@[step] theorem low_spec (x : U128) : field.low x ⦃ r => r.val = x.val % 2^64 ⦄ok := by
  unfold field.low; oend; exact c64 x

@[step] theorem high_spec (x : U128) : field.high x ⦃ r => r.val = x.val / 2^64 ⦄ok := by
  unfold field.high; ob (o_shr _ _) => i ⟨-, h⟩; oend
  have := lt128 x
  have h : i.val = x.val >>> 64 := h
  rw [c64, h]; omega

@[step] theorem join_spec (a b : U64) : field.join a b ⦃ r => r.val = a.val + 2^64 * b.val ⦄ok := by
  unfold field.join; simp only [lift, bind_tc_ok]; ob (o_shl _ _) => i ⟨-, h⟩; oend
  have h : i.val = (UScalar.cast .U128 b).val <<< 64 % 2^128 := h
  have := lt64 b
  have e : i.val = 2^64 * b.val := by rw [h, c128, Nat.shiftLeft_eq]; omega
  rw [UScalar.val_or, c128, e, ← Nat.two_pow_add_eq_or_of_lt (lt64 a), Nat.add_comm]

theorem half_val : field.HALF.val = 2^32 := by unfold field.HALF; rfl
theorem lo (x : U64) : (x % field.HALF) ⦃ r => r.val < 2^32 ∧ r.val = x.val % 2^32 ⦄ok :=
  ospec_mono (o_rem _ _) fun r h => by rw [half_val] at h; omega
theorem hi (x : U64) : (x / field.HALF) ⦃ r => r.val < 2^32 ∧ r.val = x.val / 2^32 ⦄ok :=
  ospec_mono (o_div _ _) fun r h => by have := lt64 x; rw [half_val] at h; omega

theorem half_mac_spec {a b c d : U64} (ha : a.val < 2^32) (hb : b.val < 2^32) (hc : c.val < 2^32) (hd : d.val < 2^32) :
    field.half_mac a b c d ⦃ r => r.val = a.val * b.val + c.val + d.val ⦄ok := by
  have m : a.val * b.val ≤ (2^32-1) * (2^32-1) := Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)
  unfold field.half_mac; simp only [lift, bind_tc_ok]; oend
  rw [wa64, wa64, show (core.num.U64.wrapping_mul a b).val = a.val * b.val % 2^64 from a.bv.toNat_mul b.bv]; omega

@[step] theorem mac_spec (a b c d : U64) : field.mac a b c d ⦃ l h => l.val + 2^64 * h.val = a.val * b.val + c.val + d.val ⦄ok := by
  have m : a.val * b.val ≤ (2^64-1) * (2^64-1) := Nat.mul_le_mul (Nat.le_pred_of_lt (lt64 a)) (Nat.le_pred_of_lt (lt64 b))
  have := lt64 c; have := lt64 d
  unfold field.mac; ob (o_any _) => _ _; split
  · ob (lo a) => _ a0; ob (lo b) => _ b0; ob (lo c) => _ c0; ob (lo d) => _ d0; ob (half_mac_spec a0.1 b0.1 c0.1 d0.1) => r hr
    ob (hi a) => _ a1; ob (hi c) => _ c1; ob (hi r) => _ r1; ob (half_mac_spec a1.1 b0.1 c1.1 r1.1) => s hs
    ob (hi b) => _ b1; ob (hi d) => _ d1; ob (lo s) => _ s0; ob (half_mac_spec a0.1 b1.1 d1.1 s0.1) => t ht
    ob (lo r) => _ r0; ob (lo t) => _ t0; ob (o_mul _ _) => u hu; ob (o_add _ _) => l hl; ob (hi s) => _ s1; ob (hi t) => _ t1
    ob (half_mac_spec a1.1 b1.1 s1.1 t1.1) => h hh; oend
    have both {x u v : ℕ} (p : u = x % 2^32) (q : v = x / 2^32) : x = u + 2^32 * v := by omega
    show l.val + 2^64 * h.val = _
    rw [both r0.2 r1.2] at hr; rw [both s0.2 s1.2] at hs; rw [both t0.2 t1.2] at ht
    rw [hl, hu, hh, half_val, both a0.2 a1.2, both b0.2 b1.2, both c0.2 c1.2, both d0.2 d1.2]
    zify at hr hs ht ⊢; linear_combination hr + 2^32 * (hs + ht)
  · simp only [lift, bind_tc_ok]
    ob (o_mul _ _) => t ht; step as ⟨l, hl⟩; step as ⟨h, hh⟩
    rw [hl, hh, Nat.mod_add_div, wa, wa, ht, c128, c128, c128, c128]; clear hl hh; omega

@[step] theorem gap_if_spec (c : Bool) : field.gap_if c ⦃ r => r.val = c.toNat * field.GAP.val ⦄ok := by
  unfold field.gap_if; simp only [lift, bind_tc_ok]; ob (o_mul _ _) => t ht; oend; rw [c128, ht, UScalar.cast_fromBool_val_eq]

@[step] theorem widening_spec (a b c : U128) : field.widening a b c ⦃ l h => l.val + 2^128 * h.val = a.val * b.val + c.val ⦄ok := by
  unfold field.widening
  step as ⟨a0, ha0⟩; step as ⟨b0, hb0⟩; step as ⟨c0, hc0⟩; step as ⟨w0, k, e0⟩
  step as ⟨a1, ha1⟩; step as ⟨c1, hc1⟩; step as ⟨m, n, e1⟩; step as ⟨b1, hb1⟩
  step as ⟨w1, l, e2⟩; step as ⟨w2, w3, e3⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩
  rw [hx, hy, ← Nat.mod_add_div a.val (2^64), ← Nat.mod_add_div b.val (2^64), ← Nat.mod_add_div c.val (2^64), ← ha0, ← ha1, ← hb0, ← hb1, ← hc0, ← hc1]
  zify at e0 e1 e2 e3 ⊢
  linear_combination e0 + 2^64 * (e1 + e2) + 2^128 * e3

/-! ## Reduction, in any ring where 2 ^ 128 is the gap -/

section
variable {R : Type} [CommRing R] {g : U64} (hg : (2 : R) ^ 128 = g.val)
include hg

theorem carried_spec (a : U128) : field.carried a g ⦃ r => (r.val : R) = a.val + 2^128 ⦄ok := by
  unfold field.carried; simp only [lift, bind_tc_ok]
  exact ospec_mono (o_add _ _) fun r h => by rw [h, c128, hg, Nat.cast_add]

theorem fold_spec (a : U128) (b : U64) : field.fold a b g ⦃ r => (r.val : R) = a.val + 2^128 * b.val ⦄ok := by
  unfold field.fold
  step as ⟨a0, h0⟩; step as ⟨l, h, e⟩; step as ⟨a1, h1⟩; step as ⟨u, c, f⟩
  have : l.val + 2^64 * u.val + 2^128 * c.toNat = a.val + b.val * g.val := by
    simp only [U64.size, U64.numBits] at f; split at f <;> obtain ⟨f, rfl⟩ := f <;> simp at e f ⊢ <;> omega
  replace := congrArg (Nat.cast (R := R)) this
  cases c
  · exact ospec_mono (join_spec _ _) fun r h => by rw [h, hg]; simpa [mul_comm] using this
  · simp only [if_true]; ob (join_spec _ _) => x hx
    refine ospec_mono (carried_spec hg _) fun r h => ?_
    rw [h, hx]; simp only [Bool.toNat_true] at this; push_cast at this ⊢; linear_combination this - b.val * hg

theorem reduce_spec (a b : U128) : field.reduce a b g ⦃ r => (r.val : R) = a.val + 2^128 * b.val ⦄ok := by
  unfold field.reduce
  step as ⟨a1, ha1⟩; step as ⟨b0, hb0⟩; step as ⟨m, hm⟩; step as ⟨b1, hb1⟩
  ob (fold_spec hg _ _) => x hx
  step as ⟨a0, ha0⟩; step as ⟨x0, hx0⟩; step as ⟨n, hn⟩; step as ⟨x1, hx1⟩
  refine ospec_mono (fold_spec hg _ _) fun r h => ?_
  rw [← Nat.mod_add_div x.val (2^64), ← hx0, ← hx1, hm] at hx
  rw [h, hn, ← Nat.mod_add_div a.val (2^64), ← Nat.mod_add_div b.val (2^64), ← ha0, ← ha1, ← hb0, ← hb1]
  push_cast at hx ⊢; linear_combination 2^64 * hx
end

/-! ## Elements from numbers, and back -/

@[step] theorem of_u64_spec (n : U64) : field.F.of_u64 n ⦃ r => z r = n.val ⦄ok := by
  unfold field.F.of_u64; simp only [lift, bind_tc_ok, ospec_ok, z, c128]

@[step] theorem of_usize_spec (n : Usize) : field.F.of_usize n ⦃ r => z r = n.val ⦄ok := by
  unfold field.F.of_usize; simp only [lift, bind_tc_ok, ospec_ok, z, UScalar.cast_val_eq]
  rw [Nat.mod_eq_of_lt ((ltSize n).trans (by decide))]

@[step] theorem of_i128_spec (n : I128) : field.F.of_i128 n ⦃ r => z r = n.val ⦄ok := by
  unfold field.F.of_i128
  step as ⟨u, hu⟩; step as ⟨t, ht⟩; step as ⟨r, le, hr⟩
  have b : -2^127 ≤ n.val ∧ n.val < 2^127 := n.hBounds
  have e : (u.val : ℤ) = n.val % 2^128 := by
    rw [hu, IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have : (r.val : ℤ) = n.val + p128 * if n.val < 0 then 1 else 0 := by
    rw [gap_val] at ht; rw [p128_eq]
    by_cases c : n.val < 0 <;> simp [c] at ht ⊢ <;> omega
  have := congrArg (Int.cast (R := Z)) this
  simpa [z] using this

@[step] theorem of_i64_spec (n : I64) : field.F.of_i64 n ⦃ r => z r = n.val ⦄ok := by
  unfold field.F.of_i64; simp only [lift, bind_tc_ok]
  exact ospec_mono (of_i128_spec _) fun r h => by rw [h]; simp

@[step] theorem of_192_spec (a : U128) (b : U64) : field.F.of_192 a b ⦃ r => z r = (a.val + 2^128 * b.val : ℕ) ⦄ok := by
  unfold field.F.of_192; ob (fold_spec gap_cast _ _) => r h; oend; rw [z, h]; push_cast; ring

@[step] theorem of_256_spec (a b : U128) : field.F.of_256 a b ⦃ r => z r = (a.val + 2^128 * b.val : ℕ) ⦄ok := by
  unfold field.F.of_256; ob (reduce_spec gap_cast _ _) => r h; oend; rw [z, h]; push_cast; ring

@[step] theorem value_spec (a : field.F) : field.F.value a ⦃ r => r.val = (z a).val ⦄ok := by
  have := lt128 a; have e := P_val
  unfold field.F.value; rw [z_val]; rw [p128_eq] at e ⊢
  split <;> rename_i c <;> rw [UScalar.lt_equiv, e] at c
  · oend; omega
  · exact ospec_mono (o_sub _ _) fun r h => by omega

@[step] theorem equals_spec (a b : field.F) : field.F.equals a b ⦃ r => r = decide (z a = z b) ⦄ok := by
  unfold field.F.equals; ob (value_spec a) => x hx; ob (value_spec b) => y hy; oend
  rw [decide_eq_decide, UScalar.eq_equiv, hx, hy]; exact (ZMod.val_injective _).eq_iff

@[step] theorem is_zero_spec (a : field.F) : field.F.is_zero a ⦃ r => r = decide (z a = 0) ⦄ok := by
  unfold field.F.is_zero; ob (value_spec a) => x hx; oend
  rw [decide_eq_decide, UScalar.eq_equiv, hx]; exact ZMod.val_eq_zero _

/-! ## Arithmetic -/

@[step] theorem add_spec (a b : field.F) : field.F.Insts.CoreOpsArithAddFF.add a b ⦃ r => z r = z a + z b ⦄ok := by
  unfold field.F.Insts.CoreOpsArithAddFF.add
  step as ⟨x, c, h⟩; step as ⟨k, hk⟩; step as ⟨y, d, f⟩
  have h := congrArg (Nat.cast (R := Z)) (carry_eq h); have f := congrArg (Nat.cast (R := Z)) (hk ▸ carry_eq f)
  push_cast at h f; simp only [z]
  cases d
  · oend; simp only [Bool.toNat_false, Nat.cast_zero] at f; linear_combination f + h - c.toNat * gap_cast
  · simp only [if_true]; ob (carried_spec gap_cast _) => r e; oend
    simp only [Bool.toNat_true, Nat.cast_one] at f; linear_combination e + f + h - c.toNat * gap_cast

@[step] theorem sub_spec (a b : field.F) : field.F.Insts.CoreOpsArithSubFF.sub a b ⦃ r => z r = z a - z b ⦄ok := by
  have done (r : U128) (h : (r.val + b.val) % p128 = a.val % p128) : z r = z a - z b :=
    eq_sub_of_add_eq ((Nat.cast_add ..).symm.trans ((ZMod.natCast_eq_natCast_iff' ..).2 h))
  have := lt128 a; have := lt128 b
  unfold field.F.Insts.CoreOpsArithSubFF.sub field.borrowed; simp only [lift, bind_tc_ok]
  ob (gap_if_spec _) => t ht
  have ht : t.val = if a.val < b.val then 38654705663 else 0 := by
    rw [ht, gap_val]; split <;> simp [*]
  split <;> rename_i c <;> rw [UScalar.lt_equiv, ws] at c
  · ob (o_sub _ _) => r h; oend; apply done
    rw [ws, ws, c128, gap_val] at h
    have : r.val + b.val = a.val + p128 * 2 := by rw [p128_eq]; split at ht <;> omega
    rw [this, Nat.add_mul_mod_self_left]
  · oend; apply done
    have : (core.num.U128.wrapping_sub (core.num.U128.wrapping_sub a b) t).val + b.val = a.val + p128 * if a.val < b.val then 1 else 0 := by
      rw [ws, ws, p128_eq]; split at ht <;> simp only [*, if_true, if_false] <;> omega
    rw [this, Nat.add_mul_mod_self_left]

@[step] theorem neg_spec (a : field.F) : field.F.Insts.CoreOpsArithNegF.neg a ⦃ r => z r = -z a ⦄ok :=
  ospec_mono (sub_spec _ _) fun r h => by simpa using h

@[step] theorem mul_add_spec (a b c : field.F) : field.F.mul_add a b c ⦃ r => z r = z a * z b + z c ⦄ok := by
  unfold field.F.mul_add; step as ⟨x, y, h⟩; step as ⟨r, hr⟩
  rw [hr, h]; push_cast; rfl

@[step] theorem mul_spec (a b : field.F) : field.F.Insts.CoreOpsArithMulFF.mul a b ⦃ r => z r = z a * z b ⦄ok :=
  ospec_mono (mul_add_spec _ _ _) fun r h => by simpa using h

@[step] theorem pow_spec (a : field.F) (e : U128) : field.F.pow a e ⦃ r => z r = z a ^ e.val ⦄ok := by
  refine loop_inv (fun s => z s.2.2 * z s.2.1 ^ s.1.val = z a ^ e.val) (by simp) ?_
  rintro ⟨k, x, y⟩ h
  dsimp only at h ⊢
  unfold field.F.pow_loop.body
  split
  · step as ⟨b, _, hb⟩
    refine ospec_bind (P := fun y' => z y' = z y * z x ^ (k.val % 2)) ?_ fun y' hy => ?_
    · split <;> rename_i c
      · exact ospec_mono (mul_spec _ _) fun r h => by rw [h, ← hb, c]; simp
      · oend; rw [show k.val % 2 = 0 by scalar_tac]; simp
    step as ⟨x', hx⟩; step as ⟨k', _, hk⟩
    rw [← h, hy, hx, hk, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
  · oend; rename_i c; dsimp only
    rw [← h, show k.val = 0 by simpa using c]; simp

theorem pow_eq_inv {p : ℕ} [Fact p.Prime] (h : 2 < p) (x : ZMod p) : x ^ (p - 2) = x⁻¹ := by
  by_cases c : x = 0
  · rw [c, zero_pow (by omega), inv_zero]
  · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one c])

@[step] theorem inverse_spec (a : field.F) : field.F.inverse a ⦃ r => z r = (z a)⁻¹ ⦄ok := by
  unfold field.F.inverse; ob (o_sub _ _) => e ⟨-, he⟩
  refine ospec_mono (pow_spec _ _) fun r h => ?_
  rw [h, he, P_val]; exact pow_eq_inv (by have := p128_gt; omega) _

end FV.Field
