-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/Bin/Field.lean: B and K of ThirdParty/BoringSSL/Bin.lean as fields, through the quotient rings of
Theory/Hz/Fields.
-/
import ThirdParty.BoringSSL.Bin
import Theory.Hz.Fields
namespace HashCore
open Polynomial

namespace Bf

/-- The quotient ring's element with a symbol's bits. -/
noncomputable def toB (a : Bf) : Hz.Fields.B := Hz.Fields.val a.v.toNat

theorem ext_v {a b : Bf} (h : a.v.toNat = b.v.toNat) : a = b := by
  cases a; cases b; congr; exact UInt64.toNat_inj.1 h

theorem v_lt (a : Bf) : a.v.toNat < 2 ^ 64 := a.v.toNat_lt

theorem mulT_toNat (a : Bf) : a.mulT.v.toNat = Hz.Fields.mulT a.v.toNat := by
  have h := a.v_lt
  have e : (if a.v >>> 63 = 1 then (27 : UInt64) else 0).toNat
      = if a.v.toNat.testBit 63 then 27 else 0 := by
    have e1 : (a.v >>> 63).toNat = a.v.toNat / 2 ^ 63 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have e2 : (a.v >>> 63 = 1) ↔ a.v.toNat.testBit 63 = true := by
      rw [← UInt64.toNat_inj, e1, Nat.testBit_eq_decide_div_mod_eq]
      have : a.v.toNat / 2 ^ 63 < 2 := by omega
      simp only [UInt64.toNat_one, decide_eq_true_eq]
      omega
    by_cases c : a.v.toNat.testBit 63 = true
    · rw [if_pos (e2.2 c), if_pos c]; rfl
    · rw [if_neg (fun x => c (e2.1 x)), if_neg c]; rfl
  simp only [mulT, Hz.Fields.mulT, UInt64.toNat_xor, e]
  congr 1

theorem horner_toNat (a b : Bf) (n : ℕ) :
    (horner a b n).v.toNat = Hz.Fields.horner a.v.toNat b.v.toNat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (if b.v.toNat.testBit (63 - n) then a.v else 0).toNat
        = if b.v.toNat.testBit (63 - n) then a.v.toNat else 0 := by split <;> rfl
    simp only [horner, Hz.Fields.horner, UInt64.toNat_xor, e, mulT_toNat, ih, Bf.toNat]

theorem val_eq_zero {n : ℕ} (hn : n < 2 ^ 64) (h : Hz.Fields.val n = 0) : n = 0 := by
  classical
  set q : (ZMod 2)[X] := ∑ i ∈ Finset.range 64, if n.testBit i then X ^ i else 0 with hq
  have e : AdjoinRoot.mk Hz.Fields.f q = Hz.Fields.val n := by
    rw [hq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [map_pow, AdjoinRoot.mk_X]; rfl
    · rw [map_zero]
  rw [h] at e
  have hd : q.degree < Hz.Fields.f.degree := by
    rw [degree_eq_natDegree Hz.Fields.f_monic.ne_zero, Hz.Fields.f_natDegree]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (by exact WithBot.bot_lt_coe _)).2 fun i hi => ?_
    split
    · rw [degree_X_pow]; exact_mod_cast Finset.mem_range.1 hi
    · rw [degree_zero]; exact WithBot.bot_lt_coe _
  have q0 : q = 0 := eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 e) hd
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit]
  by_cases hi : i < 64
  · have c := congrArg (fun r => r.coeff i) q0
    simp only [hq, finset_sum_coeff, coeff_zero] at c
    rw [Finset.sum_eq_single i (fun j _ hj => by
        split
        · rw [coeff_X_pow, if_neg (Ne.symm hj)]
        · rw [coeff_zero]) (fun c => absurd (Finset.mem_range.2 hi) c)] at c
    by_contra hb
    simp [Bool.eq_true_of_not_eq_false hb] at c
  · exact Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right two_pos (by omega)))

theorem toB_injective : Function.Injective toB := fun a b h => by
  have h2 : Hz.Fields.val (a.v.toNat ^^^ b.v.toNat) = 0 := by
    rw [Hz.Fields.val_xor]
    have h' : Hz.Fields.val a.v.toNat = Hz.Fields.val b.v.toNat := h
    rw [h']
    linear_combination Hz.Fields.val b.v.toNat * Hz.Fields.two_zero
  have := val_eq_zero (Nat.xor_lt_two_pow a.v_lt b.v_lt) h2
  exact ext_v (Nat.xor_eq_zero_iff.1 this)

theorem toB_add (a b : Bf) : toB (a + b) = toB a + toB b := by
  change Hz.Fields.val (a.v ^^^ b.v).toNat = _
  rw [UInt64.toNat_xor, Hz.Fields.val_xor]; rfl

theorem toB_mul (a b : Bf) : toB (a * b) = toB a * toB b := by
  change Hz.Fields.val (horner a b 64).v.toNat = _
  rw [horner_toNat]
  exact Hz.Fields.val_mulB _ _

theorem toB_zero : toB 0 = 0 := by
  change Hz.Fields.val 0 = 0
  simp [Hz.Fields.val]

theorem toB_one : toB 1 = 1 := Hz.Fields.val_one

theorem toB_add_self (a : Hz.Fields.B) : a + a = 0 := by
  linear_combination a * Hz.Fields.two_zero

instance : Neg Bf := ⟨id⟩

/-- B as a commutative ring. -/
instance commRing : CommRing Bf where
  add := (· + ·)
  zero := 0
  one := 1
  mul := (· * ·)
  neg := id
  sub := (· + ·)
  add_assoc a b c := toB_injective (by simp only [toB_add, add_assoc])
  zero_add a := toB_injective (by simp only [toB_add, toB_zero, zero_add])
  add_zero a := toB_injective (by simp only [toB_add, toB_zero, add_zero])
  add_comm a b := toB_injective (by simp only [toB_add, add_comm])
  mul_assoc a b c := toB_injective (by simp only [toB_mul, mul_assoc])
  one_mul a := toB_injective (by simp only [toB_mul, toB_one, one_mul])
  mul_one a := toB_injective (by simp only [toB_mul, toB_one, mul_one])
  left_distrib a b c := toB_injective (by simp only [toB_mul, toB_add, mul_add])
  right_distrib a b c := toB_injective (by simp only [toB_mul, toB_add, add_mul])
  zero_mul a := toB_injective (by simp only [toB_mul, toB_zero, zero_mul])
  mul_zero a := toB_injective (by simp only [toB_mul, toB_zero, mul_zero])
  mul_comm a b := toB_injective (by simp only [toB_mul, mul_comm])
  neg_add_cancel a := toB_injective (by
    change toB (a + a) = toB 0
    rw [toB_add, toB_zero, toB_add_self])
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The ring isomorphism's forward map. -/
noncomputable def toBHom : Bf →+* Hz.Fields.B where
  toFun := toB
  map_one' := toB_one
  map_mul' := toB_mul
  map_zero' := toB_zero
  map_add' := toB_add

theorem toB_frob (a : Bf) (n : ℕ) : toB (a.frob n) = toB a ^ 2 ^ n := by
  induction n with
  | zero => simp [frob]
  | succ n ih => rw [frob]; simp only [toB_mul, ih]; ring

theorem toB_prod_frob (a : Bf) (m : ℕ) :
    toB (prodTo m fun i => a.frob (i + 1)) = toB a ^ (2 ^ (m + 1) - 2) := by
  induction m with
  | zero => simp [prodTo, toB_one]
  | succ m ih =>
    rw [prodTo, toB_mul, ih, toB_frob, ← pow_add]
    congr 1
    have : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_succ 2 (m + 1)]
    omega

theorem toB_inv (a : Bf) : toB a⁻¹ = toB a ^ (2 ^ 64 - 2) := toB_prod_frob a 63

/-- B as a field, with the inverse of ThirdParty/BoringSSL/Bin.lean. -/
instance field : Field Bf :=
  { commRing, (inferInstance : Inv Bf) with
    exists_pair_ne := ⟨0, 1, fun h => by
      have := congrArg toB h
      rw [toB_zero, toB_one] at this
      exact zero_ne_one this⟩
    mul_inv_cancel := fun a ha => toB_injective (by
      have hb : toB a ≠ 0 := fun c => ha (toB_injective (c.trans toB_zero.symm))
      rw [toB_mul, toB_inv, toB_one, ← pow_succ']
      have := Hz.Fields.card_pow (toB a)
      rw [show (2 : ℕ) ^ 64 = (2 ^ 64 - 2 + 1) + 1 by norm_num, pow_succ] at this
      exact mul_right_cancel₀ hb (by rw [this, one_mul]))
    inv_zero := toB_injective (by
      rw [toB_inv, toB_zero, zero_pow (by norm_num)])
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- Symbols as numbers below 2 ^ 64. -/
def equivFin : Bf ≃ Fin (2 ^ 64) where
  toFun a := ⟨a.v.toNat, a.v_lt⟩
  invFun i := ⟨UInt64.ofNat i⟩
  left_inv a := ext_v (by simp [UInt64.toNat_ofNat'])
  right_inv i := Fin.ext (by simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt i.isLt])

noncomputable instance : Fintype Bf := Fintype.ofEquiv _ equivFin.symm

theorem card_eq : Fintype.card Bf = 2 ^ 64 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

theorem two_eq_zero : (2 : Bf) = 0 := toB_injective (by
  rw [show (2 : Bf) = 1 + 1 by norm_num, toB_add, toB_one, toB_zero, toB_add_self])

instance : CharP Bf 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero
end Bf
end HashCore
