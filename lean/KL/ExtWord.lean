-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ExtWord.lean: the products of E on words. -/
import KL.Ext
import ThirdParty.BoringSSL.ExtWide
namespace KL.Late
open HashCore Quick
open BinWord Clmul Hz.Fields
@[inline] def add (a b : Ef) : Ef := ⟨⟨a.c0.v ^^^ b.c0.v⟩, ⟨a.c1.v ^^^ b.c1.v⟩⟩
@[inline] def mulIn (a b : Ef) : Ef :=
  let low := cl a.c0.v b.c0.v; let high := (cl a.c1.v b.c1.v).red
  ⟨⟨(low.add ⟨high <<< 61, high >>> 3⟩).red⟩, ⟨((cl (a.c0.v ^^^ a.c1.v) (b.c0.v ^^^ b.c1.v)).add low).red⟩⟩
@[inline] def byWord (s : Bf) (a : Ef) : Ef := ⟨⟨(cl s.v a.c0.v).red⟩, ⟨(cl s.v a.c1.v).red⟩⟩
@[inline] def isWord (a : Ef) : Bool := a.c1.v = 0
@[simp] theorem add_eq (a b : Ef) : add a b = a + b := rfl
theorem wv_cl (a b : Bf) : wv (cl a.v b.v) = a.toB * b.toB := wv_clWide ..
@[simp] theorem mulIn_eq (a b : Ef) : mulIn a b = a * b := by
  have up (h : UInt64) : wv ⟨h <<< 61, h >>> 3⟩ = Ef.wrap.toB * val h.toNat := by
    have := h.toNat_lt
    rw [wv_pv, ← pv_val _ this, show Ef.wrap.toB = pv (2 ^ 61 * 1) from (pv_val _ (Bf.v_lt _)).symm, pv_shift, pv_bit le_rfl, Nat.cast_one, mul_one, ← pv_shift]
    refine congrArg pv ?_
    simp only [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, UInt64.reduceToNat, Nat.reduceMod]; omega
  ext1 <;> apply Bf.toB_injective <;> refine (val_red _).trans ?_ <;> simp only [Ef.mul_def, wv_add, up, val_red, wv_cl, Bf.toB_add, Bf.toB_mul]
  rw [show wv (cl (a.c0.v ^^^ a.c1.v) (b.c0.v ^^^ b.c1.v)) = _ from wv_cl (a.c0 + a.c1) (b.c0 + b.c1), Bf.toB_add, Bf.toB_add]
  linear_combination Bf.toB_add_self (a.c0.toB * b.c0.toB)
@[simp] theorem byWord_eq (s : Bf) (a : Ef) : byWord s a = .ofB s * a := by
  ext1 <;> apply Bf.toB_injective <;> refine (val_red _).trans ?_ <;> simp [Ef.mul_def, Ef.ofB, wv_cl, Bf.toB_mul]
theorem of_isWord {a : Ef} (h : isWord a) : a = .ofB a.c0 := by
  obtain ⟨_, ⟨_⟩⟩ := a; obtain rfl := of_decide_eq_true h; rfl
end KL.Late
