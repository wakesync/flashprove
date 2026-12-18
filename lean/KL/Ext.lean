-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ext.lean: the field E = K[y] / (y ^ 2 + y + x ^ 61) of 2 ^ 128 elements over the words. -/
import HashCoreProof.Bin.Field
import Mathlib.Algebra.Ring.MinimalAxioms
namespace KL
open HashCore Finset
/-- The last of an element's words. -/
def extTop : ℕ := 1
theorem ext_top : 1 ≤ extTop ∧ extTop ≤ 2 := by decide
@[ext] structure Ef where
  (c0 c1 : Bf)
deriving DecidableEq, Inhabited
namespace Ef
def wrap : Bf := ⟨2305843009213693952⟩
instance : Zero Ef := ⟨⟨0, 0⟩⟩
instance : One Ef := ⟨⟨1, 0⟩⟩
instance : Add Ef := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1⟩⟩
instance : Neg Ef := ⟨id⟩
instance : Sub Ef := ⟨(· + ·)⟩
instance : Mul Ef := ⟨fun a b => ⟨a.c0 * b.c0 + wrap * (a.c1 * b.c1), a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩⟩
def norm (a : Ef) : Bf := a.c0 * (a.c0 + a.c1) + wrap * (a.c1 * a.c1)
def ofB (b : Bf) : Ef := ⟨b, 0⟩
def Y : Ef := ⟨0, 1⟩
def co (a : Ef) (j : ℕ) : Bf := if j = 0 then a.c0 else if j = 1 then a.c1 else 0
@[inline] def of (a : ℕ → Bf) : Ef := ⟨a 0, a 1⟩
theorem add_def (a b : Ef) : a + b = ⟨a.c0 + b.c0, a.c1 + b.c1⟩ := rfl
theorem mul_def (a b : Ef) : a * b = ⟨a.c0 * b.c0 + wrap * (a.c1 * b.c1), a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c1⟩ := rfl
theorem zero_def : (0 : Ef) = ⟨0, 0⟩ := rfl
theorem one_def : (1 : Ef) = ⟨1, 0⟩ := rfl
theorem add_self (a : Ef) : a + a = 0 := Ef.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
local macro "coords" : tactic => `(tactic| (intros; ext1 <;> simp only [add_def, mul_def, zero_def, one_def, ofB, Y, of] <;> ring))
instance ring : CommRing Ef :=
  { CommRing.ofMinimalAxioms (R := Ef) (by coords) (by coords) add_self (by coords) (by coords) (by coords) (by coords) with
    sub := (· + ·), sub_eq_add_neg := fun _ _ => rfl }
/-- x ^ 61 has trace 1, so it isn't t ^ 2 + t. -/
theorem no_root (t : Bf) : t * t + t ≠ wrap := fun e => by
  have key (n) : (fun q : Bf × Bf => (q.1 * q.1, q.2 + q.1))^[n] (t * t + t, 0) = ((t * t + t) ^ 2 ^ n, t ^ 2 ^ n + t) := by
    induction n with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ 2, pow_mul, pow_mul, sq, sq]
      refine congrArg _ ?_
      rw [add_pow_char_pow, mul_pow]; linear_combination CharTwo.add_self_eq_zero (t ^ 2 ^ n)
  have := congrArg Prod.snd (key 64)
  rw [← Bf.card_eq, FiniteField.pow_card t, CharTwo.add_self_eq_zero, e] at this
  exact absurd this (by decide +kernel)
theorem norm_ne {a : Ef} (h : a ≠ 0) : a.norm ≠ 0 := fun e => by
  by_cases g : a.c1 = 0
  · exact h (Ef.ext (by simpa [norm, g, zero_def] using e) g)
  · exact no_root (a.c0 / a.c1) (by field_simp; linear_combination CharTwo.add_eq_zero.1 e)
noncomputable instance field : Field Ef :=
  { ring with
    inv := fun a => ⟨(a.c0 + a.c1) / a.norm, a.c1 / a.norm⟩
    exists_pair_ne := ⟨0, 1, by decide⟩
    mul_inv_cancel := fun a h => by
      have := norm_ne h
      ext1 <;> simp only [mul_def, one_def] <;> field_simp
      exacts [by rw [norm]; ring, by linear_combination CharTwo.add_self_eq_zero (a.c1 * (a.c0 + a.c1))]
    inv_zero := by ext1 <;> simp [zero_def]
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }
theorem two_eq_zero : (2 : Ef) = 0 := by rw [← one_add_one_eq_two, add_self]
instance : CharP Ef 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero two_eq_zero
noncomputable instance : Fintype Ef := .ofEquiv (Bf × Bf) ⟨fun q => ⟨q.1, q.2⟩, fun a => (a.c0, a.c1), fun _ => rfl, fun _ => rfl⟩
theorem card_eq : Fintype.card Ef = 2 ^ (64 * (extTop + 1)) := by rw [Fintype.ofEquiv_card, Fintype.card_prod, Bf.card_eq, ← pow_add]; rfl
theorem ofB_zero : ofB 0 = 0 := rfl
theorem ofB_add (a b : Bf) : ofB (a + b) = ofB a + ofB b := by coords
theorem ofB_mul (a b : Bf) : ofB (a * b) = ofB a * ofB b := by coords
def ofBHom : Bf →+* Ef := ⟨⟨⟨ofB, rfl⟩, ofB_mul⟩, rfl, ofB_add⟩
noncomputable instance : Algebra Bf Ef := ofBHom.toAlgebra
theorem algebraMap_eq (b : Bf) : algebraMap Bf Ef b = ofB b := rfl
theorem ofB_injective : Function.Injective ofB := fun _ _ h => congrArg c0 h
theorem c0_add (a b : Ef) : (a + b).c0 = a.c0 + b.c0 := rfl
theorem co_of (a : ℕ → Bf) {h} (hh : h ≤ extTop) : (of a).co h = a h := by unfold extTop at hh; interval_cases h <;> rfl
theorem of_co (a : Ef) : of a.co = a := rfl
theorem of_sum (a : ℕ → Bf) : of a = ∑ h ∈ range (extTop + 1), Y ^ h * ofB (a h) := by simp only [extTop, sum_range_succ, sum_range_zero, pow_zero, pow_one]; coords
theorem co_zero (h) : (0 : Ef).co h = 0 := by unfold co; split_ifs <;> rfl
theorem co_first (a : Ef) : a.co 0 = a.c0 := rfl
theorem Y_sq (_ : extTop = 1) : Y * Y = Y + ofB ⟨2305843009213693952⟩ := by decide +kernel
theorem c0_mul (a : Ef) (b : Bf) : (a * ofB b).c0 = a.c0 * b := by simp [mul_def, ofB]
end Ef
end KL
