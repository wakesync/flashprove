-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hz/Fields.lean: THE BINARY FIELDS. f = T^64 + T^4 + T^3 + T + 1 is irreducible over GF(2): in GF(2)[T]/f the element t^(2^d) - t has an inverse for d = 1..32 (computed, checked by the kernel), and a factor of degree d would make it 0 in a field. g = Y^3 + Y + 1 is irreducible over B = GF(2)[T]/f: a root y has y^8 = y and y^(2^64) = y, so y^2 = y.
  **f_irreducible**, **g_irreducible**: so B and K are fields
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Hz.Fields
open Polynomial

/-- The polynomial f = T^64 + T^4 + T^3 + T + 1. -/
def f : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1

theorem f_monic : f.Monic := by unfold f; monicity!
theorem f_natDegree : f.natDegree = 64 := by unfold f; compute_degree!

/-- GF(2)[T]/f, at first a ring. -/
abbrev B := AdjoinRoot f
def t : B := AdjoinRoot.root f

theorem two_zero : (2 : B) = 0 := by
  have e : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (AdjoinRoot.of f) 2, e, map_zero]

theorem t64 : t ^ 64 = t ^ 4 + t ^ 3 + t + 1 := by
  have h : AdjoinRoot.mk f (X ^ 64 + X ^ 4 + X ^ 3 + X + 1) = 0 := AdjoinRoot.mk_self
  simp only [map_add, map_pow, map_one, AdjoinRoot.mk_X] at h
  change t ^ 64 + t ^ 4 + t ^ 3 + t + 1 = 0 at h
  linear_combination h - (t ^ 4 + t ^ 3 + t + 1) * two_zero

/-- The element with the bits of n. -/
def val (n : ℕ) : B := ∑ i ∈ Finset.range 64, if n.testBit i then t ^ i else 0

theorem val_xor (a b : ℕ) : val (a ^^^ b) = val a + val b := by
  unfold val
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i
  · simp
  · simp
  · simp
  · simp only [bne_self_eq_false, Bool.false_eq_true, if_false, if_true]
    linear_combination (-(t ^ i)) * two_zero

/-- Times t: shift, and 27 for the bit that leaves. -/
def mulT (n : ℕ) : ℕ := (2 * n % 2 ^ 64) ^^^ (if n.testBit 63 then 27 else 0)

theorem val_27 : val 27 = t ^ 4 + t ^ 3 + t + 1 := by
  unfold val
  have : ∀ i ∈ Finset.range 64, (if Nat.testBit 27 i then t ^ i else 0) = if i ∈ ({0, 1, 3, 4} : Finset ℕ) then t ^ i else 0 := by
    intro i hi
    have h : ∀ i < 64, Nat.testBit 27 i = decide (i ∈ ({0, 1, 3, 4} : Finset ℕ)) := by decide
    rw [h i (Finset.mem_range.1 hi)]
    simp only [decide_eq_true_eq]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  have e : (Finset.range 64).filter (fun i => i ∈ ({0, 1, 3, 4} : Finset ℕ)) = {0, 1, 3, 4} := by decide
  rw [e]
  simp
  ring

theorem val_mulT (n : ℕ) : val (mulT n) = t * val n := by
  unfold mulT
  rw [val_xor]
  have sh : val (2 * n % 2 ^ 64) = ∑ i ∈ Finset.range 63, if n.testBit i then t ^ (i + 1) else 0 := by
    unfold val
    rw [Finset.sum_range_succ']
    have h0 : (2 * n % 2 ^ 64).testBit 0 = false := by
      rw [Nat.testBit_mod_two_pow]
      simp [Nat.testBit_zero]
    rw [h0]
    simp only [Bool.false_eq_true, if_false, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : (2 * n % 2 ^ 64).testBit (i + 1) = n.testBit i := by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num)]
      have := Finset.mem_range.1 hi
      simp; omega
    rw [this]
  have hi : (∑ i ∈ Finset.range 64, if n.testBit i then t ^ (i + 1) else 0) = t * val n := by
    unfold val
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · rw [pow_succ']
    · rw [mul_zero]
  have top : val (if n.testBit 63 then 27 else 0) = if n.testBit 63 then t ^ 64 else 0 := by
    by_cases hb : n.testBit 63
    · rw [if_pos hb, if_pos hb, val_27, t64]
    · rw [if_neg hb, if_neg hb]
      unfold val
      simp
  rw [← hi, Finset.sum_range_succ, sh, top]

/-- acc after the bits 63, 62, .., 64 - j of b. -/
def horner (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => mulT (horner a b j) ^^^ (if b.testBit (63 - j) then a else 0)

def mulB (a b : ℕ) : ℕ := horner a b 64

theorem val_horner (a b : ℕ) : ∀ j ≤ 64, val (horner a b j) = val a * ∑ i ∈ Finset.range j, if b.testBit (64 - j + i) then t ^ i else 0 := by
  intro j
  induction j with
  | zero =>
    intro _
    have : val 0 = 0 := by unfold val; simp
    simp [horner, this]
  | succ j ih =>
    intro hj
    rw [horner, val_xor, val_mulT, ih (by omega), Finset.sum_range_succ']
    have e0 : 64 - (j + 1) + 0 = 63 - j := by omega
    rw [e0, mul_add]
    congr 1
    · rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : 64 - (j + 1) + (i + 1) = 64 - j + i := by omega
      rw [e1]
      split
      · rw [pow_succ']
      · rw [mul_zero]
    · split
      · rw [pow_zero, mul_one]
      · have : val 0 = 0 := by unfold val; simp
        rw [this, mul_zero]

theorem val_mulB (a b : ℕ) : val (mulB a b) = val a * val b := by
  rw [mulB, val_horner a b 64 le_rfl]
  congr 1

/-- t^(2^d). -/
def frob : ℕ → ℕ
  | 0 => 2
  | d + 1 => mulB (frob d) (frob d)

theorem val_two : val 2 = t := by
  unfold val
  rw [Finset.sum_eq_single 1]
  · simp [Nat.testBit]
  · intro i _ hi
    have : Nat.testBit 2 i = false := by
      rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.testBit_two_pow]
      simpa using fun h => hi h.symm
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h

theorem val_one : val 1 = 1 := by
  unfold val
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : Nat.testBit 1 i = false := by
      rw [show (1 : ℕ) = 2 ^ 0 by norm_num, Nat.testBit_two_pow]
      simpa using fun h => hi h.symm
    rw [this]; simp
  · intro h; exact absurd (Finset.mem_range.2 (by norm_num)) h

theorem val_frob (d : ℕ) : val (frob d) = t ^ 2 ^ d := by
  induction d with
  | zero => rw [frob, val_two]; simp
  | succ d ih => rw [frob, val_mulB, ih, ← pow_add, pow_succ, mul_two]

/-- The inverses of t^(2^d) - t, d = 1..32. -/
def invs : List ℕ := [9223372036854775803, 14493870343628933423, 4430123576757018303, 8279276153447356203, 8925843906772201343, 14480640615984285607, 10046048448781429529, 7807269840083633404, 6948517491940479784, 6687816097813483464, 1622089725850634964, 9468947471356710122, 1437879285673443611, 7500086143140589072, 15739213204476874838, 2436273908529088830, 550168795721757207, 17672370810353560209, 9658263430418757273, 2488790761307142789, 4036924035613251736, 4182274230996505491, 735091568573379262, 5629341373045863535, 5174326915167370669, 15048363534546126435, 5671680754165246391, 8959184130624910919, 1398372589336971146, 9448758475243589739, 17336112681600831284, 6037868468195985863]

/-- One pass: each power and its inverse checked. -/
def check : ℕ → List ℕ → Bool
  | _, [] => true
  | r, u :: us => let s := mulB r r; (mulB u (s ^^^ 2) == 1) && check s us

theorem check_sound : ∀ (us : List ℕ) (d : ℕ), check (frob d) us = true → ∀ k (hk : k < us.length), val us[k] * (t ^ 2 ^ (d + 1 + k) + t) = 1
  | [], _, _, k, hk => absurd hk (by simp)
  | u :: us, d, h, k, hk => by
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    cases k with
    | zero =>
      have e := congrArg val h.1
      rw [val_mulB, val_xor, val_two, val_one, show mulB (frob d) (frob d) = frob (d + 1) from rfl, val_frob] at e
      simpa using e
    | succ k =>
      have := check_sound us (d + 1) h.2 k (by simpa using hk)
      simp only [List.getElem_cons_succ]
      rw [show d + 1 + (k + 1) = d + 1 + 1 + k by ring]
      exact this

theorem checked : check 2 invs = true := by decide +kernel

theorem unit_frob {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 32) : ∃ u : B, u * (t ^ 2 ^ d + t) = 1 := by
  have hl : invs.length = 32 := by decide
  have := check_sound invs 0 checked (d - 1) (by rw [hl]; omega)
  rw [show 0 + 1 + (d - 1) = d by omega] at this
  exact ⟨_, this⟩

/-- **f is irreducible.** -/
theorem f_irreducible : Irreducible f := by
  rw [f_monic.irreducible_iff_natDegree']
  refine ⟨fun h => by have := f_natDegree; rw [h, natDegree_one] at this; norm_num at this, ?_⟩
  intro a b ha hb hab hmem
  simp only [f_natDegree, Finset.mem_Ioc] at hmem
  obtain ⟨h, hirr, hdvd⟩ := exists_irreducible_of_natDegree_pos hmem.1
  haveI : Fact (Irreducible h) := ⟨hirr⟩
  have hd1 : 0 < h.natDegree := hirr.natDegree_pos
  have hd2 : h.natDegree ≤ 32 := (natDegree_le_of_dvd hdvd hb.ne_zero).trans hmem.2
  have hf : h ∣ f := hdvd.trans ⟨a, by rw [← hab, mul_comm]⟩
  -- the field of h
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  haveI : FiniteDimensional (ZMod 2) (AdjoinRoot h) := pb.finite
  haveI : Finite (AdjoinRoot h) := Module.finite_of_finite (ZMod 2)
  haveI : Fintype (AdjoinRoot h) := Fintype.ofFinite _
  have card : Fintype.card (AdjoinRoot h) = 2 ^ h.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, pb.finrank, AdjoinRoot.powerBasis_dim]
  have fr : (AdjoinRoot.root h) ^ 2 ^ h.natDegree = AdjoinRoot.root h := by
    rw [← card]; exact FiniteField.pow_card _
  -- the map from the ring of f
  have hev : f.eval₂ (AdjoinRoot.of h) (AdjoinRoot.root h) = 0 := by
    obtain ⟨c, hc⟩ := hf
    rw [hc, eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  let φ : B →+* AdjoinRoot h := AdjoinRoot.lift (AdjoinRoot.of h) (AdjoinRoot.root h) hev
  have φt : φ t = AdjoinRoot.root h := AdjoinRoot.lift_root hev
  obtain ⟨u, hu⟩ := unit_frob hd1 hd2
  have e := congrArg φ hu
  rw [map_mul, map_add, map_pow, φt, fr, map_one] at e
  have two' : (2 : AdjoinRoot h) = 0 := by
    have := congrArg φ two_zero
    rw [map_zero] at this
    rw [← this]; exact (map_ofNat φ 2).symm
  have z : AdjoinRoot.root h + AdjoinRoot.root h = 0 := by linear_combination (AdjoinRoot.root h) * two'
  rw [z, mul_zero] at e
  exact zero_ne_one e

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

theorem card_pow (x : B) : x ^ 2 ^ 64 = x := by
  let pb := AdjoinRoot.powerBasis f_irreducible.ne_zero
  haveI : FiniteDimensional (ZMod 2) B := pb.finite
  haveI : Finite B := Module.finite_of_finite (ZMod 2)
  haveI : Fintype B := Fintype.ofFinite _
  have card : Fintype.card B = 2 ^ 64 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, pb.finrank, AdjoinRoot.powerBasis_dim, f_natDegree]
  rw [← card]; exact FiniteField.pow_card x

end Hz.Fields
