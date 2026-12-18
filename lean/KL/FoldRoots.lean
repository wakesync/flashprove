-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldRoots.lean: few words are roots on their curve. -/
import KL.FoldInterp
import Mathlib.FieldTheory.KummerExtension
import Mathlib.FieldTheory.Finite.Basic
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.GR
open Finset Polynomial

variable {F : Type*} [Field F] [Fintype F] {s : ℕ}
/-- The curve of f: X, f(X), f(TX), .., f(T^(s-1) X). -/
def curve (T : F) (f : F[X]) : Fin (s + 1) → F[X] := Fin.cases X fun i => f.comp (C (T ^ (i : ℕ)) * X)
@[simp] theorem curve_zero' (T : F) (f : F[X]) : (curve T f : Fin (s + 1) → F[X]) 0 = X := rfl
@[simp] theorem curve_succ (T : F) (f : F[X]) (i : Fin s) : (curve T f : Fin (s + 1) → F[X]) i.succ = f.comp (C (T ^ (i : ℕ)) * X) := rfl

/-- X^(q-1) - T is irreducible. -/
theorem irr {T : F} (hT : orderOf T = Fintype.card F - 1) (ho : Odd (Fintype.card F - 1)) : Irreducible (X ^ (Fintype.card F - 1) - C T : F[X]) := by
  rw [X_pow_sub_C_irreducible_iff_of_odd ho]
  intro d hd hd1 b hb
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hn : 0 < Fintype.card F - 1 := by omega
  obtain ⟨e, he⟩ := hd
  have hT0 : T ≠ 0 := fun h0 => by
    rw [h0] at hT
    have := pow_orderOf_eq_one (0 : F)
    rw [hT, zero_pow (by omega)] at this
    exact zero_ne_one this
  have hb0 : b ≠ 0 := fun h => hT0 (by rw [← hb, h, zero_pow (by rintro rfl; simp at he; omega)])
  have h1 : T ^ e = 1 := by rw [← hb, ← pow_mul, ← he]; exact FiniteField.pow_card_sub_one_eq_one b hb0
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hT] at h2
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have h3 := Nat.le_of_dvd he0 h2
  have hd2 : 2 ≤ d := by
    rcases d with _ | _ | d
    · simp at he; omega
    · exact absurd rfl hd1
    · omega
  nlinarith

/-- Digits below q tell numbers apart. -/
theorem digits_inj {q : ℕ} : ∀ {s : ℕ} (a b : Fin s → ℕ), (∀ i, a i < q) → (∀ i, b i < q) → ∑ i, a i * q ^ (i : ℕ) = ∑ i, b i * q ^ (i : ℕ) → a = b
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | s + 1, a, b, ha, hb, h => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ← mul_assoc, ← sum_mul] at h
    have hq : 0 < q := (Nat.zero_le _).trans_lt (ha 0)
    have h0 : a 0 = b 0 := by
      have := congrArg (· % q) h
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] using this
    have h1 : ∑ i : Fin s, a i.succ * q ^ (i : ℕ) = ∑ i : Fin s, b i.succ * q ^ (i : ℕ) := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_right hq (by omega)
    have h2 := digits_inj (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _) (fun i => hb _) h1
    funext i
    exact Fin.cases h0 (fun j => congrFun h2 j) i

section
variable {T : F} {K : Type*} [Field K] [Algebra F K] {x : K}
/-- f(T^i x) is the i-th conjugate of f(x). -/
theorem conj_eq (hx : x ^ Fintype.card F = algebraMap F K T * x) (f : F[X]) (i : ℕ) :
    aeval (algebraMap F K (T ^ i) * x) f = aeval x f ^ Fintype.card F ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ (Fintype.card F), pow_mul, ← ih]
    have := aeval_algHom_apply (FiniteField.frobeniusAlgHom F K) (algebraMap F K (T ^ i) * x) f
    simp only [FiniteField.coe_frobeniusAlgHom, mul_pow, hx, ← map_pow, ← pow_mul, FiniteField.pow_card] at this ⊢
    rw [← this]
    congr 1
    rw [pow_succ, map_mul]; ring

/-- The polynomial whose roots the list's words give. -/
def rootPoly (x : K) (Q : MvPolynomial (Fin (s + 1)) F) : K[X] :=
  MvPolynomial.aeval (Fin.cases (C x) fun i => X ^ Fintype.card F ^ (i : ℕ) : Fin (s + 1) → K[X]) Q
theorem eval_rootPoly (hx : x ^ Fintype.card F = algebraMap F K T * x) (f : F[X]) (Q : MvPolynomial (Fin (s + 1)) F) :
    (rootPoly x Q).eval (aeval x f) = aeval x (MvPolynomial.aeval (curve T f) Q) := by
  rw [rootPoly, ← coe_evalRingHom, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
  have : aeval x (MvPolynomial.aeval (curve T f) Q) = MvPolynomial.aeval (fun i => aeval x ((curve T f : Fin (s + 1) → F[X]) i)) Q := by
    rw [← AlgHom.comp_apply]; congr 1; exact MvPolynomial.algHom_ext fun i => by simp
  rw [this, MvPolynomial.aeval_def]
  congr 1
  · ext a; simp
  · funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp only [Function.comp_apply, Fin.cases_succ, coe_evalRingHom, eval_pow, eval_X, curve_succ, aeval_comp, map_mul, aeval_C, aeval_X]
      rw [conj_eq hx]

/-- The number that the Y-exponents of a monomial make. -/
def yNum (q : ℕ) (m : Fin (s + 1) →₀ ℕ) : ℕ := ∑ i : Fin s, m i.succ * q ^ (i : ℕ)
theorem rootPoly_eq (x : K) (Q : MvPolynomial (Fin (s + 1)) F) :
    rootPoly x Q = ∑ m ∈ Q.support, C (algebraMap F K (Q.coeff m) * x ^ m 0) * X ^ yNum (Fintype.card F) m := by
  rw [rootPoly, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_congr rfl fun m _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, ← pow_mul, prod_pow_eq_pow_sum, yNum, map_mul, map_pow]
  rw [mul_assoc]
  congr 2
  exact congrArg _ (sum_congr rfl fun i _ => mul_comm _ _)
theorem sum_erase_zero (m : Fin (s + 1) →₀ ℕ) : ∑ i ∈ univ.erase (0 : Fin (s + 1)), m i = ∑ i : Fin s, m i.succ := by
  have h := add_sum_erase univ (fun i => m i) (mem_univ (0 : Fin (s + 1)))
  rw [Fin.sum_univ_succ] at h
  simpa using h
theorem rootPoly_deg {k D : ℕ} {Q : MvPolynomial (Fin (s + 1)) F} (hQ : Q.support ⊆ mset s k D) :
    (rootPoly x Q).natDegree ≤ D / k * Fintype.card F ^ (s - 1) := by
  rw [rootPoly_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => (natDegree_C_mul_X_pow_le _ _).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (mset_deg (hQ hm)).2)
  rw [sum_erase_zero, sum_mul]
  refine sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos (by have := i.2; omega))
theorem rootPoly_ne {k D : ℕ} {Q : MvPolynomial (Fin (s + 1)) F} (hQ : Q.support ⊆ mset s k D) (h0 : Q ≠ 0) (hk : D / k < Fintype.card F)
    (hx : ∀ p : F[X], p.natDegree ≤ D → aeval x p = 0 → p = 0) : rootPoly x Q ≠ 0 := by
  classical
  obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.2 h0
  have hdig : ∀ m ∈ Q.support, ∀ i : Fin s, m i.succ < Fintype.card F := fun m hm i => by
    have := (mset_deg (hQ hm)).2
    rw [sum_erase_zero] at this
    exact ((single_le_sum (fun j _ => Nat.zero_le (m (Fin.succ j))) (mem_univ i)).trans this).trans_lt hk
  set q := Fintype.card F with hq
  set p : F[X] := ∑ m ∈ Q.support.filter fun m => yNum q m = yNum q m0, C (Q.coeff m) * X ^ m 0 with hp
  have hp0 : p ≠ 0 := fun e => by
    have h1 := congrArg (fun r => r.coeff (m0 0)) e
    simp only [hp, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
    rw [sum_eq_single m0] at h1
    · rw [if_pos rfl] at h1
      exact MvPolynomial.mem_support_iff.1 hm0 h1
    · intro m hm hne
      rw [mem_filter] at hm
      refine if_neg fun e0 => hne ?_
      have := digits_inj (fun i => m i.succ) (fun i => m0 i.succ) (hdig m hm.1) (hdig m0 hm0) hm.2
      ext i
      exact Fin.cases e0.symm (fun j => congrFun this j) i
    · intro hn; exact absurd (by simp [hm0]) hn
  have hpd : p.natDegree ≤ D := natDegree_sum_le_of_forall_le _ _ fun m hm =>
    (natDegree_C_mul_X_pow_le _ _).trans ((Nat.le_add_right _ _).trans (mset_deg (hQ (mem_filter.1 hm).1)).1)
  intro e
  refine hp0 (hx p hpd ?_)
  have h1 := congrArg (fun r => r.coeff (yNum q m0)) e
  simp only [rootPoly_eq, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at h1
  rw [hp, map_sum, sum_filter]
  refine (sum_congr rfl fun m _ => ?_).trans h1
  by_cases hm : yNum q m = yNum q m0
  · rw [if_pos hm, if_pos hm.symm]; simp
  · rw [if_neg hm, if_neg (Ne.symm hm)]
end

/-- **Few words on the curve.** -/
theorem few_roots {T : F} (hT : orderOf T = Fintype.card F - 1) (ho : Odd (Fintype.card F - 1)) {k D : ℕ} {Q : MvPolynomial (Fin (s + 1)) F}
    (hQ : Q.support ⊆ mset s k D) (h0 : Q ≠ 0) (hD : D < Fintype.card F - 1) (hk : D / k < Fintype.card F) (S : Set F[X])
    (hS : ∀ f ∈ S, f.natDegree ≤ k ∧ MvPolynomial.aeval (curve T f) Q = 0) : S.Finite ∧ S.ncard ≤ D / k * Fintype.card F ^ (s - 1) := by
  classical
  set n := Fintype.card F - 1 with hn
  haveI : Fact (Irreducible (X ^ n - C T : F[X])) := ⟨irr hT ho⟩
  have hn0 : n ≠ 0 := by rintro h; omega
  let K := AdjoinRoot (X ^ n - C T : F[X])
  let x : K := AdjoinRoot.root _
  have hroot : x ^ n = algebraMap F K T := by
    have := AdjoinRoot.eval₂_root (X ^ n - C T : F[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hx : x ^ Fintype.card F = algebraMap F K T * x := by
    rw [show Fintype.card F = n + 1 by have := Fintype.card_pos (α := F); omega, pow_succ, hroot]
  have hsmall : ∀ p : F[X], p.natDegree < n → aeval x p = 0 → p = 0 := fun p hp e => by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at e
    exact eq_zero_of_dvd_of_natDegree_lt e (by rwa [natDegree_X_pow_sub_C])
  have hR := rootPoly_ne hQ h0 hk (x := x) fun p hp e => hsmall p (by omega) e
  have hroots : ∀ f ∈ S, aeval x f ∈ (rootPoly x Q).roots.toFinset := fun f hf => by
    rw [Multiset.mem_toFinset, mem_roots hR, IsRoot, eval_rootPoly hx, (hS f hf).2, map_zero]
  by_cases hkD : D / k = 0
  · have hempty : S = ∅ := Set.eq_empty_of_forall_notMem fun f hf => by
      have hd := rootPoly_deg (x := x) hQ
      rw [hkD, zero_mul, Nat.le_zero] at hd
      have hm := Multiset.mem_toFinset.1 (hroots f hf)
      have := card_roots' (rootPoly x Q)
      rw [hd, Nat.le_zero, Multiset.card_eq_zero] at this
      rw [this] at hm
      exact Multiset.notMem_zero _ hm
    rw [hempty]; simp
  · have hkle : k ≤ D := by
      by_contra hc
      exact hkD (Nat.div_eq_of_lt (by omega))
    have hinj : Set.InjOn (fun f : F[X] => aeval x f) S := fun f hf g hg e => by
      have hd : (f - g).natDegree < n := (natDegree_sub_le f g).trans_lt (by have := (hS f hf).1; have := (hS g hg).1; omega)
      exact sub_eq_zero.1 (hsmall _ hd (by rw [map_sub, sub_eq_zero]; exact e))
    have himg : (fun f : F[X] => aeval x f) '' S ⊆ ((rootPoly x Q).roots.toFinset : Set K) := by
      rintro _ ⟨f, hf, rfl⟩; exact hroots f hf
    have hfin : S.Finite := Set.Finite.of_finite_image ((finite_toSet _).subset himg) hinj
    refine ⟨hfin, ?_⟩
    rw [← Set.ncard_image_of_injOn hinj]
    refine (Set.ncard_le_ncard himg (finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (rootPoly_deg hQ))
end KL.GR
