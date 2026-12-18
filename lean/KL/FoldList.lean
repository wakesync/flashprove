-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FoldList.lean: the list of a folded tree is short. -/
import KL.FoldPoints
import KL.FoldRoots
import KL.FoldZero
import ThirdParty.ArkLib.ToMathlib.Polynomial.RootMultiplicity
noncomputable section
namespace KL.Fold
open HashCore
open Finset Polynomial

/-- A word's polynomial. -/
def toPoly (k : ℕ) (c : ℕ → Bf) : Bf[X] := ∑ i ∈ range k, C (c i) * X ^ i
theorem toPoly_eval (k : ℕ) (c : ℕ → Bf) (z : Bf) : (toPoly k c).eval z = ev k c z := by simp [toPoly, ev, eval_finsetSum]
theorem toPoly_deg (k : ℕ) (c : ℕ → Bf) : (toPoly k c).natDegree ≤ k - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hi; omega)
theorem toPoly_coeff (k : ℕ) (c : ℕ → Bf) {i : ℕ} (hi : i < k) : (toPoly k c).coeff i = c i := by
  rw [toPoly, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro b _ hb; rw [coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
  · intro h; exact absurd (mem_range.2 hi) h
theorem card_Bf : Fintype.card Bf = 2 ^ 64 := Bf.card_eq

/-- The point of a window: the leaf's value z and the five next values of the table. -/
def wpt (be : ℕ → Bf) (V : ℕ → ℕ → Bf) (x j : ℕ) : Fin (5 + 1) → Bf := Fin.cases (T ^ j * cp be x) fun i : Fin 5 => V x (j + i)

/-- Monomials of weighted degree at most D. -/
def mons (k1 D : ℕ) : ℕ := ∑ d ∈ range (D / k1 + 1), (d + 4).choose 4 * (D - d * k1 + 1)
theorem sum_c4 (n : ℕ) : ∑ d ∈ range (n + 1), (d + 4).choose 4 = (n + 5).choose 5 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ih, show n + 1 + 5 = n + 5 + 1 by ring, Nat.choose_succ_succ' (n + 5) 4]; ring_nf
theorem sum_dc4 (n : ℕ) : ∑ d ∈ range (n + 1), d * (d + 4).choose 4 = 5 * (n + 5).choose 6 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := Nat.choose_succ_right_eq (n + 5) 4
    rw [show n + 5 - 4 = n + 1 by omega] at h
    rw [sum_range_succ, ih, show n + 1 + 5 = n + 5 + 1 by ring, Nat.choose_succ_succ' (n + 5) 5, show n + 1 + 4 = n + 5 by ring, mul_comm (n + 1), ← h]
    ring
theorem mons_eq {k1 D : ℕ} : mons k1 D + 5 * k1 * (D / k1 + 5).choose 6 = (D + 1) * (D / k1 + 5).choose 5 := by
  rw [← sum_c4, mons, mul_sum, mul_right_comm, ← sum_dc4, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h1 : d * k1 ≤ D := (Nat.mul_le_mul_right k1 (Nat.lt_succ_iff.1 (mem_range.1 hd))).trans (Nat.div_mul_le_self D k1)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h1
  rw [he, show d * k1 + e - d * k1 = e by omega]
  ring
theorem enough {k N D r : ℕ} (h : 12 * N * ((r + 5).descFactorial 6 / 720) + 5 * k * ((D / k + 5).descFactorial 6 / 720) < (D + 1) * ((D / k + 5).descFactorial 5 / 120)) :
    12 * N * (r + 5).choose 6 < mons k D := by
  have h1 := mons_eq (k1 := k) (D := D)
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial, show Nat.factorial 6 = 720 from rfl, show Nat.factorial 5 = 120 from rfl] at h1
  rw [Nat.choose_eq_descFactorial_div_factorial, show Nat.factorial 6 = 720 from rfl]
  omega
/-- At most (D / (k - 1)) 2^256 words. -/
theorem list_le {C : FoldCode} (ok : C.ok) (V : ℕ → ℕ → Bf) : (lst C V).Finite ∧ (lst C V).ncard ≤ C.list := by
  classical
  obtain ⟨N, k, a, D, r, s⟩ := C
  obtain ⟨ex, big, hk2, hD, hN, -⟩ := of_decide_eq_true ok
  replace ex := enough ex
  dsimp only at big hk2 hD hN
  have hDk : D / (k - 1) < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by omega)
  let be := HashPts.be
  have hb : Basis be := basis
  let P : Finset (Fin (5 + 1) → Bf) := (range N ×ˢ range 12).image fun x => wpt be V x.1 x.2
  have hP : #P ≤ 12 * N := card_image_le.trans (by rw [card_product, card_range, card_range, mul_comm])
  obtain ⟨Q, hQ0, hQs, hQz⟩ := GR.exists_interp P (GR.mset 5 (k - 1) D) r (by
    rw [GR.card_mset (by norm_num)]
    exact (Nat.mul_le_mul_right _ hP).trans_lt ex)
  have hcurve : ∀ c ∈ lst ⟨N, k, a, D, r, s⟩ V, (toPoly k c).natDegree ≤ k - 1 ∧ MvPolynomial.aeval (GR.curve T (toPoly k c)) Q = 0 := by
    rintro c ⟨hc0, A, hA, haA, hag⟩
    replace hag : ∀ x ∈ A, ∀ j < 16, V x j = ev k c (T ^ j * cp be x) := hag
    dsimp only at hA haA
    refine ⟨toPoly_deg k c, ?_⟩
    let Z : Finset Bf := (A ×ˢ range 12).image fun x => T ^ x.2 * cp be x.1
    have hZ : #Z = #A * 12 := by
      rw [card_image_of_injOn, card_product, card_range]
      rintro ⟨x, i⟩ h1 ⟨y, j⟩ h2 e
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h1 h2 e
      have hx := mem_range.1 (hA h1.1)
      have hy := mem_range.1 (hA h2.1)
      obtain ⟨e1, e2⟩ := points_apart be hb x (by omega) y (by omega) i (by omega) j (by omega) e
      rw [e1, e2]
    refine GR.curve_zero (k := k - 1) (D := D) (r := r) hQs (natDegree_X_le) (fun i => ?_) Z (fun z hz => ?_) ?_
    · refine Fin.cases (fun h0 => absurd rfl h0) (fun i _ => ?_) i
      rw [GR.curve_succ]
      refine natDegree_comp_le.trans ((Nat.mul_le_mul (toPoly_deg k c) (natDegree_C_mul_le _ _)).trans ?_)
      rw [natDegree_X, mul_one]
    · obtain ⟨⟨x, j⟩, hxj, rfl⟩ := mem_image.1 hz
      rw [mem_product, mem_range] at hxj
      have hp : (fun i => ((GR.curve T (toPoly k c) : Fin (5 + 1) → Bf[X]) i).eval (T ^ j * cp be x)) = wpt be V x j := by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [wpt]
        · rw [GR.curve_succ, wpt, Fin.cases_succ, eval_comp, eval_mul, eval_C, eval_X, toPoly_eval, hag x hxj.1 (j + i) (by have := i.2; have := hxj.2; simp only at this; omega),
            ← mul_assoc, ← pow_add, add_comm (i : ℕ)]
      show GR.MZero r (fun i => ((GR.curve T (toPoly k c) : Fin (5 + 1) → Bf[X]) i).eval (T ^ j * cp be x)) Q
      rw [hp]
      exact hQz _ (mem_image.2 ⟨(x, j), mem_product.2 ⟨hA hxj.1, mem_range.2 hxj.2⟩, rfl⟩)
    · rw [hZ]
      have h1 := big
      have h2 : 12 * r * a ≤ r * (#A * 12) := by
        rw [show 12 * r * a = r * (a * 12) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ haA)
      omega
  have hfew := GR.few_roots (T := T) (by rw [card_Bf, orderOf_T]) (by rw [card_Bf]; decide) hQs hQ0 (by rw [card_Bf]; exact hD) (by rw [card_Bf]; exact hDk)
    (toPoly k '' lst ⟨N, k, a, D, r, s⟩ V) (by rintro _ ⟨c, hc, rfl⟩; exact hcurve c hc)
  have hinj : Set.InjOn (toPoly k) (lst ⟨N, k, a, D, r, s⟩ V) := fun c hc d hd e => by
    funext i
    by_cases hi : i < k
    · rw [← toPoly_coeff k c hi, ← toPoly_coeff k d hi, e]
    · rw [hc.1 i (not_lt.1 hi), hd.1 i (not_lt.1 hi)]
  refine ⟨Set.Finite.of_finite_image hfew.1 hinj, ?_⟩
  rw [← hinj.ncard_image]
  refine hfew.2.trans (le_of_eq ?_)
  rw [card_Bf, ← pow_mul]; rfl

/-- Two different words agree at few points of E. -/
theorem agree_few {k : ℕ} {c c' : ℕ → Bf} (h : ∀ i, k ≤ i → c i = 0) (h' : ∀ i, k ≤ i → c' i = 0) (ne : c ≠ c') : ∃ S : Finset Ef, #S ≤ k ∧ ∀ z, evK k c z = evK k c' z → z ∈ S := by
  classical
  let P : Ef[X] := (toPoly k c - toPoly k c').map Ef.ofBHom
  have P0 : P ≠ 0 := fun e => ne <| funext fun i => by
    by_cases hi : i < k
    · rw [← toPoly_coeff k c hi, ← toPoly_coeff k c' hi, sub_eq_zero.1 ((Polynomial.map_eq_zero_iff Ef.ofB_injective).1 e)]
    · rw [h i (not_lt.1 hi), h' i (not_lt.1 hi)]
  refine ⟨P.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans ((natDegree_sub_le _ _).trans
    (max_le ((toPoly_deg k c).trans (Nat.sub_le _ _)) ((toPoly_deg k c').trans (Nat.sub_le _ _)))))), fun z e => ?_⟩
  rw [Multiset.mem_toFinset, mem_roots P0, IsRoot.def]
  simpa [P, toPoly, evK, Polynomial.map_sum, eval_finsetSum, sub_eq_zero, Ef.ofBHom] using e
theorem past_zero {k s : ℕ} {c : ℕ → Bf} (h : ∀ i, k ≤ i → c i = 0) (i) (hi : k ≤ i) : past s c i = 0 := by rw [past, h i hi, ite_self]
@[simp] theorem past_none (c : ℕ → Bf) : past 0 c = c := funext fun _ => if_pos (Nat.zero_le _)
/-- The sum starts at the first coefficient that counts. -/
theorem evK_past (s n : ℕ) (c : ℕ → Bf) (z : Ef) : evK (s + n) (past s c) z = ∑ i ∈ range n, Ef.ofB (c (s + i)) * z ^ (s + i) := by
  rw [evK, sum_range_add, sum_eq_zero fun i hi => by rw [past, if_neg (not_le.2 (mem_range.1 hi)), Ef.ofB_zero, zero_mul], zero_add]
  exact sum_congr rfl fun i _ => by rw [past, if_pos (Nat.le_add_right ..)]
open Classical in
/-- Few points fail to tell the list apart. -/
theorem outside_count {C : FoldCode} (ok : C.ok) (V : ℕ → ℕ → Bf) (S : Finset Ef) (m : ℕ) :
    #{z ∈ Fintype.piFinset fun _ : Fin m => S | ∃ c ∈ lst C V, ∃ c' ∈ lst C V, past C.skip c ≠ past C.skip c' ∧ ∀ i, evK C.len (past C.skip c) (z i) = evK C.len (past C.skip c') (z i)} ≤ C.list ^ 2 * C.len ^ m := by
  obtain ⟨fin, size⟩ := list_le ok V
  rw [Set.ncard_eq_toFinset_card _ fin] at size
  choose! R few all using fun (q : (ℕ → Bf) × (ℕ → Bf)) (h : q.1 ∈ lst C V ∧ q.2 ∈ lst C V ∧ past C.skip q.1 ≠ past C.skip q.2) => agree_few (past_zero h.1.1) (past_zero h.2.1.1) h.2.2
  refine (card_le_card (t := {q ∈ fin.toFinset ×ˢ fin.toFinset | past C.skip q.1 ≠ past C.skip q.2}.biUnion fun q => Fintype.piFinset fun _ : Fin m => R q) fun z hz => ?_).trans
    ((card_biUnion_le_card_mul _ _ (C.len ^ m) fun q hq => ?_).trans (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ?_)))
  · obtain ⟨-, c, a, c', b, ne, e⟩ := mem_filter.1 hz
    exact mem_biUnion.2 ⟨(c, c'), by simp [a, b, ne], Fintype.mem_piFinset.2 fun i => all (c, c') ⟨a, b, ne⟩ _ (e i)⟩
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_le_pow_left (few q (by simpa [and_assoc] using hq)) m
  · rw [card_product, _root_.sq]; exact Nat.mul_le_mul size size
open Classical in
/-- A word off the list differs from the table on more than n - agree leaves. -/
theorem off_list {C : FoldCode} {V : ℕ → ℕ → Bf} {c : ℕ → Bf} (hc : ∀ i, C.len ≤ i → c i = 0) (le : C.agree ≤ C.n) (h : c ∉ lst C V) :
    C.n - C.agree < #{a ∈ range C.n | ¬ Agree C.len V c a} := by
  have := card_filter_add_card_filter_not (s := range C.n) (Agree C.len V c)
  rw [card_range] at this
  have few : #(filter (Agree C.len V c) (range C.n)) < C.agree := not_le.1 fun g => h ⟨hc, _, filter_subset _ _, g, fun a m => (mem_filter.1 m).2⟩
  omega
theorem evK_ofB (k : ℕ) (c : ℕ → Bf) (z : Bf) : evK k c (Ef.ofB z) = Ef.ofB (ev k c z) := by
  show ∑ i ∈ range k, Ef.ofBHom (c i) * Ef.ofBHom z ^ i = Ef.ofBHom (∑ i ∈ range k, c i * z ^ i)
  simp only [map_sum, map_mul, map_pow]
end KL.Fold
