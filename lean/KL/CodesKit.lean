-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CodesKit.lean: lists, lines and counts under KL/Codes. -/
import KL.Math
import Face.Final.ListDecodingCodes
set_option linter.unusedSectionVars false
namespace KL.CodesKit
open Finset Function FlashProve Polynomial

section
variable {F : Type} [Field F]
noncomputable def polyOf (w : ℕ → F) (len : ℕ) : F[X] := ∑ c ∈ range len, monomial c (w c)
theorem eval_polyOf (w : ℕ → F) (len : ℕ) (x : F) : (polyOf w len).eval x = evalF w len x := by
  simp [polyOf, evalF, eval_finsetSum]
theorem coeff_polyOf (w : ℕ → F) {len c : ℕ} : (polyOf w len).coeff c = if c < len then w c else 0 := by
  simp [polyOf, coeff_monomial]
theorem degree_polyOf (w : ℕ → F) (len : ℕ) : (polyOf w len).degree < len := by
  rw [degree_lt_iff_coeff_zero]; intro m hm; rw [coeff_polyOf, if_neg (by omega)]
theorem evalF_coeff {P : F[X]} {len : ℕ} (h : P.degree < len) (x : F) : evalF P.coeff len x = P.eval x := by
  rw [← eval_polyOf]; congr 1; ext c; rw [coeff_polyOf]; split_ifs with hc
  · rfl
  · exact ((degree_lt_iff_coeff_zero _ _).1 h c (by omega)).symm
theorem evalF_congr {w w' : ℕ → F} {len : ℕ} (h : ∀ c < len, w c = w' c) (x : F) : evalF w len x = evalF w' len x :=
  sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
/-- The columns from skip on, with 0 before them. -/
def cut (skip : ℕ) (w : ℕ → F) (c : ℕ) : F := if skip ≤ c then w c else 0
theorem pastF_cut (w : ℕ → F) (skip len : ℕ) (x : F) : pastF w skip len x = evalF (cut skip w) len x := by
  rcases le_total skip len with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [evalF, sum_range_add, sum_eq_zero fun c hc => by rw [cut, if_neg (mem_range.1 hc).not_ge, zero_mul], zero_add, pastF, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun c _ => by rw [cut, if_pos (Nat.le_add_right ..)]
  · rw [pastF, Nat.sub_eq_zero_of_le h, sum_range_zero, evalF, sum_eq_zero fun c hc => by rw [cut, if_neg ((mem_range.1 hc).trans_le h).not_ge, zero_mul]]
theorem pastF_zero (w : ℕ → F) (len : ℕ) (x : F) : pastF w 0 len x = evalF w len x := by simp [pastF, evalF]
theorem pastF_congr {w w' : ℕ → F} {skip len : ℕ} (h : ∀ c < len, skip ≤ c → w c = w' c) (x : F) : pastF w skip len x = pastF w' skip len x :=
  sum_congr rfl fun c hc => by rw [h _ (by have := mem_range.1 hc; omega) (Nat.le_add_right ..)]
theorem polyOf_inj {w w' : ℕ → F} {len : ℕ} (h : polyOf w len = polyOf w' len) : ∀ c < len, w c = w' c := fun c hc => by
  have := congrArg (coeff · c) h
  simpa [coeff_polyOf, hc] using this
theorem codeWord_iff {n : ℕ} (points word : Fin n → F) (k : ℕ) (S : Finset (Fin n)) :
    Regime.IsCodeWordOn points k word S ↔ ∃ w : ℕ → F, ∀ i ∈ S, word i = evalF w k (points i) :=
  ⟨fun ⟨P, hP, h⟩ => ⟨P.coeff, fun i hi => by rw [evalF_coeff hP, h i hi]⟩,
   fun ⟨w, h⟩ => ⟨polyOf w k, degree_polyOf _ _, fun i hi => by rw [eval_polyOf, h i hi]⟩⟩

/-- The places outside B. -/
def off (n : ℕ) (B : Finset ℕ) : Finset (Fin n) := univ.filter fun i => i.1 ∉ B
theorem mem_off {n : ℕ} {B : Finset ℕ} {i : Fin n} : i ∈ off n B ↔ i.1 ∉ B := by simp [off]
theorem card_off (n : ℕ) (B : Finset ℕ) {e : ℕ} (h : #B ≤ e) : n - e ≤ #(off n B) := by
  have a := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) fun i => i.1 ∈ B
  have b : #(univ.filter fun i : Fin n => i.1 ∈ B) ≤ #B :=
    card_le_card_of_injOn (·.1) (fun i hi => by simpa using hi) fun _ _ _ _ h => Fin.ext h
  simp only [card_univ, Fintype.card_fin] at a
  unfold off; omega

variable {pt : ℕ → F} {C : Code}
theorem points_inj {N} (inj : Set.InjOn pt (Set.Iio N)) {n : ℕ} (h : n ≤ N) : Injective fun i : Fin n => pt i :=
  fun i j e => Fin.ext (inj (lt_of_lt_of_le i.2 h) (lt_of_lt_of_le j.2 h) e)
theorem exact_iff : C.exact ↔ 0 < C.len ∧ C.len + C.e ≤ C.n ∧ C.n ≤ 2 ^ 35 := by simp only [Code.exact, decide_eq_true_eq]
theorem johnson_iff : C.johnson ↔ C.exact ∧ 2 ≤ C.len ∧ 0 < C.e ∧ 0 < C.slack ∧
    (C.slack + 1) ^ 2 * (C.len - 1) * C.n ≤ C.slack ^ 2 * (C.n - C.e) ^ 2 := by simp only [Code.johnson, decide_eq_true_eq]
theorem above (h : C.johnson) : C.n * (C.len - 1) < (C.n - C.e) ^ 2 := by
  obtain ⟨ex, two, -, pos, h⟩ := johnson_iff.1 h
  obtain ⟨-, room, -⟩ := exact_iff.1 ex
  have a : 0 < C.n * (C.len - 1) := Nat.mul_pos (by omega) (by omega)
  refine lt_of_mul_lt_mul_left (a := C.slack ^ 2) (lt_of_lt_of_le ?_ h) (Nat.zero_le _)
  rw [mul_assoc, mul_comm (C.len - 1)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by omega)) a

theorem unique' (inj : Injective fun i : Fin C.n => pt i) (h : C.exact) {w w' : ℕ → F} (B : Finset ℕ) (few : #B ≤ C.e)
    (agree : ∀ i < C.n, i ∉ B → evalF w C.len (pt i) = evalF w' C.len (pt i)) : ∀ c < C.len, w c = w' c := by
  obtain ⟨-, room, top⟩ := exact_iff.1 h
  have large : (C.len : WithBot ℕ) ≤ #(off C.n B) := by exact_mod_cast le_trans (by omega) (card_off C.n B few)
  refine polyOf_inj (eq_of_degrees_lt_of_eval_index_eq (off C.n B) inj.injOn
    ((degree_polyOf _ _).trans_le large) ((degree_polyOf _ _).trans_le large) fun i hi => ?_)
  rw [eval_polyOf, eval_polyOf]; exact agree i i.2 (mem_off.1 hi)
theorem unique (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.exact) {w w' : ℕ → F} (B : Finset ℕ) (few : #B ≤ C.e)
    (agree : ∀ i < C.n, i ∉ B → evalF w C.len (pt i) = evalF w' C.len (pt i)) : ∀ c < C.len, w c = w' c := unique' (points_inj inj (exact_iff.1 h).2.2) h B few agree

/-- The list of a table. -/
theorem lists (inj : Injective fun i : Fin C.n => pt i) (h : C.johnson) {Row : Type} (T : Row → ℕ → F) :
    ∃ L : Finset (Row → F[X]), #L ≤ C.list ∧ (∀ P ∈ L, ∀ r, (P r).degree < C.len) ∧ ∀ (w : Row → ℕ → F) (B : Finset ℕ), #B ≤ C.e →
      (∀ i < C.n, i ∉ B → ∀ r, T r i = evalF (w r) C.len (pt i)) → (fun r => polyOf (w r) C.len) ∈ L := by
  obtain ⟨pos, room, top⟩ := exact_iff.1 (johnson_iff.1 h).1
  have size := Final.listSize inj (k := C.len) pos (Nat.sub_le C.n C.e) (above h) fun r i => T r i
  have fin := Set.finite_of_encard_le_coe size
  refine ⟨fin.toFinset, ?_, fun P hP => (fin.mem_toFinset.1 hP).1, fun w B few agree => fin.mem_toFinset.2
    ⟨fun _ => degree_polyOf _ _, off C.n B, card_off _ _ few, fun r i hi => ?_⟩⟩
  · rw [fin.encard_eq_coe_toFinset_card] at size; exact_mod_cast size
  · rw [eval_polyOf]; exact agree i i.2 (mem_off.1 hi) r

/-- The bad challenges of a line. -/
theorem lines [Finite F] (h : C.johnson) {points : Fin C.n → F} (inj : Injective points) {Row : Type} [Finite Row] (first second : Row → Fin C.n → F) :
    (Regime.badChallenges points C.len (C.n - C.e) first second).ncard ≤ C.line := by
  have ab := above h
  obtain ⟨ex, two, epos, pos, h⟩ := johnson_iff.1 h
  obtain ⟨-, room, -⟩ := exact_iff.1 ex
  have a := Final.mutualCorrelatedAgreement inj two (show C.n - C.e < C.n by omega) ab first second
  have b := Final.challengeBound_le (n := C.n) (k := C.len) (a := C.n - C.e) (slack := max C.slack 3) (m := max ((C.slack + 1) / 2) 3)
    ⟨two, by omega⟩ (Nat.sub_le _ _) (by omega) (by
      rcases le_total 3 C.slack with c | c
      · rwa [max_eq_left c]
      · rw [max_eq_right c]
        rw [mul_assoc] at h ⊢
        generalize (C.len - 1) * C.n = u at h ⊢
        generalize (C.n - C.e) ^ 2 = v at h ⊢
        generalize C.slack = s at h pos c
        interval_cases s <;> omega)
  have c := a.trans b
  have one : (0 : ℝ) < 3 * (C.len - 1) := by
    have : (2 : ℝ) ≤ C.len := by exact_mod_cast two
    linarith
  rw [le_div_iff₀ one] at c
  unfold Code.line Regime.closedChallengeBound
  rw [Nat.le_div_iff_mul_le (by omega)]
  have d : ((C.len - 1 : ℕ) : ℝ) = C.len - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [← d] at c
  exact_mod_cast c

/-- Pairs of points at which two polynomials agree. -/
theorem pairs {P Q : F[X]} {len : ℕ} (hP : P.degree < len) (hQ : Q.degree < len) :
    ∃ S : Finset (F × F), #S ≤ len ^ 2 ∧ ∀ x y, P ≠ Q → P.eval x = Q.eval x → P.eval y = Q.eval y → (x, y) ∈ S := by
  classical
  have a : #(P - Q).roots.toFinset ≤ len := (Multiset.toFinset_card_le _).trans <| (card_roots' _).trans <|
    natDegree_le_iff_degree_le.2 ((degree_sub_le _ _).trans (max_le hP.le hQ.le))
  refine ⟨(P - Q).roots.toFinset ×ˢ (P - Q).roots.toFinset, ?_, fun x y ne hx hy => ?_⟩
  · rw [card_product, sq]; exact Nat.mul_le_mul a a
  · simp [sub_eq_zero, ne, hx, hy]

theorem row_iff {w : ℕ → F} {f ans z : List ℕ → F} {r : ℕ} : rowF pt w f ans z r C ↔ (∀ j < 2, ans [j, r] = pastF w C.skip C.len (z [j])) ∧
    ∃ B : Finset ℕ, #B ≤ C.e ∧ ∀ i < C.n, i ∉ B → f [i, r] = evalF w C.len (pt i) := by
  simp [rowF, memberF]

/-- Few pairs of points fail to tell members apart, from one another or from the rows of g. -/
theorem few_pairs (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (g f : List ℕ → F) (rows : ℕ) :
    (∃ S : Finset (F × F), #S ≤ rows * (C.list * C.len) ^ 2 ∧ ∀ z, ¬ outsideF pt f z rows C → (z [0], z [1]) ∈ S) ∧
    ∃ S : Finset (F × F), #S ≤ rows * (C.list * C.len) ^ 2 ∧ ∀ z, ¬ pinnedF pt g f z rows C → (z [0], z [1]) ∈ S := by
  classical
  choose L size _ mem using fun r : ℕ => lists (points_inj inj (exact_iff.1 (johnson_iff.1 h).1).2.2) h fun (_ : Unit) i => f [i, r]
  choose! S card hS using fun P Q : F[X] => pairs (P := P) (Q := Q) (len := C.len)
  let past (w : ℕ → F) : F[X] := polyOf (cut C.skip w) C.len
  have val (w x) : (past w).eval x = pastF w C.skip C.len x := by rw [eval_polyOf, pastF_cut]
  have back (w) : past (polyOf w C.len).coeff = past w := by
    ext c; simp only [past, coeff_polyOf, cut]; split_ifs <;> rfl
  have alike {w w'} (e : past w = past w') : C.alike w w' := fun c hc le => by simpa only [cut, if_pos le] using polyOf_inj e c hc
  have member {r ans z w} (hw : rowF pt w f ans z r C) : (fun _ => polyOf w C.len) ∈ L r := by
    obtain ⟨-, B, few, agree⟩ := row_iff.1 hw
    exact mem r (fun _ => w) B few fun i hi hB _ => agree i hi hB
  refine ⟨⟨(range rows).biUnion fun r => (L r ×ˢ L r).biUnion fun P => S (past (P.1 ()).coeff) (past (P.2 ()).coeff), ?_, fun z hz => ?_⟩,
    (range rows).biUnion fun r => (L r).biUnion fun P => S (past (P ()).coeff) (past fun c => g [c, r]), ?_, fun z hz => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ _ fun r _ => ?_).trans_eq (by rw [card_range])
    refine (card_biUnion_le_card_mul _ _ _ fun P _ => card _ _ (degree_polyOf _ _) (degree_polyOf _ _)).trans ?_
    rw [card_product, mul_pow, sq C.list]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (size r) (size r))
  · by_contra out
    refine hz fun r hr ans w w' hw hw' => alike (by_contra fun ne => out ?_)
    refine mem_biUnion.2 ⟨r, mem_range.2 hr, mem_biUnion.2 ⟨(_, _), mem_product.2 ⟨member hw, member hw'⟩, ?_⟩⟩
    show _ ∈ S (past (polyOf w C.len).coeff) (past (polyOf w' C.len).coeff)
    rw [back, back]
    refine hS _ _ (degree_polyOf _ _) (degree_polyOf _ _) _ _ ne ?_ ?_ <;>
      rw [val, val, ← (row_iff.1 hw).1 _ (by omega), ← (row_iff.1 hw').1 _ (by omega)]
  · refine (card_biUnion_le_card_mul _ _ _ fun r _ => ?_).trans_eq (by rw [card_range])
    refine (card_biUnion_le_card_mul _ _ _ fun P _ => card _ _ (degree_polyOf _ _) (degree_polyOf _ _)).trans ?_
    rw [mul_pow, sq C.list]
    exact Nat.mul_le_mul_right _ ((size r).trans (Nat.le_mul_self _))
  · by_contra out
    refine hz fun r hr ans w hw hg => alike (by_contra fun ne => out ?_)
    refine mem_biUnion.2 ⟨r, mem_range.2 hr, mem_biUnion.2 ⟨_, member hw, ?_⟩⟩
    show _ ∈ S (past (polyOf w C.len).coeff) _
    rw [back]
    refine hS _ _ (degree_polyOf _ _) (degree_polyOf _ _) _ _ ne ?_ ?_ <;>
      rw [val, val, ← (row_iff.1 hw).1 _ (by omega), ← hg _ (by omega)]
end

/-- A set of vectors that meets each line along one coordinate at most L times. -/
theorem fibres {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] (E : Finset (ι → K)) (j : ι) (L : ℕ)
    (h : ∀ M : ι → K, {z | update M j z ∈ E}.ncard ≤ L) : #E * Fintype.card K ≤ L * Fintype.card K ^ Fintype.card ι := by
  classical
  have a : #(E ×ˢ (univ : Finset K)) ≤ #((univ : Finset (ι → K)).biUnion fun M => {M} ×ˢ ({z | update M j z ∈ E} : Finset K)) := by
    refine card_le_card_of_injOn (fun x => (update x.1 j x.2, x.1 j)) (fun x hx => ?_) fun x _ y _ e => ?_
    · simp only [coe_product, Set.mem_prod, mem_coe] at hx
      exact mem_coe.2 (mem_biUnion.2 ⟨update x.1 j x.2, mem_univ _, by simp [hx.1]⟩)
    · have := congrArg (fun x : (ι → K) × K => (update x.1 j x.2, x.1 j)) e
      simpa using this
  have b := card_biUnion_le_card_mul (univ : Finset (ι → K)) (fun M => {M} ×ˢ ({z | update M j z ∈ E} : Finset K)) L fun M _ => by
    rw [card_product, card_singleton, one_mul, ← Set.ncard_coe_finset]
    simpa using h M
  rw [card_product, card_univ] at a
  rw [card_univ, Fintype.card_fun, mul_comm] at b
  exact a.trans b
end KL.CodesKit
