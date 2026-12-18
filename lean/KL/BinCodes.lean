-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinCodes.lean: few points and coins are bad for a binary root. -/
import KL.BinField
import KL.CodesMix
set_option linter.unusedSectionVars false
namespace KL.Bin
open Finset Function FlashProve FlashProve.Compiler CodesKit Polynomial
open scoped ENNReal NNRat
variable {C : Code}
theorem fits (top : C.n ≤ 2 ^ 32) (h : C.exact) : C.len ≤ 2 ^ 32 := by have := exact_iff.1 h; omega
theorem enc_unique (top : C.n ≤ 2 ^ 32) (h : C.exact) {w w' : ℕ → E} (B : Finset ℕ) (few : #B ≤ C.e)
    (agree : ∀ i < C.n, i ∉ B → enc w C.len (point i) = enc w' C.len (point i)) : ∀ c < C.len, w c = w' c := by
  obtain ⟨a, -, b⟩ := enc_poly (fits top h)
  obtain ⟨u, hu⟩ := a w
  obtain ⟨u', hu'⟩ := a w'
  exact b w w' fun v => by rw [hu, hu', evalF_congr (unique' (points_inj point_inj top) h B few (by simpa only [hu, hu'] using agree))]
/-- The list of a table. -/
theorem near_list (top : C.n ≤ 2 ^ 32) (h : C.johnson) (f : ℕ → ℕ → E) (rows : ℕ) : ∃ L : Finset (ℕ → E[X]), #L ≤ C.list ∧ (∀ P ∈ L, ∀ r, (P r).degree < C.len) ∧
    ∀ w, near w f rows C → ∃ P ∈ L, ∀ r v, (P r).eval v = if r < rows then enc (w · r) C.len v else 0 := by
  obtain ⟨L, size, deg, mem⟩ := lists (points_inj point_inj top) h fun r i => if r < rows then f i r else 0
  choose u hu using (enc_poly (fits top (johnson_iff.1 h).1)).1
  have value (w : ℕ → ℕ → E) (r v) : evalF (if r < rows then u (w · r) else 0) C.len v = if r < rows then enc (w · r) C.len v else 0 := by
    split
    · rw [hu]
    · simp [evalF]
  refine ⟨L, size, deg, fun w ⟨B, few, agree⟩ => ⟨_, mem (fun r => if r < rows then u (w · r) else 0) B few fun i hi hB r => ?_, fun r v => by rw [eval_polyOf, value]⟩⟩
  rw [value]; exact ite_congr rfl (agree i hi hB r) fun _ => rfl
/-- Few points are roots of all rows, unless every row is 0. -/
theorem common (P : ℕ → E[X]) {d : ℕ} (deg : ∀ r, (P r).natDegree ≤ d) : ∃ S : Finset E, #S ≤ d ∧ ∀ z ∉ S, (∀ r, (P r).eval z = 0) → ∀ r, P r = 0 := by
  by_cases all : ∀ r, P r = 0
  · exact ⟨∅, by simp, fun _ _ _ => all⟩
  · obtain ⟨r, ne⟩ := not_forall.1 all
    exact ⟨(P r).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (deg r)), fun z out e => absurd (by simpa [ne] using e r) out⟩
theorem outside_count (top : C.n ≤ 2 ^ 32) (h : C.johnson) (f : ℕ → ℕ → E) (rows : ℕ) : ∃ S : Finset E, #S ≤ C.list ^ 2 * C.len ∧ ∀ z ∉ S, ∀ w w', near w f rows C → near w' f rows C →
    (∀ r < rows, enc (w · r) C.len z = enc (w' · r) C.len z) → ∀ c < C.len, ∀ r < rows, w c r = w' c r := by
  obtain ⟨L, size, deg, mem⟩ := near_list top h f rows
  choose! S card hS using fun P => common P (d := C.len)
  have low {P Q} (hP : P ∈ L) (hQ : Q ∈ L) (r) : ((P - Q) r).natDegree ≤ C.len :=
    natDegree_le_iff_degree_le.2 ((degree_sub_le _ _).trans (max_le (deg P hP r).le (deg Q hQ r).le))
  refine ⟨(L ×ˢ L).biUnion fun P => S (P.1 - P.2), ?_, fun z out w w' hw hw' e c hc r hr => ?_⟩
  · refine (card_biUnion_le_card_mul _ _ _ fun P hP => card _ (low (mem_product.1 hP).1 (mem_product.1 hP).2)).trans ?_
    rw [card_product, sq]; gcongr
  · obtain ⟨P, hP, a⟩ := mem w hw
    obtain ⟨Q, hQ, b⟩ := mem w' hw'
    have same := sub_eq_zero.1 (hS _ (low hP hQ) z (fun hz => out (mem_biUnion.2 ⟨(P, Q), mem_product.2 ⟨hP, hQ⟩, hz⟩)) (fun r => by
      rw [Pi.sub_apply, eval_sub, a, b, sub_eq_zero]; exact ite_congr rfl (e r) fun _ => rfl) r)
    exact (enc_poly (fits top (johnson_iff.1 h).1)).2.2 (w · r) (w' · r) (fun v => by simpa only [same, b, if_pos hr] using (a r v).symm) c hc
theorem enc_congr {w w' : ℕ → E} {len : ℕ} (h : ∀ c < len, w c = w' c) (v : E) : enc w len v = enc w' len v := sum_congr rfl fun c hc => by rw [h c (mem_range.1 hc)]
theorem enc_add (w w' : ℕ → E) (len : ℕ) (v : E) : enc (fun c => w c + w' c) len v = enc w len v + enc w' len v := by simp only [enc, add_mul, sum_add_distrib]
theorem enc_line (k : E) (w : ℕ → ℕ → E) (len r : ℕ) (v : E) : enc (fun c => line k (w c) r) len v = line k (fun r => enc (w · r) len v) r := by
  simp only [enc, line, add_mul, sum_add_distrib, mul_sum, mul_assoc]
theorem pairs_lt {P : ℕ → Prop} {rows : ℕ} (h : ∀ r < rows, P (2 * r) ∧ P (2 * r + 1)) : ∀ r < 2 * rows, P r := fun r hr => by
  obtain ⟨s, rfl | rfl⟩ := r.even_or_odd'
  exacts [(h s (by omega)).1, (h s (by omega)).2]
theorem fold_count (top : C.n ≤ 2 ^ 32) (h : C.johnson) (f : ℕ → ℕ → E) (ans : ℕ → E) (z : E) (rows : ℕ) : ∃ S : Finset E, #S ≤ C.line + C.list + 1 ∧ ∀ k ∉ S, ∀ w',
    member w' (fun i => line k (f i)) (line k ans) z rows C → ∃ w, member w f ans z (2 * rows) C ∧ ∀ c < C.len, ∀ r < rows, w' c r = line k (w c) r := by
  have ex := (johnson_iff.1 h).1
  obtain ⟨L, size, -, mem⟩ := near_list top h f (2 * rows)
  have word (g : Fin C.n → E) (S) : Regime.IsCodeWordOn (fun i : Fin C.n => point i) C.len g S ↔ ∃ w, ∀ i ∈ S, g i = enc w C.len (point i) := by
    obtain ⟨a, b, -⟩ := enc_poly (fits top ex)
    rw [codeWord_iff]
    exact ⟨fun ⟨u, e⟩ => (b u).imp fun w hw => by simpa only [hw] using e, fun ⟨w, e⟩ => (a w).imp fun u hu => by simpa only [hu] using e⟩
  have bad := lines h (points_inj point_inj top) (fun (r : Fin rows) i => f i (2 * r)) fun r i => f i (2 * r + 1) - f i (2 * r)
  rw [Set.ncard_eq_toFinset_card _] at bad
  let gap (P : ℕ → E[X]) (r : ℕ) : E := if r < 2 * rows then ans r - (P r).eval z else 0
  choose S card hS using fun P => common (fun r => Polynomial.C (gap P (2 * r + 1) - gap P (2 * r)) * X + Polynomial.C (gap P (2 * r))) fun _ => natDegree_linear_le
  refine ⟨_ ∪ L.biUnion S, (card_union_le _ _).trans (Nat.le_succ_of_le (Nat.add_le_add bad ((card_biUnion_le_card_mul _ _ _ fun P _ => card P).trans (by omega)))),
    fun k out w' ⟨answers, B, few, agree⟩ => ?_⟩
  rw [mem_union, not_or, Set.Finite.mem_toFinset] at out
  have both := by_contra fun no => out.1 ⟨off C.n B, card_off _ _ few, fun r => (word ..).2 ⟨(w' · r), fun i hi => by
    rw [← agree i i.2 (mem_off.1 hi) r r.2]; simp only [line]; ring⟩, no⟩
  simp only [word, Fin.forall_iff, mem_off, forall_and] at both
  choose! u hu using both.1
  choose! d hd using both.2
  obtain ⟨w, even, odd⟩ : ∃ w : ℕ → ℕ → E, (∀ c r, w c (2 * r) = u r c) ∧ ∀ c r, w c (2 * r + 1) = u r c + d r c :=
    ⟨fun c r => u (r / 2) c + if r % 2 = 1 then d (r / 2) c else 0, by simp, fun c r => by simp [show (2 * r + 1) / 2 = r by omega]⟩
  have close : ∀ i < C.n, i ∉ B → ∀ r < 2 * rows, f i r = enc (w · r) C.len (point i) := fun i hi hB => pairs_lt fun r hr => by
    simp only [even, odd, enc_add, ← hu r hr i hi hB, ← hd r hr i hi hB, add_sub_cancel, and_self]
  have same : ∀ r < rows, ∀ c < C.len, w' c r = line k (w c) r := fun r hr => enc_unique top ex B few fun i hi hB => by
    rw [enc_line, ← agree i hi hB r hr]; simp only [line]; rw [close i hi hB _ (by omega), close i hi hB _ (by omega)]
  obtain ⟨P, hP, a⟩ := mem w ⟨B, few, close⟩
  have value {r} (hr : r < 2 * rows) : gap P r = ans r - enc (w · r) C.len z := by simp only [gap, a, if_pos hr]
  have zero := hS P k (fun hk => out.2 (mem_biUnion.2 ⟨P, hP, hk⟩)) fun r => by
    simp only [eval_add, eval_mul, eval_C, eval_X]
    by_cases hr : r < rows
    · have := answers r hr
      rw [enc_congr (same r hr), enc_line, line, line] at this
      rw [value (by omega), value (by omega)]; linear_combination this
    · simp only [gap]; rw [if_neg (by omega), if_neg (by omega)]; simp
  refine ⟨w, ⟨pairs_lt fun r hr => ?_, B, few, close⟩, fun c hc r hr => same r hr c hc⟩
  have a0 := congrArg (·.eval 0) (zero r)
  have a1 := congrArg (·.eval 1) (zero r)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_zero, mul_zero, zero_add, mul_one, sub_add_cancel] at a0 a1
  rw [value (by omega), sub_eq_zero] at a0 a1
  exact ⟨a0, a1⟩
end KL.Bin
