-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CodesMix.lean: the count under mix_agrees, over a field of degree two. -/
import KL.CodesKit
set_option linter.unusedSectionVars false
namespace KL.CodesKit
open Finset Function FlashProve Polynomial Module

section
variable {K : Type} [Field K] [Fintype K] {C : Code} {cnt : ℕ}
/-- A word plus the first j of cnt words under weights. -/
def part {n : ℕ} (U : Fin n → K) (G : Fin cnt → Fin n → K) (M : Fin cnt → K) (j : ℕ) (i : Fin n) : K :=
  U i + ∑ t, if t.1 < j then M t * G t i else 0
theorem part_succ {n : ℕ} (U : Fin n → K) (G : Fin cnt → Fin n → K) (M : Fin cnt → K) (j : Fin cnt) (i : Fin n) :
    part U G M (j + 1) i = part U G M j i + M j * G j i := by
  have : ∀ t : Fin cnt, (if t.1 < j + 1 then M t * G t i else 0) =
      (if t.1 < j then M t * G t i else 0) + if t = j then M t * G t i else 0 := fun t => by
    by_cases a : t = j
    · subst a; simp
    · have : t.1 ≠ j.1 := fun e => a (Fin.ext e)
      rw [if_neg a, add_zero]; exact if_congr (by omega) rfl rfl
  simp only [part, this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, add_assoc]
theorem part_update {n : ℕ} (U : Fin n → K) (G : Fin cnt → Fin n → K) (M : Fin cnt → K) (j : Fin cnt) (z : K) :
    part U G (update M j z) j = part U G M j := by
  funext i; unfold part; congr 1
  refine sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [update_of_ne (Fin.ne_of_lt h)]
  · rfl

theorem card_biUnion_mul {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) {k n : ℕ} (h : ∀ a ∈ s, #(f a) * k ≤ n) :
    #(s.biUnion f) * k ≤ #s * n :=
  (Nat.mul_le_mul_right _ card_biUnion_le).trans (by rw [sum_mul]; exact sum_le_card_nsmul _ _ _ h)

/-- Mutual correlated agreement for a word plus a combination. -/
theorem combination (h : C.johnson) {points : Fin C.n → K} (inj : Injective points) (U : Fin C.n → K) (G : Fin cnt → Fin C.n → K) :
    ∃ E : Finset (Fin cnt → K), #E * Fintype.card K ≤ cnt * (C.line * Fintype.card K ^ cnt) ∧ ∀ M ∉ E, ∀ S : Finset (Fin C.n), C.n - C.e ≤ #S →
      Regime.IsCodeWordOn points C.len (fun i => U i + ∑ t, M t * G t i) S →
      Regime.IsCodeWordOn points C.len U S ∧ ∀ t, Regime.IsCodeWordOn points C.len (G t) S := by
  classical
  refine ⟨univ.biUnion fun j : Fin cnt => {M : Fin cnt → K | M j ∈ Regime.badChallenges points C.len (C.n - C.e) (fun _ : Unit => part U G M j) fun _ => G j},
    ?_, fun M hM S large word => ?_⟩
  · refine (card_biUnion_mul _ _ fun j _ => fibres _ j C.line fun M => ?_).trans_eq (by simp)
    simpa [part_update] using lines h inj (fun _ : Unit => part U G M j) fun _ => G j
  · have step : ∀ j ≤ cnt, Regime.IsCodeWordOn points C.len (part U G M j) S →
        Regime.IsCodeWordOn points C.len U S ∧ ∀ t : Fin cnt, t.1 < j → Regime.IsCodeWordOn points C.len (G t) S := by
      intro j
      induction j with
      | zero => exact fun _ w => ⟨by convert w using 1; funext i; simp [part], fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hj w
        have both : ∀ _ : Unit, Regime.IsCodeWordOn points C.len (part U G M j) S ∧ Regime.IsCodeWordOn points C.len (G ⟨j, hj⟩) S := by
          by_contra no
          refine hM (mem_biUnion.2 ⟨⟨j, hj⟩, mem_univ _, mem_filter.2 ⟨mem_univ _, S, large, fun _ => ?_, no⟩⟩)
          convert w using 1
          exact funext fun i => (part_succ U G M ⟨j, hj⟩ i).symm
        obtain ⟨a, b⟩ := ih (by omega) (both ()).1
        refine ⟨a, fun t ht => ?_⟩
        by_cases e : t.1 = j
        · obtain rfl : t = ⟨j, hj⟩ := Fin.ext e
          exact (both ()).2
        · exact b t (by omega)
    obtain ⟨a, b⟩ := step cnt le_rfl (by convert word using 1; funext i; simp [part])
    exact ⟨a, fun t => b t t.2⟩

/-- A system of affine equations that is not zero. -/
theorem roots {J : Type} (D : J → K) (e : J → Fin cnt → K) : ∃ E : Finset (Fin cnt → K), #E * Fintype.card K ≤ Fintype.card K ^ cnt ∧
    ∀ M ∉ E, (∀ j, D j + ∑ t, M t * e j t = 0) → ∀ j, D j = 0 ∧ ∀ t, e j t = 0 := by
  classical
  by_cases all : ∀ j t, e j t = 0
  · exact ⟨∅, by simp, fun M _ h j => ⟨by simpa [all] using h j, all j⟩⟩
  · simp only [not_forall] at all
    obtain ⟨j, t, ne⟩ := all
    refine ⟨univ.filter fun M => D j + ∑ t, M t * e j t = 0, (fibres _ t 1 fun M => ?_).trans_eq (by simp), fun M hM h => absurd (by simpa using h j) hM⟩
    refine (Set.ncard_le_one (Set.toFinite _)).2 fun x hx y hy => ?_
    have split (x : K) : ∑ u, update M t x u * e j u = x * e j t + ∑ u ∈ univ.erase t, M u * e j u := by
      rw [← add_sum_erase _ _ (mem_univ t), update_self]
      congr 1
      exact sum_congr rfl fun u hu => by rw [update_of_ne (ne_of_mem_erase hu)]
    simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, split] at hx hy
    exact mul_right_cancel₀ ne (by linear_combination hx - hy)
end

variable {F K : Type} [Field F] [Field K] [Algebra F K] {pt : ℕ → F} {C : Code}
theorem descend (φ : K →ₗ[F] F) (w : ℕ → K) (k : ℕ) (x : F) : φ (evalF w k (algebraMap F K x)) = evalF (fun c => φ (w c)) k x := by
  unfold evalF; rw [map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
theorem evalF_mix (m : ℕ → F) (w₀ w₁ : List ℕ → F) (cnt len s : ℕ) (x : F) : evalF (fun c => mixF m w₀ 0 w₁ 0 cnt [c, s]) len x =
    evalF (fun c => w₀ [c, s]) len x + ∑ t ∈ range cnt, m (cnt * s + t) * evalF (fun c => w₁ [c, t]) len x := by
  simp only [evalF, mixF, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, zero_add, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
theorem pastF_mix (m : ℕ → F) (w₀ w₁ : List ℕ → F) (cnt skip len s : ℕ) (x : F) : pastF (fun c => mixF m w₀ 0 w₁ 0 cnt [c, s]) skip len x =
    pastF (fun c => w₀ [c, s]) skip len x + ∑ t ∈ range cnt, m (cnt * s + t) * pastF (fun c => w₁ [c, t]) skip len x := by
  simp only [pastF, mixF, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, zero_add, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]
theorem pastF_polyOf (w : ℕ → F) (skip len : ℕ) (x : F) : pastF (polyOf w len).coeff skip len x = pastF w skip len x :=
  pastF_congr (fun c hc _ => by rw [coeff_polyOf, if_pos hc]) x
theorem coords (β : K ≃ₗ[F] (Fin 2 → F)) {cnt : ℕ} (d : Fin 2 → F) (x : Fin cnt → Fin 2 → F) (e : Fin cnt → F) (s : Fin 2) :
    β (β.symm d + ∑ t, β.symm (x t) * algebraMap F K (e t)) s = d s + ∑ t, x t s * e t := by
  simp only [mul_comm _ (algebraMap F K _), ← Algebra.smul_def, map_add, map_sum, map_smul, LinearEquiv.apply_symm_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (e _)]

theorem mix_count [Fintype K] (β : K ≃ₗ[F] (Fin 2 → F)) (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) (h : C.johnson) (cnt : ℕ)
    (b a f ans z : List ℕ → F) (lo₀ lo : ℕ) :
    ∃ E : Finset (Fin cnt → K), #E * Fintype.card K ≤ (cnt * C.line + C.list) * Fintype.card K ^ cnt ∧
      ∀ m : ℕ → F, (fun t : Fin cnt => β.symm fun s => m (cnt * s + t)) ∉ E → agreementF pt m b a lo₀ f ans lo cnt z C := by
  classical
  have ex := (johnson_iff.1 h).1
  obtain ⟨E, size, good⟩ := combination (cnt := cnt) h ((algebraMap F K).injective.comp (points_inj inj (exact_iff.1 ex).2.2))
    (fun i => β.symm fun s => b [i, lo₀ + s]) fun t i => algebraMap F K (f [i, lo + t])
  obtain ⟨L, short, -, mem⟩ := lists (points_inj inj (exact_iff.1 (johnson_iff.1 h).1).2.2) h (Row := Fin 2 ⊕ Fin cnt) (Sum.elim (fun s i => b [i, lo₀ + s]) fun t i => f [i, lo + t])
  choose R few fits using fun P : Fin 2 ⊕ Fin cnt → F[X] => roots (cnt := cnt)
    (fun j : Fin 2 => β.symm fun s => a [j, lo₀ + s] - pastF (P (.inl s)).coeff C.skip C.len (z [j]))
    fun j t => algebraMap F K (ans [j, lo + t] - pastF (P (.inr t)).coeff C.skip C.len (z [j]))
  refine ⟨E ∪ L.biUnion R, ?_, fun m out w ⟨answers, B, small, agree⟩ => ?_⟩
  · refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
    rw [add_mul, add_mul, mul_assoc]
    exact Nat.add_le_add size ((card_biUnion_mul _ _ fun P _ => few P).trans (Nat.mul_le_mul_right _ short))
  rw [mem_union, not_or] at out
  simp only [mixF, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, zero_add] at answers agree
  obtain ⟨first, rest⟩ := good _ out.1 (off C.n B) (card_off _ _ small) ((codeWord_iff ..).2 ⟨fun c => β.symm fun s => w [c, s], fun i hi => by
    refine β.injective (funext fun s => ?_)
    rw [coords]
    refine Eq.trans ?_ (descend ((LinearMap.proj s).comp β.toLinearMap) _ _ _).symm
    have := agree i i.2 (mem_off.1 hi) s s.2
    rw [sum_range] at this
    simpa using this⟩)
  obtain ⟨u, hu⟩ := (codeWord_iff ..).1 first
  choose v hv using fun t => (codeWord_iff ..).1 (rest t)
  let φ : K →ₗ[F] F := ((LinearMap.proj 0).comp β.toLinearMap).comp (LinearMap.mulRight F (β.symm 1))
  have hφ (x : F) : φ (algebraMap F K x) = x := by simp [φ, ← Algebra.smul_def]
  let w₀ : List ℕ → F := fun l => if h : l.getD 1 0 < 2 then β (u (l.headD 0)) ⟨_, h⟩ else 0
  let w₁ : List ℕ → F := fun l => if h : l.getD 1 0 < cnt then φ (v ⟨_, h⟩ (l.headD 0)) else 0
  have a₀ : ∀ i < C.n, i ∉ B → ∀ s < 2, b [i, lo₀ + s] = evalF (fun c => w₀ [c, s]) C.len (pt i) := fun i hi hB s hs => by
    have := congrArg ((LinearMap.proj ⟨s, hs⟩).comp β.toLinearMap) (hu ⟨i, hi⟩ (mem_off.2 hB))
    rw [comp_apply, descend] at this
    simpa [w₀, show s ≤ 1 by omega] using this
  have a₁ : ∀ i < C.n, i ∉ B → ∀ t < cnt, f [i, lo + t] = evalF (fun c => w₁ [c, t]) C.len (pt i) := fun i hi hB t ht => by
    have := congrArg φ (hv ⟨t, ht⟩ ⟨i, hi⟩ (mem_off.2 hB))
    rw [comp_apply, descend, hφ] at this
    simpa [w₁, ht] using this
  clear_value w₀ w₁
  have same : ∀ s < 2, ∀ c < C.len, w [c, s] = mixF m w₀ 0 w₁ 0 cnt [c, s] := fun s hs =>
    unique inj ex (w := fun c => w [c, s]) (w' := fun c => mixF m w₀ 0 w₁ 0 cnt [c, s]) B small fun i hi hB => by
      rw [evalF_mix, ← agree i hi hB s hs, a₀ i hi hB s hs]
      congr 1
      exact sum_congr rfl fun t ht => by rw [a₁ i hi hB t (mem_range.1 ht)]
  have member := mem (Sum.elim (fun s c => w₀ [c, s]) fun t c => w₁ [c, t]) B small fun i hi hB r => by
    cases r with
    | inl s => exact a₀ i hi hB s s.2
    | inr t => exact a₁ i hi hB t t.2
  have zero := fits _ _ (fun hin => out.2 (mem_biUnion.2 ⟨_, member, hin⟩)) fun j => by
    refine β.injective (funext fun s => ?_)
    rw [coords]
    have := answers s s.2 j j.2
    rw [pastF_congr fun c hc _ => same s s.2 c hc, pastF_mix, sum_range, sum_range] at this
    simp only [pastF_polyOf, Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib, map_zero, Pi.zero_apply]
    linear_combination this
  simp only [pastF_polyOf, Sum.elim_inl, Sum.elim_inr, map_eq_zero, LinearEquiv.map_eq_zero_iff, sub_eq_zero] at zero
  refine ⟨w₀, w₁, ⟨fun s hs j hj => ?_, B, small, a₀⟩, fun t ht => row_iff.2 ⟨fun j hj => (zero ⟨j, hj⟩).2 ⟨t, ht⟩, B, small,
    fun i hi hB => a₁ i hi hB t ht⟩, fun c hc s hs => same s hs c hc⟩
  exact sub_eq_zero.1 (congrFun (zero ⟨j, hj⟩).1 ⟨s, hs⟩)
end KL.CodesKit
