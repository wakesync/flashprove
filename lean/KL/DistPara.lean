-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistPara.lean: the exact case of four places in a cube (MATRIX.md). -/
import KL.DistTop
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm : ℝ} {r : ℕ} {T : Finset σ}

def pat (i : Fin 3) (j : Fin 4) : Bool := !(j = 0 ∨ j = i.succ)
theorem pattern (y : Fin 4 → F) (hy : ∀ j, y j ≠ 0) (h : ∑ j, y j = 0) (hs : ∀ j ≠ 0, ∃ c : Fin 4 → Bool, c 0 ≠ c j ∧ ∑ j, (if c j = true then y j else 0) = 0) :
    ∃ i, ∀ j, y j = sgn F (pat i j) * y 0 := by
  have := hy 0; have := hy 1; have := hy 2; have := hy 3
  have k : ∀ j ≠ 0, (j ≠ 1 ∧ y 1 = -y 0) ∨ (j ≠ 2 ∧ y 2 = -y 0) ∨ (j ≠ (3 : Fin 4) ∧ y 3 = -y 0) := fun j hj => by
    obtain ⟨c, h1, h2⟩ := hs j hj
    rw [Fin.sum_univ_four] at h h2
    fin_cases j <;> cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;> cases h3 : c 3 <;> simp_all <;> grind
  have := k 1 (by decide); have := k 2 (by decide); have := k 3 (by decide)
  rw [Fin.sum_univ_four] at h
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ]
  simp [pat, sgn] at *
  grind
theorem signs_in (hF : BigChar F) (A : Submodule F (T → F)) (π : T → Bool) :
    share (fun s : T → Bool => (fun j => sgn F (s j) * sgn F (π j)) ∈ A) ≤ (1 / 2) ^ (#T - Module.finrank F A) := by
  let f : (T → F) →ₗ[F] Module.Dual F A := A.subtype.dualMap ∘ₗ dotProductBilin F F
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range f)
  rw [Subspace.dual_finrank_eq] at h2
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  refine (share_mono fun s hs y hy => ?_).trans ((few (fun j b => sgn F b * sgn F (π j)) (q := 1 / 2) (by norm_num)
    (fun j a => card_bool_le (fun e => sgn_true_ne hF (mul_right_cancel₀ (sgn_ne_zero _) e)) a) (LinearMap.ker f)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  exact (dotProduct_comm _ _).trans (LinearMap.congr_fun (LinearMap.mem_ker.1 hy) ⟨_, hs⟩)
theorem rank_drop {V U : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [AddCommGroup U] [Module F U] (f : V →ₗ[F] U) {K' K : Submodule F V} (h : K' ≤ K) :
    Module.finrank F K' + Module.finrank F (K.map f) ≤ Module.finrank F K + Module.finrank F (K'.map f) := by
  have e : ∀ K : Submodule F V, Module.finrank F (K.map f) + Module.finrank F (K ⊓ LinearMap.ker f : Submodule F V) = Module.finrank F K := fun K => by
    rw [← (f.domRestrict K).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq K, Submodule.map_comap_subtype]
  have := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker f) h)
  have := e K; have := e K'; omega

theorem para_holds (hF : BigChar F) (htd : 0 < td) (htd1 : td ≤ 1) (htm : 0 < tm) : Para F σ r td tm := fun T K hT => by
  let e : Fin 4 ≃ T := (T.equivFinOfCardEq hT).symm
  have : Nonempty σ := ⟨e 0⟩
  set m := Module.finrank F (K.map (res (F := F) T)) with hm
  let E : Fin 3 → (T → Bool) × (T → Lab (r + 1)) → Prop := fun i w => (fun j => sgn F (w.1 j) * sgn F (pat i (e.symm j))) ∈ K.map (res (F := F) T) ∧
    ∀ q, ∑ j, (if w.2 j q then sgn F (pat i (e.symm j)) else 0) = 0
  have p0 := pot_nonneg htd (Full : (σ → F) → Prop) K
  refine (avg_mono (g := fun ω => (if ∃ i ∈ univ, E i (splitE T _ (ω ∘ Subtype.val)) then (1 : ℝ) else 0) * (pot td Full K * (td ^ (m - 1) * tm⁻¹))) fun ω => ?_).trans ?_
  · unfold allH
    set K0 := kept (hForm (F := F) T ω) (fun _ => false) K
    by_cases hx : Inj T ω ∧ ∃ x ∈ K0, Full x
    swap
    · refine le_trans (b := 0) (le_of_eq ?_) (by positivity)
      split_ifs with h
      · rw [Cube2.val, pot_dead fun h' => hx ⟨h, h'⟩, zero_mul]
      · rfl
    obtain ⟨hi, x, hx, hf⟩ := hx
    have rows : ∀ y ∈ K0, _ := fun y hy => rows_of_halves (T := T) (ω := ω) (x := y) fun ρ => ((mem_kept _ _ _ _).1 hy).2 ρ rfl
    have r4 : ∀ ρ, ∑ j, (if inRow (ω (e j)).2 ρ = true then sgn F (ω (e j)).1 * x (e j) else 0) = 0 := fun ρ =>
      (e.sum_comp fun j : T => if inRow (ω j).2 ρ = true then sgn F (ω j).1 * x j else 0).trans ((sum_coe_sort T fun j => if inRow (ω j).2 ρ = true then sgn F (ω j).1 * x j else 0).trans (rows x hx ρ))
    have y0 := mul_ne_zero (sgn_ne_zero (F := F) (ω (e 0)).1) (hf (e 0))
    obtain ⟨i, hp⟩ := pattern (fun j => sgn F (ω (e j)).1 * x (e j)) (fun j => mul_ne_zero (sgn_ne_zero _) (hf _)) (by simpa [inRow] using r4 none) fun j hj =>
      let ⟨q, hq⟩ := Function.ne_iff.1 fun h => hj (e.injective (Subtype.ext (hi (e 0).2 (e j).2 h))).symm
      ⟨fun j => (ω (e j)).2 q, hq, r4 (some q)⟩
    rw [if_pos hi, if_pos, one_mul]
    on_goal 2 => refine ⟨i, mem_univ _, ⟨(sgn F (ω (e 0)).1 * x (e 0))⁻¹ • x, K.smul_mem _ (kept_le _ _ _ hx), funext fun j => ?_⟩, fun q => ?_⟩
    · have h1 : Module.finrank F (K0.map (res (F := F) T)) = 1 := by
        refine le_antisymm ((Submodule.finrank_mono (t := F ∙ res T x) ?_).trans (by simpa using finrank_span_le_card {res (F := F) T x})) (finrank_res_bounds (by omega) ⟨x, hx, hf⟩).1
        rintro _ ⟨y, hy, rfl⟩
        refine Submodule.mem_span_singleton.2 ⟨y (e 0) / x (e 0), funext fun j => ?_⟩
        have hz := rows _ (K0.sub_mem (K0.smul_mem (y (e 0) / x (e 0)) hx) hy)
        have z0 : ((y (e 0) / x (e 0)) • x - y) (e 0) = 0 := by simp [div_mul_cancel₀ _ (hf _)]
        refine sub_eq_zero.1 (show ((y (e 0) / x (e 0)) • x - y) j = 0 from ?_)
        by_cases hj : (j : σ) = e 0
        · rw [hj, z0]
        exact (mul_eq_zero.1 (three (T.erase (e 0)) (by rw [card_erase_of_mem (e 0).2]; omega) (fun j => (ω j).2) (hi.mono (coe_subset.2 (erase_subset _ _)))
          (fun j => sgn F (ω j).1 * ((y (e 0) / x (e 0)) • x - y) j) (fun ρ => (sum_erase _ (by simp only [z0]; simp)).trans (hz ρ)) j (mem_erase.2 ⟨hj, j.2⟩))).resolve_left (sgn_ne_zero _)
      have h2 := rank_drop (res (F := F) T) (kept_le (hForm (F := F) T ω) (fun _ => false) K)
      have h3 := Submodule.finrank_mono (kept_le (hForm (F := F) T ω) (fun _ => false) K)
      rw [Cube2.val, h1, pow_one, ← mul_assoc, pot, pot, if_pos ⟨x, hx, hf⟩, if_pos ⟨x, kept_le _ _ _ hx, hf⟩]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← div_le_iff₀ (by positivity), div_eq_mul_inv, ← inv_pow, ← pow_add]
      exact pow_le_pow_right₀ ((one_le_inv₀ htd).2 htd1) (by change Module.finrank F K0 + m ≤ _ + Module.finrank F (K0.map _) at h2; change Module.finrank F K0 ≤ _ at h3; omega)
    · obtain ⟨j, rfl⟩ := e.surjective j
      show _⁻¹ * x (e j) = sgn F (ω (e j)).1 * sgn F (pat i (e.symm (e j)))
      rw [e.symm_apply_apply, inv_mul_eq_iff_eq_mul₀ y0, mul_left_comm, mul_comm (_ * _), ← hp j, ← mul_assoc]
      cases (ω (e j)).1 <;> simp [sgn]
    · refine mul_right_cancel₀ y0 (Eq.trans ?_ ((r4 (some q)).trans (zero_mul _).symm))
      rw [← e.sum_comp, sum_mul]
      exact sum_congr rfl fun j _ => by rw [e.symm_apply_apply, ite_mul, zero_mul, ← hp j]; rfl
  · rw [← avg_mul_right, Phi, para, ← hm]
    refine le_trans (mul_le_mul_of_nonneg_right (b := _) (c := 3 * ((1 / 2) ^ (4 - m) * (3 / 8) ^ (r + 1))) ?_ (by positivity)) (le_of_eq (by ring))
    refine le_trans (b := share fun w => ∃ i ∈ univ, E i w) (le_of_eq ?_) ((share_exists _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => ?_).trans (by simp; rfl)))
    · rw [← share_equiv (splitE T (r + 1)), share, ← avg_comp (Subtype.val : T → σ) Subtype.val_injective]
      congr!
    · refine (both (fun s : T → Bool => (fun j => sgn F (s j) * sgn F (pat i (e.symm j))) ∈ K.map (res (F := F) T))
        fun L : T → Lab (r + 1) => ∀ q, ∑ j, (if L j q then sgn F (pat i (e.symm j)) else 0) = 0).trans_le
        (mul_le_mul (by simpa [hT] using signs_in hF (K.map (res (F := F) T)) fun j => pat i (e.symm j)) ?_ (share_nonneg _) (by positivity))
      rw [← share_equiv (swapE T (r + 1))]
      refine (share_all fun c : T → Bool => ∑ j, (if c j then sgn F (pat i (e.symm j)) else 0) = 0).trans_le (pow_le_pow_left₀ (share_nonneg _) ?_ _)
      have := (Nat.cast_le (α := ℝ)).2 (offord hF (J := T) (by simp [hT]) (fun j => sgn F (pat i (e.symm j))) (fun _ => sgn_ne_zero _) 0)
      rw [share_eq, Fintype.card_fun, Fintype.card_bool, div_le_iff₀ (by positivity)]
      rw [Fintype.card_coe, hT] at *
      exact le_trans (le_of_eq (by congr!)) (this.trans (by norm_num [Nat.choose]))
theorem paras (p : ℕ) [Big p] : Paras p := fun _ _ _ _ _ => para_holds fun n h0 hn => bigP n h0 (by omega)
end KL.Dist
