-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube/Stage.lean: the sums of the cubes on one support, with independent labels and signs.
-/
import Theory.Cube.Walk
import Theory.Cube.Offord

set_option autoImplicit false

namespace Cube
open Finset HZ
open scoped Classical

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] [Nonempty σ] {θ : ℝ} {r : ℕ}

/-- A word with no zero. -/
def Full (x : σ → F) : Prop := ∀ j, x j ≠ 0

/-- The sum ρ of the cube that holds the places T. -/
def rowForm (T : Finset σ) (ω : σ → Bool × Lab r) (ρ : Row r) : (σ → F) →ₗ[F] F :=
  ∑ j ∈ T, (if inRow (ω j).2 ρ = true then sgn F (ω j).1 else 0) • LinearMap.proj j

/-! ## Helpers for cube_paid -/

theorem sgn_ne_zero (b : Bool) : sgn F b ≠ 0 := by
  cases b <;> simp [sgn]

theorem sgn_true_ne (hF : BigChar F) : sgn F true ≠ sgn F false := by
  intro h
  simp only [sgn, if_true, Bool.false_eq_true, if_false] at h
  apply hF 2 (by norm_num) (by norm_num)
  push_cast
  linear_combination -h

theorem walk_zero_right (θ : ℝ) (π : ℕ → ℝ) : ∀ t, walk θ π t 0 = 0
  | 0 => by simp [walk]
  | _ + 1 => rfl

theorem card_bool_le {φ : Bool → F} (h : φ true ≠ φ false) (a : F) :
    (#{l : Bool | φ l = a} : ℝ) ≤ 1 / 2 * Fintype.card Bool := by
  have h1 : #{l : Bool | φ l = a} ≤ 1 := card_le_one.2 fun b hb b' hb' => by
    simp only [mem_filter, mem_univ, true_and] at hb hb'
    cases b <;> cases b' <;>
      first | rfl | exact absurd (hb.trans hb'.symm) h | exact absurd (hb'.trans hb.symm) h
  have h2 : (#{l : Bool | φ l = a} : ℝ) ≤ 1 := by exact_mod_cast h1
  calc (#{l : Bool | φ l = a} : ℝ) ≤ 1 := h2
    _ = 1 / 2 * Fintype.card Bool := by rw [Fintype.card_bool]; norm_num

variable (F) in
/-- The total row, on the places of T, with the signs s. -/
noncomputable def totF {T : Finset σ} (s : T → Bool) : (T → F) →ₗ[F] F := ∑ j, sgn F (s j) • LinearMap.proj j

variable (F) in
/-- The row of one label bit, c its column on the places of T, with the signs s. -/
noncomputable def labF {T : Finset σ} (s c : T → Bool) : (T → F) →ₗ[F] F :=
  ∑ j, (if c j = true then sgn F (s j) else 0) • LinearMap.proj j

theorem totF_apply {T : Finset σ} (s : T → Bool) (u : T → F) : totF F s u = ∑ j, sgn F (s j) * u j := by
  simp [totF]

theorem labF_apply {T : Finset σ} (s c : T → Bool) (u : T → F) :
    labF F s c u = ∑ j, (if c j = true then sgn F (s j) else 0) * u j := by
  simp only [labF, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

theorem rowForm_apply (T : Finset σ) (ω : σ → Bool × Lab r) (ρ : Row r) (x : σ → F) :
    rowForm T ω ρ x = ∑ j ∈ T, if inRow (ω j).2 ρ = true then sgn F (ω j).1 * x j else 0 := by
  simp only [rowForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem rowForm_some (T : Finset σ) (ω : σ → Bool × Lab r) (q : Fin r) :
    rowForm (F := F) T ω (some q) = labF F (fun j : T => (ω j).1) (fun j : T => (ω j).2 q) ∘ₗ res T := by
  refine LinearMap.ext fun x => ?_
  rw [rowForm_apply, LinearMap.comp_apply, labF_apply]
  conv_lhs => rw [← Finset.sum_coe_sort T]
  refine sum_congr rfl fun j _ => ?_
  simp only [inRow, res, LinearMap.funLeft_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Splitting a place's draw into its sign and its label. -/
def splitE (T : Finset σ) (r : ℕ) : (T → Bool × Lab r) ≃ (T → Bool) × (T → Lab r) where
  toFun w := (fun j => (w j).1, fun j => (w j).2)
  invFun p j := (p.1 j, p.2 j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Labels read column by column. -/
def swapE (T : Finset σ) (r : ℕ) : (Fin r → T → Bool) ≃ (T → Lab r) where
  toFun C j q := C q j
  invFun L q j := L j q
  left_inv _ := rfl
  right_inv _ := rfl

theorem stay_tot (hF : BigChar F) {T : Finset σ} (hT : #T ≤ 64) (K' : Submodule F (σ → F)) (hK' : ∃ x ∈ K', Full x) :
    share (fun s : T → Bool => K' ≤ LinearMap.ker (totF F s ∘ₗ res T)) ≤
      stay #T (Module.finrank F (K'.map (res (F := F) T))) := by
  unfold stay
  refine le_min ?_ ?_
  · refine le_trans (share_mono fun s hs => ?_) (few (fun (_ : T) (b : Bool) => sgn F b) (q := 1 / 2)
      (by norm_num) (fun _ a => card_bool_le (sgn_true_ne hF) a) (K'.map (res T)))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    have := hs hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, totF_apply] at this
    exact this
  · obtain ⟨x, hxK, hxF⟩ := hK'
    have h := offord_sign hF (J := T) (by rwa [Fintype.card_coe]) (fun j => x j) (fun j => hxF j) 0
    rw [Fintype.card_coe] at h
    refine le_trans (share_mono (E' := fun s : T → Bool => ∑ j, sgn F (s j) * x j = 0) fun s hs => ?_) ?_
    · have := hs hxK
      rw [LinearMap.mem_ker, LinearMap.comp_apply, totF_apply] at this
      exact this
    · rw [share_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      push_cast
      gcongr

theorem stay_lab (hF : BigChar F) {T : Finset σ} (hT : #T ≤ 64) (s : T → Bool) (K' : Submodule F (σ → F))
    (hK' : ∃ x ∈ K', Full x) :
    share (fun c : T → Bool => K' ≤ LinearMap.ker (labF F s c ∘ₗ res T)) ≤
      stay #T (Module.finrank F (K'.map (res (F := F) T))) := by
  unfold stay
  refine le_min ?_ ?_
  · refine le_trans (share_mono fun c hc => ?_) (few (fun j (b : Bool) => if b = true then sgn F (s j) else 0)
      (q := 1 / 2) (by norm_num) (fun j a => card_bool_le (by simpa using sgn_ne_zero (F := F) (s j)) a) (K'.map (res T)))
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    have := hc hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, labF_apply] at this
    exact this
  · obtain ⟨x, hxK, hxF⟩ := hK'
    have hy : ∀ j : T, sgn F (s j) * x j ≠ 0 := fun j => mul_ne_zero (sgn_ne_zero _) (hxF j)
    have h := offord hF (J := T) (by rwa [Fintype.card_coe]) (fun j => sgn F (s j) * x j) hy 0
    rw [Fintype.card_coe] at h
    refine le_trans (share_mono (E' := fun c : T → Bool => ∑ j, (if c j then sgn F (s j) * x j else 0) = 0)
      fun c hc => ?_) ?_
    · have := hc hxK
      rw [LinearMap.mem_ker, LinearMap.comp_apply, labF_apply] at this
      refine Eq.trans ?_ this
      refine sum_congr rfl fun j _ => ?_
      simp only [res, LinearMap.funLeft_apply, Function.comp_apply]
      split_ifs <;> simp
    · rw [share_eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      push_cast
      gcongr

theorem finrank_res_bounds {T : Finset σ} (hT : 1 ≤ #T) {K : Submodule F (σ → F)} (hK : ∃ x ∈ K, Full x) :
    1 ≤ Module.finrank F (K.map (res (F := F) T)) ∧ Module.finrank F (K.map (res (F := F) T)) ≤ #T := by
  obtain ⟨x, hxK, hxF⟩ := hK
  constructor
  · rw [Nat.one_le_iff_ne_zero]
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    have hm : res (F := F) T x ∈ K.map (res T) := Submodule.mem_map_of_mem hxK
    rw [h0, Submodule.mem_bot] at hm
    obtain ⟨j, hj⟩ := card_pos.1 (by omega : 0 < #T)
    exact hxF j (congrFun hm ⟨j, hj⟩)
  · calc Module.finrank F (K.map (res (F := F) T)) ≤ Module.finrank F (T → F) := Submodule.finrank_le _
      _ = #T := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end Cube
