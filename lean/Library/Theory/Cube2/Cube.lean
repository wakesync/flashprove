-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Cube.lean: one cube: the total, summed over the rows in Z.
-/
import Theory.Cube2.Rows

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Cube2
open Finset HZ Cube
open scoped Classical

variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {td tm u : ℝ} {r : ℕ}

theorem share_two {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) (x z : ℝ) :
    (avg fun a => if p a then x else z) = share p * x + (1 - share p) * z := by
  have h : ∀ a, (if p a then x else z) = (if p a then (1 : ℝ) else 0) * x + (z + (if p a then (1 : ℝ) else 0) * (-z)) := fun a => by
    by_cases hp : p a <;> simp [hp]
  rw [avg_congr h, avg_add, avg_add, ← avg_mul_right, ← avg_mul_right, avg_const]
  unfold share
  ring

/-- **The total.** -/
theorem tot_step (hF : BigChar F) (htd : 0 < td) {T : Finset σ} (hT1 : 1 ≤ #T) (hT : #T ≤ 64)
    (A X : ℕ → ℝ) (hX : ∀ m, m < #T → 0 ≤ X m) (K : Submodule F (σ → F)) (hK : ∃ x ∈ K, Full x) :
    (avg fun s : T → Bool => (if K ≤ LinearMap.ker (totF F s ∘ₗ res (F := F) T) then 0
        else u * (pot td Full K * A (Module.finrank F (K.map (res (F := F) T))))) +
      pot td Full (K ⊓ LinearMap.ker (totF F s ∘ₗ res (F := F) T)) *
        X (Module.finrank F ((K ⊓ LinearMap.ker (totF F s ∘ₗ res (F := F) T)).map (res (F := F) T)))) ≤
      pot td Full K * totStep #T td u A X (Module.finrank F (K.map (res (F := F) T))) := by
  haveI : Nonempty σ := let ⟨j, _⟩ := card_pos.1 (show 0 < #T by omega); ⟨j⟩
  obtain ⟨hm1, hmk⟩ := finrank_res_bounds hT1 hK
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank F (K.map (res (F := F) T)) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm1).symm⟩
  set p := pot td Full K with hp
  have hp0 : 0 ≤ p := pot_nonneg htd _ _
  set idle : (T → Bool) → Prop := fun s => K ≤ LinearMap.ker (totF F s ∘ₗ res (F := F) T) with hidle
  have hpt : ∀ s : T → Bool, ((if K ≤ LinearMap.ker (totF F s ∘ₗ res (F := F) T) then 0
        else u * (p * A (Module.finrank F (K.map (res (F := F) T))))) +
      pot td Full (K ⊓ LinearMap.ker (totF F s ∘ₗ res (F := F) T)) *
        X (Module.finrank F ((K ⊓ LinearMap.ker (totF F s ∘ₗ res (F := F) T)).map (res (F := F) T)))) ≤
      (if idle s then p * X (m + 1) else p * (u * A (m + 1) + td * X m)) := fun s => by
    by_cases hc : idle s
    · have hc' : K ≤ LinearMap.ker (totF F s ∘ₗ res (F := F) T) := hc
      rw [if_pos hc', if_pos hc, inf_eq_left.2 hc', hm, zero_add]
    · have hc' : ¬ K ≤ LinearMap.ker (totF F s ∘ₗ res (F := F) T) := hc
      rw [if_neg hc', if_neg hc]
      obtain ⟨-, h2⟩ := drop_one (res (F := F) T) (totF F s) K hc'
      have h2' : Module.finrank F ((K ⊓ LinearMap.ker (totF F s ∘ₗ res (F := F) T)).map (res (F := F) T)) = m := by omega
      rw [h2', hm]
      have h3 := mul_le_mul_of_nonneg_right (pot_drop htd _ hc') (hX m (by omega))
      calc _ ≤ u * (p * A (m + 1)) + td * p * X m := add_le_add le_rfl h3
        _ = _ := by ring
  refine (avg_mono hpt).trans ?_
  rw [share_two, hm]
  have h0 := share_nonneg idle
  have hlo : share idle ≤ if m + 1 < #T then lo #T (m + 1) else 0 := by
    split_ifs with hlt
    · have := stay_tot hF hT K hK
      rw [hm] at this
      exact this
    · have hno : ∀ s, ¬ idle s := fun s hs => by
        have htop : K.map (res (F := F) T) = ⊤ := by
          refine Submodule.eq_top_of_finrank_eq ?_
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
          omega
        obtain ⟨j, hj⟩ := card_pos.1 (show 0 < #T by omega)
        have hy : (Pi.single (⟨j, hj⟩ : T) (1 : F) : T → F) ∈ K.map (res (F := F) T) := by rw [htop]; exact Submodule.mem_top
        obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hy
        have h1 := LinearMap.mem_ker.1 (hs hx)
        rw [LinearMap.comp_apply, hxy, totF_apply, sum_eq_single (⟨j, hj⟩ : T)] at h1
        · rw [Pi.single_eq_same, mul_one] at h1
          exact sgn_ne_zero _ h1
        · intro i _ hij
          rw [Pi.single_eq_of_ne hij, mul_zero]
        · simp
      refine le_of_eq ?_
      unfold share
      exact (avg_congr fun s => if_neg (hno s)).trans avg_zero
  set x := u * A (m + 1) + td * X m with hx
  set a := (if m + 1 < #T then lo #T (m + 1) else 0) with ha
  have h1 : share idle * (X (m + 1) - x) ≤ a * max (X (m + 1) - x) 0 := by
    calc share idle * (X (m + 1) - x) ≤ share idle * max (X (m + 1) - x) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) h0
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (le_max_right _ _)
  calc _ = p * (x + share idle * (X (m + 1) - x)) := by ring
    _ ≤ p * (x + a * max (X (m + 1) - x) 0) := mul_le_mul_of_nonneg_left (by linarith) hp0
    _ = _ := rfl

end Cube2
