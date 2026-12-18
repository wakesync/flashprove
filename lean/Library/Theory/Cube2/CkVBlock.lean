-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkVBlock.lean: the numbers of a block for the quick checker: h in closed form (Pays) and the series Q by one power.
-/
import Theory.Cube2.CkV0
import Theory.Cube2.Rho
import Theory.Cube.TksFour

set_option autoImplicit false

namespace Cube2.Ck.V
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck

noncomputable section

/-- A walk stays below μ^t max 1 (θ / (μ - κ)). -/
theorem walk_le {θ q μ κ : ℝ} {π : ℕ → ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ μ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hκ : q ^ 2 ≤ κ * (1 - q)) (hκ0 : 0 ≤ κ) (hκμ : κ < μ)
    (hπ0 : ∀ m, 0 ≤ π m) (hπ1 : π 1 ≤ μ) (hπ : ∀ m, π m ≤ q ^ m) (t m : ℕ) :
    walk θ π t m ≤ μ ^ t * max 1 (θ / (μ - κ)) := by
  have hμ : 0 < μ := lt_of_le_of_lt hκ0 hκμ
  have hd : 0 < μ - κ := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = max 1 (θ / (μ - κ)) := ⟨_, rfl⟩
  rw [← hC]
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_left _ _
  have hx0 : ∀ m : ℕ, 0 ≤ q ^ m := fun m => pow_nonneg hq0 m
  have hx1 : ∀ m : ℕ, q ^ m ≤ 1 := fun m => pow_le_one₀ hq0 hq1
  have hcC : ∀ m : ℕ, C - (C - 1) * q ^ m ≤ C := fun m => by
    have := mul_nonneg (sub_nonneg.2 hC1) (hx0 m)
    linarith
  have hc1 : ∀ m : ℕ, 1 ≤ C - (C - 1) * q ^ m := fun m => by
    have := mul_le_mul_of_nonneg_left (hx1 m) (sub_nonneg.2 hC1)
    linarith
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → θ * (C - (C - 1) * x) + x * q ^ 2 * C ≤ μ * (C - (C - 1) * (x * q)) := fun x h0 h1 => by
    rcases le_total (θ / (μ - κ)) 1 with h | h
    · rw [max_eq_left h] at hC
      rw [div_le_one hd] at h
      have h2 : x * q ^ 2 ≤ q ^ 2 := mul_le_of_le_one_left (hx0 2) h1
      have h3 := mul_nonneg hκ0 hq0
      rw [hC]
      nlinarith
    · rw [max_eq_right h] at hC
      have e : θ = C * (μ - κ) := by rw [hC]; field_simp
      have h2 : 0 ≤ C - x * (C - q) := by
        have := mul_le_of_le_one_left (show 0 ≤ C - q by linarith) h1
        linarith
      have h3 := mul_nonneg (sub_nonneg.2 hθ) h2
      have h4 := mul_le_mul_of_nonneg_left hκ (mul_nonneg h0 (show 0 ≤ C by linarith))
      have e2 : μ * (C - (C - 1) * (x * q)) - θ * (C - (C - 1) * x) = x * C * (κ * (1 - q)) + (μ - θ) * (C - x * (C - q)) := by
        rw [e]; ring
      nlinarith
  have hW0 : ∀ t m, 0 ≤ walk θ π t m := by
    intro t
    induction t with
    | zero =>
      intro m
      cases m with
      | zero => exact le_of_eq (Cube.walk_zero_right θ π 0).symm
      | succ m => exact zero_le_one
    | succ t ih =>
      intro m
      cases m with
      | zero => exact le_of_eq (Cube.walk_zero_right θ π _).symm
      | succ m =>
        rw [walk_succ_succ]
        exact le_max_of_le_left (mul_nonneg hθ0 (ih m))
  have hst : ∀ t m, walk θ π (t + 1) (m + 1) ≤ θ * walk θ π t m + π (m + 1) * walk θ π t (m + 1) := fun t m => by
    rw [walk_succ_succ]
    have h1 := mul_nonneg (hπ0 (m + 1)) (hW0 t (m + 1))
    have h2 := mul_nonneg (hπ0 (m + 1)) (mul_nonneg hθ0 (hW0 t m))
    refine max_le (by linarith) (by nlinarith)
  have main : ∀ t m, walk θ π t (m + 1) ≤ μ ^ t * (C - (C - 1) * q ^ m) := by
    intro t
    induction t with
    | zero =>
      intro m
      rw [pow_zero, one_mul]
      exact hc1 m
    | succ t ih =>
      intro m
      have hp : 0 ≤ μ ^ t := pow_nonneg hμ.le t
      refine (hst t m).trans ?_
      cases m with
      | zero =>
        rw [Cube.walk_zero_right, mul_zero, zero_add]
        have := mul_le_mul hπ1 (ih 0) (hW0 t _) hμ.le
        refine this.trans (le_of_eq ?_)
        ring
      | succ m =>
        have h1 := mul_le_mul_of_nonneg_left (ih m) hθ0
        have h2 := mul_le_mul (hπ (m + 1 + 1)) ((ih (m + 1)).trans (mul_le_mul_of_nonneg_left (hcC (m + 1)) hp)) (hW0 t _) (hx0 _)
        have h3 := mul_le_mul_of_nonneg_left (key (q ^ m) (hx0 m) (hx1 m)) hp
        calc _ ≤ θ * (μ ^ t * (C - (C - 1) * q ^ m)) + q ^ (m + 1 + 1) * (μ ^ t * C) := add_le_add h1 h2
          _ = μ ^ t * (θ * (C - (C - 1) * q ^ m) + q ^ m * q ^ 2 * C) := by ring
          _ ≤ μ ^ t * (μ * (C - (C - 1) * (q ^ m * q))) := h3
          _ = _ := by ring
  have hp : 0 ≤ μ ^ t := pow_nonneg hμ.le t
  cases m with
  | zero =>
    rw [Cube.walk_zero_right]
    exact mul_nonneg hp (by linarith)
  | succ m => exact (main t m).trans (mul_le_mul_of_nonneg_left (hcC m) hp)

theorem div_succ_geB (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h : a ≤ (a / b + 1) * b := by
    have := Nat.lt_div_mul_add (a := a) hb
    rw [add_mul, one_mul]
    exact this.le
  exact_mod_cast h

/-- Q over 2^768 at z = Z / 2^40. -/
def qV (c hJ : ℕ) (bl : List ℕ) (Z : ℕ) : ℕ :=
  hor Z bl +. (hJ *. ((♮1099511627776 +. Z) ^. c -. (♮1 <<. ♮40 *. c)) >>. ♮40 *. c) +. ♮1

theorem qV_eq (c hJ : ℕ) (bl : List ℕ) (Z : ℕ) :
    qV c hJ bl Z = hor Z bl + (hJ * ((2 ^ 40 + Z) ^ c - 2 ^ (40 * c)) / 2 ^ (40 * c) + 1) := by
  unfold qV
  rw [shr_eq, shl_eq]
  show hor Z bl + hJ * ((1099511627776 + Z) ^ c - 1 * 2 ^ (40 * c)) / 2 ^ (40 * c) + 1 = _
  rw [one_mul, add_assoc, show (1099511627776 : ℕ) = 2 ^ 40 by norm_num]

end

end Cube2.Ck.V
