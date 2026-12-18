-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Chain/Score.lean: the cap on work. Not part of the game.
-/
import HashCoreProof.Long.Chain.Chance
open Finset
open scoped ENNReal
namespace Chain

variable {dg dn : ℕ}

variable {ι : Type} [Fintype ι]

/-- If a test passes with chance 1 / n or more, n k fresh tests all fail with chance 2^-k at most. -/
theorem all_fail {Dg : Type} [Fintype Dg] [Nonempty Dg] [DecidableEq Dg] (T : Finset Dg) {n : ℕ}
    (hT : Fintype.card Dg ≤ n * #T) (k : ℕ) :
    chance {D : Fin (n * k) → Dg | ∀ i, D i ∉ T} ≤ 1 / 2 ^ k := by
  have h1 : #Tᶜ + #T = Fintype.card Dg := card_compl_add_card T
  have h2 : 2 * #Tᶜ ^ n ≤ Fintype.card Dg ^ n := by
    rcases n with _ | n
    · exact absurd hT (by simp)
    have h3 : ∀ m a b : ℕ, a ^ (m + 1) + (m + 1) * b * a ^ m ≤ (a + b) ^ (m + 1) := fun m a b => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ (a + b)]
        refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
        ring_nf; omega
    refine le_trans ?_ (h1 ▸ h3 n _ _)
    rw [two_mul, pow_succ']
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have h4 : ({D | D ∈ {D : Fin (n * k) → Dg | ∀ i, D i ∉ T}} : Finset _) = Fintype.piFinset fun _ => Tᶜ := by
    ext D; simp
  rw [chance_eq_card, h4, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  have := Nat.pow_le_pow_left h2 k
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm] at this
  exact_mod_cast this
end Chain
