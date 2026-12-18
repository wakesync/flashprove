-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperSizes.lean: the sizes of what attention and the experts compute. -/
import KL.SuperBounds
import KL.SuperRules
import KL.NemRoute
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries attentionWeights expertWeights
open Nemotron.Axis (d keyHead c)
variable {w : Layer}
namespace Attention
variable {x : ℕ → Row} {t g h j : ℕ} {A : ℤ}
theorem falling_range : 0 ≤ falling A ∧ falling A ≤ 2 ^ 22 ∧ falling 0 = 2 ^ 22 := by
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg ((A - steps.start (steps.piece A)) / 2 ^ 10) (show (2 : ℤ) ^ 7 ≠ 0 by norm_num))
  have l : steps.piece A ≤ 16 := Nat.findGreatest_le _
  have k := (show ∀ p < 128, -127 ≤ -122 + weigh ((within (p : ℕ)).getD · 0) 0 fine ∧ -122 + weigh ((within (p : ℕ)).getD · 0) 0 fine ≤ -51 by decide +kernel) p (by omega)
  have u := (show ∀ i ≤ 16, -2 ^ 15 ≤ coarse.getD i 0 ∧ coarse.getD i 0 ≤ 0 ∧ -1 ≤ lifts.getD i 0 ∧ lifts.getD i 0 ≤ 51 by decide +kernel) _ l
  simp only [falling, hp]
  exact ⟨mul_nonneg_of_nonpos_of_nonpos u.2.1 (by omega), (abs_le.1 (abs_mul_le (A := 2 ^ 15) (B := 2 ^ 7) (abs_le.2 (by omega)) (abs_le.2 (by omega)))).2, by decide +kernel⟩
def best (w : Layer) (x : ℕ → Row) (t g h : ℕ) : ℤ := (range (t + 1)).sup' nonempty_range_add_one (score w x t g h)
end Attention

namespace Experts
variable {x : Row} {E : ℕ} {c : ℕ → ℕ} {finer : Bool}
/-- The picks are those that rank at least as the last of them. -/
def Picks (w : Layer) (x : Row) (last : ℕ) (c : ℕ → ℕ) : Prop :=
  last < 512 ∧ (∀ p < 22, c p < 512) ∧ ∀ E < 512, ∑ p ∈ range 22, (if E = c p then 1 else 0 : ℤ) = if rank w x last ≤ rank w x E then 1 else 0
end Experts
end KL.Super
