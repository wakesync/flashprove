-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperMambaSizes.lean: the sizes of a Mamba block's numbers. -/
import KL.SuperBounds
import KL.SuperSilu
import KL.SuperFillWalk
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries
open Nemotron.Axis
open MambaRules (heads channels states Extra)

theorem squares_nonneg {n} (x : ℕ → ℤ) : 0 ≤ ∑ c ∈ range n, x c * x c := sum_nonneg fun _ _ => mul_self_nonneg _
namespace Gate
variable {G : ℕ → ℤ} (finer : Bool) (g : ℕ → ℕ → ℤ)
theorem unit_le : 0 ≤ unit finer ∧ unit finer ≤ 2 ^ 63 := by cases finer <;> decide
end Gate

namespace Mamba
variable (finer : Bool) (w : Layer) (ρ : ℕ → Row) (t g h c : ℕ)
abbrev squares (s : ℕ) : ℤ := (if s = 0 then 16 else 1) * ∑ k ∈ range 128, long w ρ t g s k * long w ρ t g s k
end Mamba
end KL.Super
