-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemRoute.lean: sums over the choice of 22 experts. -/
import KL.NemKit
namespace KL.Nemotron.ExpertRules
open Finset Function Spec Axis
open Experts (knots slopes constants sigmoid clamp)
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {x y z : Ex} {t : Cell} {X : ℕ → ℕ → ℤ} {w : ℕ}
theorem line_scale (k : ℤ) (n Y u l) : line n (fun j => k * Y j) u l = k * line n Y u l := by simp only [line, mul_sum, mul_assoc]
end KL.Nemotron.ExpertRules
