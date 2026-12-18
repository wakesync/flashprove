-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Soft.lean: a head's weights and output under settings (functions/ints/FUNCTION.md). -/
import KL.Ints
import KL.Cells
namespace KL.Ten
open Finset Spec Ints
deriving instance Inhabited for Curve
/-- Scores lie within the bound. The plane mask of over is set for later keys. Cells stand in for the curve, and their gap has far planes.
The output has so many bits, or 16 for 0. -/
structure Soft where
  exp : Curve
  (coarse fine : Form)
  shift : ℕ
  (bound ceiling : ℤ)
  (top far mask m rest : ℕ)
  cells : Option Cells := none
  bits : ℕ := 0
  down : Bool := false
deriving Inhabited
namespace Soft
variable (A : Soft)
def power (gap : ℤ) : ℤ := A.exp.value A.coarse gap * A.exp.value A.fine gap
def step (gap : ℤ) : ℤ := A.cells.elim (A.exp.value A.coarse gap) (·.step gap)
def factor (gap : ℤ) : ℤ := A.cells.elim (A.exp.value A.fine gap) (·.factor gap)
def weight (gap : ℤ) : ℤ := A.step gap * A.factor gap
/-- The divisor is rounded to the nearest, or down. -/
def near : ℤ := if A.down then 0 else 1
def attend (scale : ℤ) (score value : ℕ → ℤ) (t : ℕ) : ℤ :=
  let P r := A.weight (largest score t - score r)
  let total := ∑ r ∈ range (t + 1), P r
  round ((2 * scale + A.near * total) / (2 * total) * ∑ r ∈ range (t + 1), P r * value r) A.shift
end Soft
end KL.Ten
