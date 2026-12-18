-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Oracle
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def number_old (bytes : Bytes) : ℕ :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

theorem number_eq_old : @number = @number_old := by
  unfold number number_old; simp only [Standard.ofDigits_eq, List.foldr_map, List.foldr_reverse, Nat.add_comm]

/-- The probability of an event, as a plain function. -/
def eventProbability {α : Type} (distribution : PMF α) (event : Set α) : ℝ≥0∞ := distribution.toOuterMeasure event

end Statements
