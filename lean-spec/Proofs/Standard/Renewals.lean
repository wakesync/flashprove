-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Renewals
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def ChosenProofBound.Allows_old {Mode : Type} (budget : ChosenProofBound)
    (turns : List Turn) : Option Mode → Prop
  | none => turns.count .renewal < budget.links
  | some _ => (turns.reverse.takeWhile (· ≠ .renewal)).count .batch <
      budget.batches

theorem ChosenProofBound.Allows_eq_old : @ChosenProofBound.Allows = @ChosenProofBound.Allows_old := by
  funext _ _ _ m; cases m <;> simp only [ChosenProofBound.Allows, ChosenProofBound.Allows_old, List.rtakeWhile, List.count_reverse]

end Statements
