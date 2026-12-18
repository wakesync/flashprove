-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import KL.MenuTurnsSome
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Proofs.Earlier.Judges
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

def Goal.judgeWitnessesExist : Prop :=
  ∀ (J : Judge)
    (proverSetup : JudgeProverSetup J),
    Nonempty (J.iop.Secrets × J.iop.BatchLayout) ∧
    (∃ proverSetup' : JudgeProverSetup J,
      proverSetup'.description = proverSetup.description ∧
        ∀ secrets, proverSetup'.HaveWitnesses secrets) ∧
    2 ^ 13 ≤ batchesPerCopy J.contents.schedules proverSetup.description ∧
    ∀ text : List Token, 2 ≤ text.length → J.Takes text →
      let r := J.requestFor text
      J.iop.WellFormed (20 :: r.prompt) r.output

end Statements
