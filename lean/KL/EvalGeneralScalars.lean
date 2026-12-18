-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalGeneralScalars.lean: exp and sigmoid of int_general. -/
import KL.EvalBits
import KL.EvalTables

namespace KL.Eval.General

/-! **The decaying exponential exp.** The value $\mathtt{exp}(x)$ is the product of the values at $x$ (`curveAt`) of the exponential curve (`expCurve`) under the coarse and the fine output form (`expCoarse`, `expFine`). -/
def exp (x : ℤ) : ℤ :=
  curveAt expCurve expCoarse x * curveAt expCurve expFine x

/-! **The function sigmoid.** The value $\mathtt{sigmoid}(x)$ is the value at $x$ (`curveAt`) of the sigmoid curve (`sigmoidCurve`) under the sigmoid output form (`sigmoidOutput`). -/
def sigmoid (x : ℤ) : ℤ := curveAt sigmoidCurve sigmoidOutput x

end KL.Eval.General
