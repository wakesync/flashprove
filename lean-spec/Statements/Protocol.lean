-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Iop
import Statements.Requests
import Statements.Schedule
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Points of the code.** Point $i$ of the code is $3^{\lfloor i / 2^{32} \rfloor} \omega^{j}$, where $\omega = 3^{2^{96} - 9}$ has order $2^{32}$, and $j$ has the lowest $32$ bits of $i$ in reverse order. -/
def codePoint (i : ℕ) : Scalar :=
  3 ^ (i / 2 ^ 32) * (3 ^ (2 ^ 96 - 9)) ^
    ∑ b ∈ Finset.range 32, if i.testBit b then 2 ^ (31 - b) else 0

end Statements
