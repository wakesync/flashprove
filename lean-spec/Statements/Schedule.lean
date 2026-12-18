-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.InteractiveProof
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The prime.** Let $q$ be the prime $2^{128} - 9 \cdot 2^{32} + 1$. -/
def modulus : ℕ := 2 ^ 128 - 9 * 2 ^ 32 + 1

/-! **Scalars.** A _scalar_ is an element of $\mathbb{F} = \mathbb{Z}/q\mathbb{Z}$. -/
abbrev Scalar : Type := ZMod modulus

end Statements
