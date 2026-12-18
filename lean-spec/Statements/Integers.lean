-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Requests
import KL.Ints
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Named tensors.** _Named tensors_ $W$ give an integer _weight_ $W_i(k)[\ell]$ for each layer $i$, name $k$ and list of indices $\ell$. Weights that belong to no single layer are in $W_0$. -/
abbrev Tensors : Type :=
  (layer : ℕ) → (name : String) → (index : List ℕ) → ℤ

end Statements
