-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Page.PublishedGames
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The steps of one prover.** A numbered step $(j, y)$ is a _step of_ $i$, namely $y$, if $j = i$. Otherwise the value is $\bot$. -/
def stepOf {n : ℕ} {Step : Fin n → Type} (i : Fin n) :
    (Σ j, Step j) → Option (Step i)
  | ⟨j, step⟩ => if same : j = i then some (same ▸ step) else none

end Statements
