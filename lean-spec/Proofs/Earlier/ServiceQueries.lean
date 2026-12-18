-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Services that make few queries.** A service (`Service`) _makes at most $a$ and $b$ queries_ if it makes at most $a$ hash queries at its start, at most $b$ for a batch from any state, and none for an ask. -/
def Service.QueryBound {I : Interface} (Z : Service I) (a b : ℕ) : Prop :=
  Z.start.QueryBound a ∧ ∀ state,
    (∀ mode requests, (Z.batch state mode requests).QueryBound b) ∧
      ∀ batch what, (Z.ask state batch what).QueryBound 0

end Statements
