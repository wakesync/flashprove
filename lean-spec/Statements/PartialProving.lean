-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Provability conditions.** A _provability condition_ says, for secrets and a batch layout, which lists of requests count as _provable_. -/
abbrev HolographicProtocol.Provability (P : HolographicProtocol) : Type :=
  P.Secrets → P.BatchLayout → List ProofRequest → Prop

end Statements
