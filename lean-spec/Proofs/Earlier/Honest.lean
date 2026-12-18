-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Honest
import Proofs.Earlier.Argument
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The number of replies.** The _number of replies_, or proofs, is the number of batches for which the copies (`Encoding`) suffice, and at most $2^{15}$. -/
def finalReplyCount {P : HolographicProtocol}
    (H : HonestProvers P) : ℕ :=
  min H.onlineRunsPerCopy (2 ^ 15)

end Statements
