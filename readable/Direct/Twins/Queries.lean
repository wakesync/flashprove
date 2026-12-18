-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of a page. -/
import Prover.Queries
import Direct.Twins.Index
import Direct.TensorTwin
import Direct.Twins.QueriesClose
noncomputable section
namespace Readable.Direct
@[den] theorem den_lateFactors [Setting] {ω} : den ω lateFactors (pure none) := by
  intro ω' _ s st a s' k _ _ means run go
  cases run; exact go _ le_rfl _ _ (means.plain.1 ▸ .none) means
twin_page Protocol.Queries
end Readable.Direct
