-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Oracle
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Client requests.** A _client request_ consists of a prompt $x$ without a score (`request`), an output $y$, and a number, its _nonce_. The verifier doesn't see the nonce, which only lets the provider treat repeated requests differently. -/
structure ClientRequest where
  (prompt output : List Token)
  nonce : ℕ

end Statements
