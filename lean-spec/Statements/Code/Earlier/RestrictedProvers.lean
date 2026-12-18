-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.PartialProving
set_option autoImplicit false
namespace Statements

/-! **Restricted provers.** _Restricted provers_ for an IOP (`HolographicProtocol`) are a set of pairs $(\Phi, \mathsf{Prv})$ of honest provers $\Phi$ (`HonestProvers`) and a provability condition $\mathsf{Prv}$ (`HolographicProtocol.Provability`), and one more such condition, whose batches are _narrow_. -/
structure RestrictedProvers (P : HolographicProtocol) where
  pairs : Set (HonestProvers P × P.Provability)
  Narrow : P.Provability

end Statements
