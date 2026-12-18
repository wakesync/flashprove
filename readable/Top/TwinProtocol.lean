-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The same-weights protocol of a room. -/
import Top.PublishedTwin
import Statements.Code.Earlier.Twins
namespace Readable
open Statements
/-- **The protocol.** Both matrices are read as weights. -/
noncomputable def ExpandedTwin.protocol {r files} (x : ExpandedTwin r files) (claim : ProtocolClaim) : ExplicitSameWeights :=
  let read := tensorReaders.model claim.spec ∘ tensorsOf (r.setup.laid.headD [])
  { x with iop := x.key.comparison x.labels, model w := read (arrayOf w.1), reference w := read (arrayOf w.1) }
end Readable
