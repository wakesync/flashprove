-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.Expand

namespace Statements

/-! The text of each name expands, whether or not its circuits pass their check. So no published protocol (`publishedProtocols`) is the one that rejects all proofs. -/
theorem publishedProtocolsExpand (name : Published) :
    name.Expands := by
  with_reducible_and_instances exact @Bridged.publishedProtocolsExpand name

end Statements
