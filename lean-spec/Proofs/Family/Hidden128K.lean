-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Marks
import Sets.Hidden128K.Root
import Proofs.Family.Classed

set_option maxRecDepth 100000 in
noncomputable def Sets.Hidden128K.entrant : Readable.Entrant := family.entrant (setup 0) (switches _) 2 marked ⟨(kinds 0).2.1 ▸ shaped.imp fun _ h => ⟨h.1, by rw [h.2]; rfl⟩, by kern⟩ hasName.1 fun _ => roots _
