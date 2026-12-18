-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The pages of a class. -/
import Direct.Twins.Fold
import Direct.Twins.Queries
import Prover.Pages
import Protocol.Hiding.Pages
import Protocol.Hiding.PagedQueries
noncomputable section
namespace Readable.Direct
twin_structure OnPages
twin newRegion Region.copy Region.overChunks Region.entryConstraints Region.takeClaims OnPages.toAddresses Region.offsetsByAddress
twin closeAddressed offsetsByAddress
end Readable.Direct
