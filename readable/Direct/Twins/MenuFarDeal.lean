-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twin of Protocol/Hiding/Far/Deal. -/
import Direct.Twins.MenuKinds
import Direct.Twins.Long
import Protocol.Hiding.Far.Deal
noncomputable section
namespace Readable.Direct
open Model Menu
instance plainDeal : Plain KL.Reach.Deal := {}
twin_page Protocol.Hiding.Far.Deal
end Readable.Direct
