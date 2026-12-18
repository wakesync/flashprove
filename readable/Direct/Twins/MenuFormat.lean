-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The twins of the pages on the format of a class. -/
import Direct.Twins.MenuSchedule
import Direct.Twins.Format
import Protocol.Hiding.ClassFormat
noncomputable section
namespace Readable.Direct
open Model Menu
instance : Plain KL.Budget.Line := {}
instance : Plain KL.Budget.Cost := {}
instance : Plain KL.Budget.Size := {}
twin_page Protocol.Hiding.Facts
twin_page Protocol.Hiding.IntegerFormat
twin_page Protocol.Hiding.GeneralFormat
twin_page Protocol.Hiding.HybridFormat
twin_page Protocol.Hiding.Far.Format
twin_page Protocol.Hiding.ClassFormat
end Readable.Direct
