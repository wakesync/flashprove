-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ways of a scan serve the descent. -/
import Direct.ScanWays
import Direct.Floor
namespace Readable.Scan
instance [Outline] [Menu.Hybrid.Bounds] [Direct.Setting] : Fact (Direct.KeepsValue Menu.Hybrid.scanWays.V) := ⟨fun _ => keeps_scanWays⟩
end Readable.Scan
