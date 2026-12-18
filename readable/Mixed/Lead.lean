-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The lead of a late claim that has the ways of a scan. -/
import Mixed.Ways
import Floats.LateClaim
noncomputable section
namespace Readable.Direct
variable [M : Mixed]
def Mixed.first : First := ⟨modify ({ · with ways := Mod.Mixed.scanWays.V }), Mod.leads_ways Mod.keeps_scanWays⟩
theorem den_scanLead [Setting] {ω : World} : den ω (Lead.plain (modify ({ · with ways := Readable.Mixed.scanWays })) : Lead) Mixed.first.lead :=
  den_first fun q n => letI := lateAt q n; by unfold Mixed.first; dsimp only; show Mod.den _ _ _; twinM
end Readable.Direct
