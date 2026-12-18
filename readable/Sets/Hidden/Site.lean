-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Read
import Sets.Hidden.Data
/- The weights' layout, its normal form and its demands. -/
run_cmd Lean.Elab.Command.liftCoreM (Consts.siteData `Hidden Hidden.P Hidden.D "Sets/Hidden/places.txt" 3145728 [])
namespace Hidden
noncomputable def site : KL.Lots.Site := ⟨268435455, 3151, 3144, 33554432, 3145728, last, items, lit, marks_, estates_, region, page, lots_, bodyZeros ++ [endsZero], bodyWithins ++ [endsWithin], runs, needs⟩
noncomputable def demands : List KL.Lots.Demand := jobs.map (·.1)
end Hidden
