-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Read
import Sets.Hidden8K.Data
/- The weights' layout, its normal form and its demands. -/
run_cmd Lean.Elab.Command.liftCoreM (Consts.siteData `Hidden8 Hidden8.P Hidden8.D "Sets/Hidden8K/places.txt" 4194304 [])
namespace Hidden8
noncomputable def site : KL.Lots.Site := ⟨268435455, 3151, 3144, 33554432, 4194304, last, items, lit, marks_, estates_, region, page, lots_, bodyZeros ++ [endsZero], bodyWithins ++ [endsWithin], runs, needs⟩
noncomputable def demands : List KL.Lots.Demand := jobs.map (·.1)
end Hidden8
