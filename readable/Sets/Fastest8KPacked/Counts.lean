-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest8KPacked.Inputs
import Sets.Fastest8KPacked.Texts
import Sets.Fastest.Keys
import Consts.Roomed
open KL Readable Consts
set_option Elab.async false
set_option maxRecDepth 100000
namespace Sets.Fastest8KPacked
theorem counts (i : Fin count) : (inputs i).Counts (Z i) (_root_.Fastest.ending.at (Room.Ran.batchAt (Z i)) (terms i).toManner) 256 ∧
    (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by fin_cases i <;> exact ⟨by kern, by kern⟩
end Sets.Fastest8KPacked
