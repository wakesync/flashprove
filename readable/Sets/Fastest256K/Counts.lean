-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest256K.Inputs
import Sets.Fastest256K.Texts
import Sets.Fastest256K.Keys
import Consts.Roomed
open KL Readable Consts
set_option Elab.async false
set_option maxRecDepth 100000
namespace Sets.Fastest256K
def plan (i : Fin count) := _root_.Fastest256K.keys[i]
theorem counts (i : Fin count) : (inputs i).Counts (Z i) ((_root_.Fastest256K.ending (plan i).2.2.1 (plan i).2.2.2).at (across (terms i) (slots i)) (terms i).toManner) 256 ∧
    (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by fin_cases i <;> exact ⟨by kern, by kern⟩
end Sets.Fastest256K
