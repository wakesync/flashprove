-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest8KClassifier.Inputs
import Sets.Fastest8KClassifier.Texts
import Sets.Fastest.Keys
import Consts.Roomed
open KL Readable Consts
set_option Elab.async false
set_option maxRecDepth 100000
namespace Sets.Fastest8KClassifier
theorem counts (i : Fin count) : (inputs i).Counts (Z i) (_root_.Fastest.ending.at (Consts.flat (terms i) (slots i) (spans i)) (terms i).toManner) 512 ∧
    (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by fin_cases i <;> exact ⟨by kern, by kern⟩
theorem sided (i : Fin count) : (inputs i).Sided true 25600 4 (_root_.Fastest.ending.at Ends.oneSlot (terms i).toManner) := by fin_cases i <;> kern
end Sets.Fastest8KClassifier
