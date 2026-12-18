-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf164KClassifier.Inputs
import Sets.Bf164KClassifier.Texts
import Floats.Constant
open KL Readable Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Bf164KClassifier
def turn (i : Fin count) : ℕ := [7, 6, 4].getD i 0
theorem numbered (i) : Room.Numbered (inputs i) (Z i) Floats.frame (turn i) 512 := by
  fin_cases i <;> exact ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by decide⟩, by among, ⟨by kern, by kern, by kern, by kern⟩, by kern⟩
theorem made (i : Fin count) : (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by
  fin_cases i <;> kern
theorem rowed (i) : (inputs i).Rowed Floats.frame (turn i) := by fin_cases i <;> kern
end Sets.Bf164KClassifier
