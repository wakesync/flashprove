-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Inputs
import Sets.Hidden8K.Site
import Sets.Hidden8K.Texts
import Consts.ClassRoomed
open KL Readable Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Hidden8K
noncomputable def kind (i : Fin count) : Menu.Class × String := (inputs i).menu.getD (_root_.Hidden8.onceClass, "")
theorem counts (i : Fin count) : (inputs i).ClassCounts (kind i).1 (Z i) ∧
    (Dsl.atKey parameters (key i)).fields.lookup "commitment" = (Dsl.atKey parameters (key 0)).fields.lookup "commitment" := by fin_cases i <;> exact ⟨by kern, by kern⟩
theorem kinds (i : Fin count) : let C := (kind i).1; let l := (kind 0).2; (inputs i).menu = some (C, l) ∧ C.once = _root_.Hidden8.onceClass ∧ C.depth l = _root_.Hidden8.P ∧ C.once.depth l = _root_.Hidden8.P ∧
    @guardLaid (_root_.Hidden8.onceClass.outline Menu.allChannels) = @guardLaid (C.outline Menu.allChannels) := by
  fin_cases i <;> exact ⟨by kern, by kern, by kern, by kern, by kern⟩
theorem weights : _root_.Hidden8.filed.all (·.1.n.kind = .weight) := by kern
end Sets.Hidden8K
