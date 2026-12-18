-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf1616K128K.Read
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Bf1616K128K.attached : Statements.attachFiles spec [] = some ⟨spec, contents, []⟩ := Consts.Digest.attached rfl whole (by quick)
theorem Sets.Bf1616K128K.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "917d22ec55e0660b944cd4e5336de0dac044a53b5921750e0015def8523ef36e" := by rw [digest_short]; exact of_decide_eq_true (by quick)
