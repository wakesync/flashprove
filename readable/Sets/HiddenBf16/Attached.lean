-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Read
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.HiddenBf16.attached : Statements.attachFiles spec [] = some ⟨spec, contents, []⟩ := Consts.Digest.attached rfl whole (by quick)
theorem Sets.HiddenBf16.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "1113a054ed96f2c7bc3bcbc34b33120210e2be8654cdc9417aeab37913016a22" := by rw [digest_short]; exact of_decide_eq_true (by quick)
