-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16.Read
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Bf16.attached : Statements.attachFiles spec [] = some ⟨spec, contents, []⟩ := Consts.Digest.attached rfl whole (by quick)
theorem Sets.Bf16.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "40d8fc27dbc4c9dcb12f1fd6c818a3406c39fc139adbe8e5683872b1a0d9970e" := by rw [digest_short]; exact of_decide_eq_true (by quick)
