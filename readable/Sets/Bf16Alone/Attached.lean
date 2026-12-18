-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16Alone.Read
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Bf16Alone.attached : Statements.attachFiles spec [] = some ⟨spec, contents, []⟩ := Consts.Digest.attached rfl whole (by quick)
theorem Sets.Bf16Alone.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "7cbd7356120fb2f0ba084c94f7b27d1775df999f51bffe8e58f84b406ed6b293" := by rw [digest_short]; exact of_decide_eq_true (by quick)
