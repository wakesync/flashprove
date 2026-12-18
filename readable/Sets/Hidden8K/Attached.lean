-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden8K.Read
import Sets.Hidden8K.Filed
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Hidden8K.attached : Statements.attachFiles spec Hidden.data = some ⟨spec, contents, []⟩ := Consts.Digest.attached filed.1 whole (by quick)
theorem Sets.Hidden8K.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "4cac5d4f5c2d94b7321c6f6d21d4c136a8e260b7d6ef0c7b7f1e729d46144506" := by rw [digest_short]; exact of_decide_eq_true (by quick)
