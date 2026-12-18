-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden.Read
import Sets.Hidden.Filed
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Hidden.attached : Statements.attachFiles spec data = some ⟨spec, contents, []⟩ := Consts.Digest.attached filed.1 whole (by quick)
theorem Sets.Hidden.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "27ebf8035bd046ab095ac66c70e8a2fd65fef87e6de89b632df5ac4533b18624" := by rw [digest_short]; exact of_decide_eq_true (by quick)
