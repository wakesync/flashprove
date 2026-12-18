-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Hidden128K.Read
import Sets.Hidden128K.Filed
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Hidden128K.attached : Statements.attachFiles spec data = some ⟨spec, contents, []⟩ := Consts.Digest.attached filed.1 whole (by quick)
theorem Sets.Hidden128K.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "7ac46a227144f406f60b43a3c6e8b26139f2bd93632008ad18ed14712a22a1ae" := by rw [digest_short]; exact of_decide_eq_true (by quick)
