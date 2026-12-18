-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.Read
import Sets.Fastest.Digest.Top
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Fastest.attached : Statements.attachFiles spec [file _root_.Fastest.Digest.fields] = some ⟨spec, contents, []⟩ := Consts.Digest.attached _root_.Fastest.Digest.read.1 whole (by quick)
theorem Sets.Fastest.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "f94b188f0db9b382ba74218c1cfa3994e3a059dbeeba21a16ae3c58acd90bee7" := by rw [digest_short]; exact of_decide_eq_true (by quick)
