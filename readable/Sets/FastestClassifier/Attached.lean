-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.FastestClassifier.Read
import Sets.Fastest.Digest.Top
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.FastestClassifier.attached : Statements.attachFiles spec [file _root_.Fastest.Digest.fields] = some ⟨spec, contents, []⟩ := Consts.Digest.attached _root_.Fastest.Digest.read.1 whole (by quick)
theorem Sets.FastestClassifier.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "babc046fe7f2312961f5703110ff42e7f3570cc5d40eeacb77d8ea308d8bcfaf" := by rw [digest_short]; exact of_decide_eq_true (by quick)
