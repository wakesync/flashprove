-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.FastestQuiet.Read
import Sets.Fastest.Digest.Top
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.FastestQuiet.attached : Statements.attachFiles spec [file _root_.Fastest.Digest.fields] = some ⟨spec, contents, []⟩ := Consts.Digest.attached _root_.Fastest.Digest.read.1 whole (by quick)
theorem Sets.FastestQuiet.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "6d443c47035ac7749ab1606dc8c5396d29cf440aa8b21ebd4a3c7d0eb032444f" := by rw [digest_short]; exact of_decide_eq_true (by quick)
