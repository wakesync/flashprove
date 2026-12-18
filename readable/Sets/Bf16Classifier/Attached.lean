-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16Classifier.Read
import Consts.Digest.Attached
open Consts.Digest
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem Sets.Bf16Classifier.attached : Statements.attachFiles spec [] = some ⟨spec, contents, []⟩ := Consts.Digest.attached rfl whole (by quick)
theorem Sets.Bf16Classifier.digest : KL.Dsl.fileDigest ("spec 3 whole\n" ++ A) = "f0d217d98ef6fb57ab8880ea65450cc1b0daa98f0f6b341ff9afd3ba3af56ec8" := by rw [digest_short]; exact of_decide_eq_true (by quick)
