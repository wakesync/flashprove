-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.HiddenBf16.Read
import Proofs.Stated.PublishedSample

/-! The class in bf16 has the members of the sample. -/
open Sets.HiddenBf16 KL.Eval in
set_option maxRecDepth 100000 in
theorem Bridged.publishedClassIsTheSample : delta% Statements.Stated.publishedClassIsTheSample := by
  have : IsMember (resolve spec.inner contents) = IsMember Statements.Sample.mixed := by rw [← resolved_eq turns, read_eq]; funext M; cases M <;> kern
  rw [show spec.inner = spec by kern] at this
  exact List.forall_mem_cons.2 ⟨this, List.forall_mem_singleton.2 this⟩
