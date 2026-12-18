-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.ModelSpecClaims
import Proofs.Long.Outputs
import Proofs.Texts.Claims

/-! What the program's reading says of the text of a description. -/

open scoped Classical
open Statements Proofs.Texts

theorem Proved.programValidatesModelSpec : delta% Statements.Goal.programValidatesModelSpec := by
  intro files i raw read
  refine ⟨fun x m => ?_, ?_⟩
  · have r := read.1; rw [Option.mem_def.1 m] at r
    have k := KL.Final.Proof.keyedText r
    rw [show fingerprint x.toUTF8.toList = KL.Says.digest _ from congrFun Proofs.Surface.fingerprint_eq _]
    exact k.2.2.1.trans (by rw [← k.1])
  have r := read.1.stated
  rw [show (files.variant i).further = files.settings i from rfl] at r; split_ifs at r with y
  · rw [r]; exact fun _ k => (nomatch k)
  obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1
  obtain ⟨m, own, -⟩ := KL.Entry.further_some (r.2.symm.trans e)
  rw [e]
  exact fun _ k => by cases k; rw [own]; rfl
