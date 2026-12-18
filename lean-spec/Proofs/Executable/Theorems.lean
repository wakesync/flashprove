-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Executable.Lemmas
import Proofs.Goals.Executable

open Statements Proofs.Picked

theorem Proved.programChecksDescription : delta% Statements.Goal.programChecksDescription := by
  refine fun raw version => ⟨fun stored => ?_, fun e _ _ _ _ _ _ _ _ _ => by rw [e]; exact KL.Klv.verdicts_none ..⟩
  obtain ⟨S, read, formed⟩ := setup_of_stored (Option.get_mem stored)
  exact ⟨fun covered => ⟨single S (Option.get_mem (covered S read)) formed, rfl, read⟩, fun V p read => stored_takes V p read stored⟩

theorem Proved.executableVerifier_eq_leanVerifier : delta% Statements.Goal.executableVerifier_eq_leanVerifier := by
  rintro log d ⟨raw, stored, files, i, read⟩
  obtain ⟨kept, e⟩ := Option.isSome_iff_exists.1 stored
  rw [executableVerifier, KL.Entry.verifyFile, e, Option.bind_some]
  exact (stored_eq files i read d e raw.statement log d.proof.batch).1.trans (if_pos (own_fits e))
