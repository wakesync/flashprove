-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Goals.EveryRequest
import Proofs.Goals.ManyProofs
import Proofs.Iop.Many
import Proofs.Long.Verdicts

open scoped Proofs.Conditions

open Proofs.Iop Proofs.Games

theorem Proved.soundWithSmallerError : delta% Statements.Goal.soundWithSmallerError := fun files =>
  ⟨files.extractor, files.safeguardExtractor, fun sets => soundForSets files sets files.full_outputsAgree files.full_verdictsAgree,
    files.commitsBind⟩

