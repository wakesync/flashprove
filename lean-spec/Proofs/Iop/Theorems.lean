-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.FormatTheorems
import Proofs.Goals.Theorems
import Proofs.Iop.ForMany
import Proofs.Long.Verdicts
import Proofs.Steps.Extractor

open scoped Proofs.Conditions

open Proofs.Iop

open Statements in
theorem Proofs.Iop.soundWithVerdicts {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] (files : ParsedVerifierDescription scope) :
    files.iop.SoundWithBits (FormatExtractor.secret Proofs.Steps.extractor (files.format false)) (FormatExtractor.secret Proofs.Steps.extractor (files.format true)) := by
  rw [(Proofs.Steps.secrets_eq files).1, (Proofs.Steps.secrets_eq files).2]
  exact soundWithBits files files.outputsAgree files.verdictsAgree
