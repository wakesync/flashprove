-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.InstallationChecks
import Proofs.JointJudge.Carried
import Proofs.Judges.Witnesses
import Proofs.MasterRuns.Matrices
import Proofs.Sites.Room
import Proofs.Sites.Staff
import Proofs.Surface.Digests

open scoped Proofs.Conditions

/-! Installations have secrets: one master matrix for equal weights, and a site's weights for a judge. -/

noncomputable section
open scoped Classical
open Statements

