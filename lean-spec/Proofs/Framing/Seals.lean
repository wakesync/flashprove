-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.Named

/-! Checked files with a framing are the implementation's sealed files. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Witnesses Proofs.Batch Proofs.Serves
open Proofs.Plans (tapesOf)
open Top (tapeOf)
open KL.Klv (linkBound)
open KL.Cards.Rooms (sideUnder renewalsUnder)
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files} (f : DomainSeparators)

def noFraming : DomainSeparators := ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩

variable (files) in
def roomSeal : files.rooms.Seal := ⟨f.label, f.label', f.proofLabel, f.proofLabel', fun i => f.batchLabel i, fun i => f.specDigest i, fun i => f.indexLabel i, f.commitIndexLabels⟩
variable (files) in
abbrev setSeal : KL.Final.Seal := (roomSeal files f).at 0

theorem names_describe (F : KL.Final.PublicFiles) (b : KL.Final.Seal) (y) :
    (F.names b).describe y = b.batch ++ (F.kernel.describe y).drop F.schedules.describe.length := by
  obtain ⟨F, _, _ | _⟩ := F
  · exact ((congrArg (b.batch ++ ·) (List.drop_length (l := F.schedules.describe))).trans (List.append_nil _)).symm
  · exact (congrArg (b.batch ++ ·) (List.drop_left (l₁ := F.schedules.describe))).symm

section seals
open Proofs.Iop
variable (p : files.iop.BatchLayout)

theorem index_framed : (files.iopWith f).index p = some (kernelIndex (files.rooms.setup p.1).kernel (files.placeEquiv p.1 p.2) (f.indexLabel p.1)) :=
  index_reframed f _ (files.index_eq p)

end seals

end Proofs.Framing
