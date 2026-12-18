-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Serves.Reads
import Proofs.Serves.Renewals
import Proofs.Under.Core

/-! Each batch of the provers of checked plans passes, if outputs and verdicts are the implementation's. -/

noncomputable section
namespace Proofs.Serves
open Statements Proofs.Prover Proofs.Witnesses
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

variable (O : files.OutputsAgree) (V : files.VerdictsAgree)
include O V

/-- Several sets of files, with any first programs and any batches for which the tables are witnesses. -/
theorem pass_of_staff [files.Faithful] {contents} {T : Tables files} {batches staff} (of : OfStaff contents T batches staff)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts)) (alone classes secrets) :
    BatchesPass (T.provers contents alone classes) secrets (batches secrets) ∧
      RenewalsPass (T.provers contents alone classes) secrets (batches secrets) :=
  Under.staff_pass (.own files) O V of admitted alone classes secrets

variable (plans : ProverSetup files) (secrets : files.iop.Secrets)

theorem batchesPass [files.Faithful] : BatchesPass plans.provers secrets (admittedTexts files.iop.Admitted) := by
  rcases plans.accepted with ⟨one, planned⟩ | planned
  · obtain ⟨provider, of, -⟩ := provider_exists O V ⟨secrets.1⟩ plans one planned
    exact (Under.provider_pass (.own files) O V of _ _ secrets).1
  · obtain ⟨staff, of, -⟩ := staff_of_plans O V ⟨secrets.1⟩ plans planned
    exact (pass_of_staff O V of (fun _ _ _ => id) _ _ secrets).1

theorem renewalsPass [files.Faithful] (links : KL.Klv.honestLinks (files.contents 0).schedules (plans.description 0)) :
    RenewalsPass plans.provers secrets (admittedTexts files.iop.Admitted) := by
  rcases plans.accepted with ⟨one, planned⟩ | planned
  · obtain ⟨provider, of, -⟩ := provider_exists O V ⟨secrets.1⟩ plans one planned
    exact (Under.provider_pass (.own files) O V of _ _ secrets).2 links
  · obtain ⟨staff, of, -⟩ := staff_of_plans O V ⟨secrets.1⟩ plans planned
    exact (pass_of_staff O V of (fun _ _ _ => id) _ _ secrets).2

/-- The page's `ServesClients` and `ServesBits` follow from the implementation's completeness of a batch, at any limits. -/
theorem serves [files.Faithful] (batches queries bitChecks) : let H := plans.provers; let limits : Limits _ := ⟨files.iop.Admitted, batches, queries, bitChecks⟩
    HoldsInEveryRun (H.service secrets) limits (H.ServesClients secrets) ∧ HoldsInEveryRun (H.service secrets) limits (H.ServesOpenings secrets) :=
  service_holds (scored files _) (batchesPass O V plans secrets) fun _ _ => (admitted_scored ..).2

theorem servesTurns [files.Faithful] (links : KL.Klv.honestLinks (files.contents 0).schedules (plans.description 0)) (budget turns) : let H := plans.provers
    HoldsInEveryRun (H.renewingService budget secrets) (H.renewingLimits turns) (H.ServesTurns budget secrets) :=
  renewing_holds (scored files _) (batchesPass O V plans secrets) (renewalsPass O V plans secrets links)
    fun p requests => (admitted_scored _ _ p requests).2

end Proofs.Serves
