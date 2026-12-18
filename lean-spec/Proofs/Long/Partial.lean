-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Formats.Planned
import Proofs.Keys.Top
import Proofs.Long.Verdicts
import Proofs.Serves.Main

open scoped Proofs.Conditions

/-! Plans with partial sets are the implementation's staff with first programs. -/

namespace Proofs.Long
open Statements Proofs.Prover
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] [Proofs.KnownOutputs scope] [Proofs.KnownVerdicts scope] {files : ParsedVerifierDescription scope} (plans : PartialProverDescription files)

theorem fits_nil (secrets p) : plans.Fits secrets ⟨0, p⟩ [] :=
  plans.total _ _ _ (Bool.eq_false_iff.2 plans.accepted.1.sizes.1) (files.admitted_nil _)

noncomputable def fitting (H : HonestProvers files.iop) (secrets : files.iop.Secrets) (t : ℕ) : Limits (Option files.iop.BatchLayout) :=
  { H.renewingLimits t with admits := fun mode requests => mode.elim (requests = []) (plans.Fits secrets · (H.scored secrets.1 requests)) }

variable {T : Tables files} (witnesses : T.AllWitnesses plans.contents plans.Fits)
include witnesses

theorem partial_serves [files.Faithful] (alone classes secrets budget t) : let H := T.provers plans.contents alone classes
    HoldsInEveryRun (H.renewingService budget secrets) (fitting plans H secrets t) (H.ServesTurns budget secrets) := by
  have O := files.full_outputsAgree; have V := files.full_verdictsAgree
  obtain ⟨staff, of, -⟩ := Witnesses.staff_exists O V ⟨secrets.1⟩ plans.accepted witnesses plans.admitted (fits_nil plans)
    (fun _ => []) (files.placementEquiv (alone default))
  obtain ⟨pass, renewed⟩ := Serves.pass_of_staff O V of plans.admitted alone classes secrets
  exact Serves.renewing_holds (Serves.scored files _) pass renewed fun _ _ => id

end Proofs.Long
