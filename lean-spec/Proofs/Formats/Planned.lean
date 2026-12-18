-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.MasterService
import Proofs.Earlier.Sites
import Proofs.Formats.FormatTheorems

/-! With a prover description that passes its check, the page's weights are the implementation's. -/

namespace Statements
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} [Proofs.KnownFormats scope] {files : ParsedVerifierDescription scope}

theorem ProverSetup.faithful {own} (plans : ProverSetup files own) : files.Faithful :=
  Proofs.Formats.faithful_of_planned plans.accepted

theorem PartialProverDescription.faithful (plans : PartialProverDescription files) : files.Faithful :=
  Proofs.Formats.faithful_of_planned (.inr plans.accepted)

theorem CoService.faithful (S : CoService) : S.verifierDescription.Faithful := S.proverDescription.faithful

end Statements

scoped[Proofs.Conditions] attribute [instance] Statements.CoService.faithful
