-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Earlier.VerifierDescription

/-! Tables that are witnesses for all secrets. -/

namespace Statements

abbrev Tables.AllWitnesses {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (T : Tables files) (plans : Fin (files.last + 1) → KL.Klv.Scrolls)
    (batches : files.iop.Secrets → files.iop.BatchLayout → List (List Token × List Token) → Prop :=
      fun _ p texts => files.iop.Admitted p (withoutScores texts)) : Prop :=
  ∀ secrets, T.AreWitnesses plans secrets (batches secrets)

theorem ProverSetup.allWitnesses {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} (plans : ProverSetup files) : plans.tables.AllWitnesses plans.description :=
  fun s => plans.areWitnesses s trivial

end Statements
