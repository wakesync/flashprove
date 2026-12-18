-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Fixed
import Statements.Code.FlashProveChecks
set_option autoImplicit false
namespace Statements
variable [intake : KL.Final.Intake]

/-! **The count of errors.** This program counts the errors of a length variant (`KL.Klv.counts`), and adds those of the three index keys. -/
def countErrors (description : flashProveChecker.VerifierDescription)
    (variant : ℕ) : Option CountedErrors :=
  description.parsed.bind fun F =>
    (KL.Klv.counts (F (.ofNat _ variant)).schedules).map
      fun ((round, total), credited, links) =>
        ⟨credited + 65 / 2 ^ 132, max round (1 / 2 ^ 128),
          total + links + 65 / 2 ^ 132⟩

/-! **The count of queries.** This program gives the implementation's bound on the hash queries for a batch if there is one length variant, and $2^{51}$ otherwise. -/
def countQueries (description : flashProveChecker.VerifierDescription) : ℕ :=
  (description.parsed.filter fun _ => description.last = 0).elim (2 ^ 51)
    fun F => KL.Klv.tier (F 0).schedules.pair

end Statements
