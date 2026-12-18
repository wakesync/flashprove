-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedKitsRoutine.lean: statements 4 and 5 for kits under keys where each model has its own routines to fill the tables. -/
import KL.FinalKeyedKits
import KL.FinalOwnKitsRoutine
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Beside}
namespace Routines
variable {x : J.Secrets} (routines : Routines x)
def taggedParts (kit) : type_of% (Beside.taggedParts (fun kit => (J.member kit).ownTables) kit) := let own := (J.site kit).provider.toStaff
  ((routines kit).tagged.best.node own.links own.someTagged (x kit) (2 ^ 26) (J.site kit).budget).parts
end Routines
end KL.Final.Beside
