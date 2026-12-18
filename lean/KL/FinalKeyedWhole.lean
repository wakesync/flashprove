-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedWhole.lean: statement 6 for kits under keys, on first and on renewed copies, for one function or several. After KL/FinalByFunction. -/
import KL.FinalKeyedKitsRoutine
import KL.FinalKeyedSets
import KL.FinalByFunction
import KL.WholeRecast
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
variable (J) in
abbrev KeyedKeys : Type := (∀ kit, (J.sets kit).adding.Known) × J.Keys
end KL.Final.Beside
