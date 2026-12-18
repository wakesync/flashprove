-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedTables.lean: under keys, routines serve as some tables do, and tables give routines. -/
import KL.FinalKeyedBegun
import KL.FinalRingKeyed
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
/-- **Kits under roots**: tied tables give rules. -/
theorem Ring.tables_giveRules {J : Ring} {x : J.circle.Secrets} (tied : Tied x) : Nonempty (Rules x) := let ⟨rules, _⟩ := Proof.ownRules tied; ⟨rules⟩
end KL.Final
