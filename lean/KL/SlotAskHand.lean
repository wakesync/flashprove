-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SlotAskHand.lean: the service hands each client the report of its own slot with the batch, and answers bit checks too. After KL/KeyedSlotHand and KL/LaterGives. -/
import KL.SlotAsk
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference
variable {Mode P F Report : Type}
/-- Services with links, whose bit checks give files and reports by slot. -/
abbrev bitChecked (Mode P F Report : Type) : Interface := ⟨Mode, P, F, Option (ℕ × Option Bytes), Unit, ProofFiles × List Bytes × List Report⟩
end FlashProve.Compiler
