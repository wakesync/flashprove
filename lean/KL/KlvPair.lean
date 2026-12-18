-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvPair.lean: the closing statement for each line-up with its safeguard. No premise is left. -/
import KL.KlvTop
import KL.BridgeKlv
namespace KL.Klv
open KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

variable (T : Papers) (round total : ℚ≥0) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named)
/-- The schedules' rules are those of the line-up. -/
def pairCheck (_ : Unit) : Bool := let faults := pairFaults T laid once batch; dbgTrace ("\n".intercalate (s!"line-up {laid.title}, question {T.terms.question}, marked {T.terms.marked}, pool {T.terms.pool}, heats {T.terms.heats}, {faults.length} faults" :: faults.take 50)) fun _ => faults.isEmpty
abbrev pairOf := T.guarded (pairMeaning T laid)
end KL.Klv
