-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsPacked.lean: the top statements when requests share slots. Each proof brings its layout, and links or none. -/
import KL.Cards
import KL.BridgePacked
import KL.GuardModes
import KL.KlvPacked
namespace KL.Cards.Packed
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable (T : Papers) (proofs : Run.Proofs) (laid : Bridge.Setup) (once batch : List Named)
def agrees (T : Papers) (laid : Bridge.Setup) (_ : Unit) : Bool := let faults := sharedFaults T laid once batch; dbgTrace ("\n".intercalate (s!"line-up {laid.title}, question {T.terms.question}, marked {T.terms.marked}, pool {T.terms.pool}, heats {T.terms.heats}, {faults.length} faults" :: faults.take 50)) fun _ => faults.isEmpty
abbrev sharedOf := T.packed (pairMeaning T laid)
end KL.Cards.Packed
