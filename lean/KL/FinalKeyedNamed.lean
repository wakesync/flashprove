-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedNamed.lean: statement 3 under a key, where client's check and bit check read any files and seals and compare the batch's name alone. -/
import KL.PathsNamed
import KL.FinalJudge
import KL.FinalKeyed
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.ByName FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal NNRat Classical
namespace Keyed.Proof
variable {J : Type} {f : J → Setup}
/-- Equal first bytes and frames mean equal tests of a client. -/
def Tested (f : J → Setup) : Prop := ∀ i j : Seat f, (f i.1).kernel.describe i.2 = (f j.1).kernel.describe j.2 → (f i.1).kernel.frame = (f j.1).kernel.frame → (f i.1).kernel.guardFrame = (f j.1).kernel.guardFrame →
  ∀ o s x p y, (f i.1).kernel.client i.2 o s x p y → (f j.1).kernel.client j.2 o s x p y
theorem tested (apart : Function.Injective fun m : Seat f => (f m.1).kernel.describe m.2) : Tested f := fun _ _ e _ _ _ _ _ _ _ k => by cases apart e; exact k
end Keyed.Proof
end KL.Final
