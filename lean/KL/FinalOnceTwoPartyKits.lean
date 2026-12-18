-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceTwoPartyKits.lean: KL/FinalTwoPartyKits under keys for batches and for the one-time files. -/
import KL.OnceReported
import KL.FinalOnceSealed
import KL.FinalOnceKits
import KL.FinalTwinOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Cards KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference
open scoped ENNReal Classical
namespace TwoParty.Once
open TwoParty.Proof
section
open _root_.KL.Final.Ring _root_.KL.Final.Ring.Once _root_.KL.Final.Ring.Keyed _root_.KL.Final.Ring.Proof
theorem besidesStill {R : Ring} (x : R.circle.Secrets) (provers more) : (taggedBesides x provers more).Still := OwnSlot.stillAll (I := Ride.Linked Unit ℕ) fun i => show (((provers i).node (R.site i).budget).service (x.own i)).Still from OwnSlot.still _ _ _ _
end
end TwoParty.Once
end KL.Final
