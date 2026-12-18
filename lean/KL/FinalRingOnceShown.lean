-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingOnceShown.lean: kits under roots and all keys, where a client's files are shown later. -/
import KL.FinalRingOnce
import KL.FinalOnceShown
import KL.AheadLater
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
variable {J : Ring}
def openingUnderTags (t : J.Tags) (standIn : J.circle.Secrets) (more) : Opening (programAt t standIn more).simulator Unit Bool := Later.begun (Later.sites ((fleetAt t).sites standIn.own)) _
/-- The simulator of statement 5, which makes a client's file when it is shown. -/
def onceOpening (standIn : J.circle.Secrets) : Opening (onceSimulator standIn) J.circle.interface.Mode (Option ℕ) :=
  Afterwards.named (I := J.onceInterfaceAsRun) (Afterwards.graded (Later.recast (Later.ahead (I := J.taggedFace) fun _ => Later.kept (openingUnderTags _ standIn _)) J.addingOnce))
def Once.goodAt (t : J.Tags) (standIn : J.circle.Secrets) (more) : Later.Good (openingUnderTags t standIn more) fun m _ c => m.2.map fun _ => (c, List.range c.length) :=
  .begun (Afterwards.fleet (fleetAt t) standIn.own fun i : Fin J.n => Afterwards.slots (J.staff i))
theorem Once.blind (formed : J.FormedOnce) (made : J.Made) : Final.Keyed.Proof.Blind (stamping made) := fun _ m => (Final.Once.Proof.blindStamped (Final.Keyed.Proof.blindRoomsUnder (formed.1 m.1).1 _) _).withLinks _ _ m.2
set_option maxHeartbeats 1000000 in
def Once.later (formed : J.FormedOnce) (standIn : J.circle.Secrets) : Later.Good (onceOpening standIn) fun _ m c => (m, Afterwards.joined m.2 c) :=
  Afterwards.named_good (I := J.onceInterfaceAsRun) (Afterwards.graded_good ((Later.Good.ahead (I := J.taggedFace) (join := fun m _ c => m.2.map fun _ => (c, List.range c.length)) fun _ => (Once.goodAt _ standIn _).kept).recast (R := J.addingOnce)
    (Final.Once.Proof.blindBehind (R := stamping) (Once.blind formed)) (join' := fun m _ c => m.2.map fun _ => (c, List.range c.length)) fun | _, ⟨_, none⟩ | _, ⟨_, some _⟩ => rfl))
end KL.Final.Ring
