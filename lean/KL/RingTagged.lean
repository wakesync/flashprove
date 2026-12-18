-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RingTagged.lean: kits under roots where each batch hashes a tag of its index, before the index's openings are added. After KL/FinalOwnRingRoutine. -/
import KL.FinalOwnRingRoutine
import KL.FinalKeyedTagged
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
variable (J : Ring)
/-- All rooms have the form that keys ask. -/
def Formed : Prop := ∀ i, (J.site i).rooms.Formed
abbrev staff (i) : (J.site i).rooms.Staff := ((J.site i).provider.taking (J.tables i)).toStaff
abbrev Tagged (i : Fin J.n) : Type := Σ room, ((J.site i).rooms.setup room).Places × Tag
abbrev taggedFace : Interface := ((Ride.Linked Unit ℕ).all fun i => Option (J.Tagged i)).also J.circle.Files
def taggedFleet : Fleet p128 := { J.fleet with C i := (J.staff i).tagged.best, first i := (J.staff i).someTagged }
abbrev TaggedParts (i) := Star.Parts (J.Tagged i) (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ
variable {J} (x : J.circle.Secrets)
/-- As besides, with tags and before the scores. -/
def taggedBesides (provers : ∀ i, J.TaggedParts i) (more : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) : Service J.taggedFace := let node i := (provers i).node (J.site i).budget
  (Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => (node i).service (x.own i))
    fun i drawn => Kits.outset (node i) (x.own i) ((J.site i).provider.troupe.written J.size (drawn ∘ J.master i))).also fun state => more fun i => (state.1 i).2.2.1
namespace Keyed
open _root_.KL.Final.Joined Ring.Proof
abbrev sites (blank : ∀ i, (J.site i).member.Secrets) := J.taggedFleet.narrowed blank x.own fun i => (J.staff i).tagged.Fits (x.own i)
variable {x} (formed : J.Formed)
theorem nothing {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
theorem tied (k : Tied x) : J.taggedFleet.Tied x.own := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
include formed
theorem ready : J.taggedFleet.Ready := ⟨fun i => ⟨Final.Keyed.Proof.steady (formed i) (J.staff i), (Rooms.Proof.steady (J.staff i)).2⟩, J.owns, (Ring.Proof.ready (J := J)).alike⟩
theorem masters (blank) : (J.taggedFleet.sites blank).masters = J.draw := (Fleet.masters_eq _ (ready formed)).trans (congrArg _ (funext fun _ => congrArg (Kits.master _ <| Stamp.n ·) (Beside.Proof.stamp _ (J.tables _) _)))
end Keyed
end KL.Final.Ring
