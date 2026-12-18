-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalStarKeyed.lean: statements 4 and 5 under keys for setups beside common roots, each with masters of its own. After KL/FinalOwnStar and KL/FinalRingKeyed. -/
import KL.FinalRingKeyed
import KL.FinalTwinGroup
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
namespace Joint
variable (J : Joint)
abbrev taggedWheel : Wheel := { J.wheel with Mode i := (J.setup i).Places × Tag }
abbrev keyedInterface : Interface := ((keyedTurns Unit).all fun i => Option (J.setup i).Places).also J.Files
/-- Each setup makes its index at the start, and adds its openings to the files of its batches. -/
def adding : Recast J.taggedWheel.interface J.interface.Mode J.interface.Published J.keyedInterface.BatchFile := (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.setup i).adding.withLinks _) Beside.keyedPart).also _
variable {J}
namespace Holding
variable (x : J.Holding)
def labels : Labels J.interface.Mode (Option ℕ) := { Member.classes with label m := ((J.setup m.1).kernel.scores (x.staff m.1).firstClass (x.own m.1).1).label m.2 }
end Holding
namespace Keyed
open Final.Proof
variable (formed : ∀ i, (J.setup i).Formed) (renews : J.Renews) (x : J.Holding)
abbrev plain [Lifetime] : Limits J.interface.Mode := .all (fun i move requests => move.elim (requests = []) ((J.provider i).tables.admits · requests)) Lifetime.turns (2 ^ 64) (2 ^ 64)
abbrev tags [Lifetime] (q : ℕ) : Limits J.taggedWheel.interface.Mode := .all (fun i move requests => move.elim (requests = []) ((J.provider i).tables.admits ·.1 requests)) Lifetime.turns q (2 ^ 64)
theorem graded [Lifetime] : ∀ m l, J.limits.admits m l → (plain (J := J)).admits m (l.map (x.labels.tag m))
  | ⟨_, none⟩, _, y => List.map_eq_nil_iff.2 y
  | ⟨i, some _⟩, _, y => ((x.staff i).admits ..).2 (classes _ _ _ (fun _ => 0) _ y)
end Keyed
end Joint
end KL.Final
