-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgainHeldRoots.lean: KL/FinalAgainHeld under roots. Seals and ties stand at the start; only batches and renewals are held. -/
import KL.FinalAgainHeld
import KL.FinalStarOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- **Kits on common masters, under roots.** -/
theorem Ring.withheldOnce [Lifetime] {J : Ring} (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets} {count}
    (rules : Fin (count + 1) → Ring.Rules x) : ServesWithheld (I := J.onceInterface) (fun c => (rules c).onceUnruled) J.circle.limits (Ring.OnceServed x :) (Ring.onceSimulator standIn) (Circle.leak x :) J.error :=
  Final.Proof.withheld (a := 2 ^ 62) (b := 2 ^ 54) (e := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) (fun _ _ _ => id) Ring.Once.ruled ⟨show 2 ^ 64 + _ ≤ _ by norm_num, by norm_num⟩ fun c => Ring.Once.ruledBy formed (x := x) (rules c) room quiet stands
/-- **Setups under common roots.** -/
theorem withheldUnderRootsOnce [Lifetime] {J : Joint} (formed : J.FormedOnce) (renews : J.Renews) (room : J.HasRoom) (standIn x : J.Holding) {count} (drawn : Fin (count + 1) → J.Holding) (same : ∀ c, (drawn c).leak = x.leak) :
    ServesWithheld (I := J.onceInterface) (fun c => (drawn c).onceUnruled) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view) standIn.onceSimulator x.leak (Lifetime.square / 2 ^ 168) :=
  have back : (Lifetime.square / 2 ^ 168 - (1 / 2 ^ 143 + 1 / 2 ^ 250) + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ Lifetime.square / 2 ^ 168 := by rw [add_assoc]; exact (tsub_add_cancel_of_le (by over_turns)).le
  Final.Proof.withheld (a := 2 ^ 62) (b := 2 ^ 54) (fun _ _ _ => id) back ⟨show 2 ^ 64 + _ ≤ _ by norm_num, by norm_num⟩ fun c =>
    ⟨fun run h view seen finds hash e => ⟨c, Joint.Once.found formed renews (drawn c) run h view seen finds hash e⟩, same c ▸ Joint.Once.hidden formed renews (drawn c) room standIn⟩
end KL.Final
