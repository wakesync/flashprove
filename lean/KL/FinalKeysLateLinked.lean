-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysLateLinked.lean: definitions and steps under 4 and 5 of KL/FinalKeysLinked when each safeguard is committed at the first batch of its kit, and linked at once if links were made before. -/
import KL.FinalKeysLinked
import KL.KeysLateLinked
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference
theorem KL.Band.lateLinked {p} [Big p] {B : Band p} {R : B.Links} {admits budget x limits e} {told : VerifiableInference.Batch (Option (B.shade admits).Mode) → _}
    (k : ((R.keys admits fun k => (B.C k).real).service budget x).world.SimulatedBy ((R.keys admits fun k => (B.C k).shade).simulator budget) (fun b => PMF.pure (told b)) limits e) :
    ((R.keys admits fun k => (B.C k).real).lateService budget x).world.SimulatedBy ((R.keys admits fun k => (B.C k).shade).lateSimulator budget) (fun b => PMF.pure (told b)) limits e := by
  have e : @Keys.Held.seen _ _ (B.real admits) = @Keys.Held.seen _ _ (B.shade admits) := funext₂ fun σ y => by obtain ⟨_ | _, _ | _ | _, _⟩ := y <;> rfl
  have w c a : Keys.heldWorld (K := B.real admits) c a = Keys.heldWorld (K := B.shade admits) c a := by unfold Keys.heldWorld; rw [e]; rfl
  exact Keys.lateLinked_simulated _ budget x (w .. ▸ Keys.simulated_lateLinked (R.keys admits fun k => (B.C k).shade) budget (s := (R.keys admits fun k => (B.C k).real).service budget x) k :)
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Keeper
/-- The start posts the weights' files alone. A batch shows the first files of its safeguard, a renewal the files of the safeguards that are there. -/
abbrev lateLinkedAsRun : Interface := (keeper.band.real fun _ _ _ => True).lateLinked
instance : Inhabited keeper.lateLinkedAsRun.Package := ⟨none⟩
end Keeper
end KL.Final.Sets
