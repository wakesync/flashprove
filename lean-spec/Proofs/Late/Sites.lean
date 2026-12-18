-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Lifts
import Proofs.JointSource.Slots
import Proofs.Sites.Main

open scoped Proofs.Conditions

/-! Sites with shared commitments, under late corruptions. The further error fits in the implementation's rounding. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open Statements Proofs.Sites

section
open Proofs.Joint Proofs.Bits FlashProve.Compiler
variable {Mode M Mode' A B B' : Type} (τ : Turns Mode M) {X : Adds Mode' B M B'} (read : B' → A × (Mode → Keyed.Setups)) {a} (fine : Fine X a) {sim : KL.Final.TurnSimulator Mode' B}
include fine

theorem _root_.Proofs.Joint.Fine.leaves : X.Leaves openingAt fun _ => none :=
  ⟨fun k m f => ⟨KL.Final.Bits.Proof.fewer (fine.blind k m f), by simpa using Bits.always_any _⟩, by rw [fine.plain.part]; rintro (_ | _ | _) _ <;> rfl⟩

/-- The simulator of Joint.hides opens slot by slot if the implementation's does. -/
theorem _root_.Proofs.Joint.simulator_slots (k : KL.Final.BySlot sim) : PageSlots (simulator τ X read sim) :=
  slots_turnWrapped (wrapper τ read) ⟨unseat (Bits.Sealed.graded (I := keyedFace M B') ((unseat k).recast fine.leaves) Prover.classes)⟩ (·.1) (fun m c => (τ.slots m).map fun _ => c)
    (fun f y m => (Bits.turn_blind f y m).2) (fun _ _ _ _ => by simp [openingAt, Prover.pageEvidence, Function.comp_def]) fun m _ _ => by cases τ.slots m <;> rfl

/-- Likewise for files that are shown later. -/
theorem _root_.Proofs.Joint.simulator_usual {tell} {tell' : M → Unit → List Bool → Option (List Bool × List ℕ)} (both : KL.Final.LateSlots sim tell) (told : ∀ k m, tell (X.mode k m) = tell' m)
    (slots : ∀ m c, tell' (τ.mode m) () c = (τ.slots m).map fun _ => (c, List.range c.length)) : UsualBits (simulator τ X read sim) := by
  obtain ⟨O, g, k, f⟩ := both
  refine OpensBits.turnWrapped (wrapper τ read) (.intro (KL.Final.Afterwards.graded_good (I := keyedFace M B') (g.recast (R := X) fine.blind told))
    (Bits.Sealed.graded (I := keyedFace M B') ((unseat k).recast fine.leaves) Prover.classes) ?_) (fun _ => ()) (fun _ => id) (·.1) (fun m c => (τ.slots m).map fun _ => c) Bits.turn_blind (fun m _ c _ => ?_)
    (fun _ _ _ _ => by simp [openingAt, Prover.pageEvidence, Function.comp_def]) fun m _ _ => by cases τ.slots m <;> rfl
  · exact Later.Fits.recast (k := unseat k) f (same := told) (leaves := fine.leaves) (blank := rfl)
  · simp only [told_parts, List.map_id]
    exact Prod.ext rfl (by simp [slots])
end

theorem joint_splits {n} {P : Fin n → HolographicProtocol} (H : ∀ i, HonestProvers (P i)) (secrets : ∀ i, (P i).Secrets)
    {admits : ∀ i, (P i).BatchLayout → List ClientRequest → Prop} (few : ∀ i p l, admits i p l → l.length ≤ 2 ^ 32) :
    Splits (fun turn : Batch (jointInterface P).Mode => (H turn.mode.1).renewingLeak (secrets _) ⟨turn.mode.2, turn.members⟩)
      (jointLimits admits 0).admits (fun _ => id) id :=
  Splits.sigma fun i => renewing_splits (H i) (secrets i) (few i)

theorem few_fitting {files : ParsedVerifierDescription} {plans : PartialProverDescription files} {H : HonestProvers files.iop} {secrets w p l} (a : plans.Fits secrets p (H.scored w l)) :
    l.length ≤ 2 ^ 32 := by simpa [HonestProvers.scored] using few_requests (plans.admitted _ _ _ a).1

theorem sites_split (J : CoServices) (secrets) : Splits (J.leak secrets) (J.limits secrets 0).admits (fun _ => id) id :=
  joint_splits (J.provers secrets 0) secrets.own fun _ _ _ => few_fitting

end Proofs.Late
