-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedMasters
import Proofs.MasterSound.Check
import Proofs.Picked.Files

/-! The check of picked equality files is the implementation's `comparesAny`. -/

noncomputable section
attribute [local irreducible] KL.Final.Bonded.FormedOnce
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.MasterPicked
open Statements Proofs.MasterSound
open Proofs.Picked
open FlashProve.Compiler (LinkedProtocol compileBitCheckLinked endRule)
variable (h : Hash)

theorem evaluate_run (a) : (checkHashes.run a).evaluate h = a.evaluate h := by
  induction a <;> simp only [checkHashes.run, DeterministicAlgorithm.evaluate, VerifiableInference.DeterministicOracleAlgorithm.evaluate, *]

theorem bonded_formed (G : PickedEquality) : G.record.FormedOnce := by
  obtain ⟨files, E, b, setup, root⟩ := G
  have f : b.root.FormedOnce b.plan.setup.schedules false := by rw [setup, root]; exact E.formed
  unfold KL.Final.Bonded.FormedOnce
  exact ⟨⟨fun | false => byKernel% (f.1.1 false) | true => byKernel% (f.1.1 true), byKernel% f.1.2⟩, byKernel% f.2⟩

/-- What the implementation's check is sent. -/
def sentOf (G : Option PickedEquality) (π : EqualityProof) : Option (KL.Final.BondedOnce false × KL.Bond.Given × KL.Tag × Bytes) :=
  G.map fun G => (⟨G.record, byKernel% (bonded_formed G)⟩, given π)

def protocolOf (G : PickedEquality) : HolographicProtocol := let R := G.record
  G.equality.iop.withSeparators R.plan.frame R.frame R.plan.oneTime R.oneTime (fun _ => R.batch) (fun _ => []) R.plan.onceFrames

theorem pickedCheck_eq (G : Option PickedEquality) (master own π) : (PickedEquality.check G master own π).evaluate h =
    (G.all (fun G => decide (π.strings.Suit (protocolOf G))) && (KL.Final.comparesAnyOnce false master own (sentOf G π)).evaluate h) := by
  obtain _ | G := G
  · exact (decide_eq_decide (p := master = own) (q := master = own)).2 .rfl
  have formed := bonded_formed G
  unfold KL.Final.Bonded.FormedOnce at formed
  let P := protocolOf G
  obtain ⟨files, E, b, setup, root⟩ := G
  simp only [PickedEquality.check, Option.elim, sentOf, Option.map_some, KL.Final.comparesAnyOnce, DeterministicAlgorithm.evaluate_bind,
    DeterministicAlgorithm.evaluate_pure, Src.evaluate_bind, Src.evaluate_pure, evaluate_run, Option.all_some]
  rw [Bool.and_left_comm]
  refine congrArg (_ && ·) ?_
  let S := b.kernel; let frames : Bool → Bytes := fun _ => b.own.indexFrame
  have yes : S.passes := (KL.Final.Proof.bonded b).1.passes
  have same : papers E = b.root.on b.plan.setup.schedules false ∧ meaning E = b.root.meaning b.plan.setup.schedules false := by rw [setup, root]; exact ⟨rfl, rfl⟩
  have e : Iop.reformed E.parameters.weights b.plan.frame b.plan.oneTime (b.plan.onceFrames.map (·.1)) = Before.formatOf S.model 0 (fun _ => True) (fun _ => S.onceData) (frames false) := by
    rw [weights_eq E (meaning E), Iop.reformed_eq, same.2, same.1]
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _ | _⟩, _⟩ := b <;> unfolds
  have e' : Iop.reformed E.parameters.safeguard b.frame b.oneTime (b.plan.onceFrames.map (·.2)) =
      Before.formatOf S.safe S.index.spare (fun _ => True) (S.feed · S.guardData) ((b.plan.onceFrames.map (·.2)).getD b.root.papers.guard.indexFrame) := by
    rw [safeguard_eq E (meaning E), Iop.reformed_eq, same.2, same.1]; unfolds
  have w := (Iop.side_model yes rfl formed.1 (frames := frames) e).enc
  have s := Iop.safeguard_matches yes rfl e' (Iop.near_none formed.2)
  rw [Iop.reformed_encoding] at w s
  have online := batchMatches E (meaning E)
  have online' : P.BatchMatches () { (modes E (meaning E)).batch () with configuration := b.batch } Iop.outcomeOf :=
    { online with noIndex := rfl, configuration := by show _ = b.batch ++ ([] ++ []) ++ []; simp }
  have all := HolographicProtocol.checkEquality_eq (h := h) (P := P) w (.plain s.1 s.2) online' (takes := S.takeOnce frames false) (keys := fun z => (S.onceKey false z, none))
    (z := π.strings.weights.key.src) (files := π.strings) (fun _ => by cases FlashProve.Compiler.Check.at _ _ <;> rfl) rfl master own π.prompt π.output π.openings
  refine all.trans (congrArg (_ && ·) ?_)
  rw [show P.randomString = (papers E).index.pieces from rfl]
  simp only [modes]
  rw [same.2, same.1]
  unfolds

theorem pickedCheck_of {G : Option PickedEquality} {master own π} (yes : (PickedEquality.check G master own π).evaluate h = true) :
    (KL.Final.comparesAnyOnce false master own (sentOf G π)).evaluate h = true :=
  (Bool.and_eq_true_iff.1 ((pickedCheck_eq h G master own π).symm.trans yes)).2

end Proofs.MasterPicked
