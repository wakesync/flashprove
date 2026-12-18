-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalByFunction.lean: statement 6 for kits on one commitment that may compute several functions, also where the prover tries first programs. -/
import KL.FinalOwnTies
import KL.FinalName
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside} (meant : ℕ → Fin (J.last + 1))
/-- **The relation**: the client's number names a kit, and the output is valid under its function. -/
def relationAs : IndexedRelation J.Weights ClientRequest Unit Unit := ⟨fun weights request _ => Sets.ValidAs J.sets (meant request.nonce) weights request.prompt request.output, fun _ => ()⟩
/-- Each text that some room with this kit's function takes has places in a total room with that function. -/
def SeatsAs (meant : Fin (J.last + 1)) (seat : J.Seat) : Prop := ∀ text, Sets.TakesAs J.sets meant text.1 text.2 → let kit := (seat text).1; let places := (seat text).2; let room := (J.sets kit).setup places.1
  Sets.Same J.sets kit meant ∧ ¬(J.site kit).provider.first places.1 ∧ room.WellFormed text.1 text.2 ∧ room.Admitted places.2 [⟨0, text.1, text.2⟩]
section
variable (team : ∀ weights, J.Team weights) (seating tried : J.Seating) (choice : J.Weights → ℕ → List Token × List Token → Prop) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ)
/-- The verifier takes proofs from any room of any kit with the named function. -/
def verifierAs (commitment : Commitment) (x : X) (proof : Sets.Proof J.sets) := (Sets.verifyAs J.sets (meant (ask x).nonce) commitment (ask x).prompt (ask x).output proof).asExperimentStep.toCommitAndProve
/-- **The argument**: argumentByRoutines with this verifier. -/
def argumentAs := byIndex (I := J.Weights) (K := fun _ => J.Keys) (Pf := Sets.Proof J.sets) (fun w => (team w).routines.argument seating (team w).safeguards ask copy) (verifierAs meant ask)
/-- **The pick**: the tried places, if the provider so chooses, their kit has the named function, and the routine's tables can prove the text there. -/
def Routines.ran {x : J.Secrets} (routines : Routines x) (choice : ℕ → List Token × List Token → Prop) : ClientRequest → ClientRequest := marked fun number text => let place := tried number text
  choice number text ∧ Sets.Same J.sets place.1 (meant number) ∧ ((J.sets _).setup place.2.1).WellFormed text.1 text.2 ∧ (routines place.1).troupe.Fits (x _) place.2 [⟨0, text.1, text.2⟩]
end
variable (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) (room : J.HasRoom) (standIn : J.StandIn) (team : ∀ weights, J.Team weights) {seating : J.Seating} (seats : ∀ number, SeatsAs (meant number) (seating number))
include one kept room seats
omit one kept room seats
/-- Seats in each kit give seats for each function. -/
theorem seatsForEachFunction (seat : ∀ kit, _ → (J.sets kit).Places) (seats : ∀ kit, (J.site kit).provider.Seats (seat kit)) (meant) : ∃ seat : J.Seat, SeatsAs meant seat :=
  let P (x : List Token × List Token) kit := ∃ room, Sets.Same J.sets kit meant ∧ ((J.sets kit).setup room).WellFormed x.1 x.2
  ⟨fun x => ⟨Classical.epsilon (P x), seat _ x⟩, fun x t => (Classical.epsilon_spec (p := P x) t).elim fun r k => ⟨k.1, seats _ x r k.2⟩⟩
/-- With one function these are the relation, seats and argument of KL/FinalOwnKitsRoutine. -/
theorem byFunction_ofOne (function : ∀ kit, Sets.Same J.sets kit 0) : relationAs meant = J.relationAsAsked ∧ (∀ kit seat, SeatsAs (J := J) kit seat ↔ Seats seat) ∧
    ∀ team seating (X : Type) (ask : X → ClientRequest) copy, argumentAs meant team seating ask copy = argumentByRoutines team seating ask copy := by
  have k := Sets.validAs_iff function
  refine ⟨by simp only [relationAs, relationAsAsked, k], fun kit seat => ?_, fun _ _ _ ask _ => congrArg _ (show verifierAs meant ask = verifierFor ask by funext c x π; unfold verifierAs; rw [(k _).2.2]; rfl)⟩
  simp only [SeatsAs, Seats, k, show ∀ other, Sets.Same J.sets other kit from fun other => (function other).trans (function kit).symm, true_and]
end KL.Final.Beside
