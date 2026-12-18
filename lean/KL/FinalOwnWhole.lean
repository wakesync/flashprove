-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnWhole.lean: statement 6 for kits, where providers, tables and safeguards follow the weights, by one simulator. -/
import KL.FinalOwnKits
import KL.FinalToldPick
import KL.FinalWholeSeeded
import KL.FinalKitsSealedArgument
import KL.FinalSetsAny
import KL.FinalSealedRoomsRead
import KL.GlueIndex
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
variable (J) in
/-- Who serves these weights: providers on the plans, their tables and safeguards. They are tied at these weights alone. -/
structure Crew (weights : J.Weights) where
  others : J.Others
  tables : (J.runBy others).Tables
  safeguards : J.Safeguards
  tied : Tied tables (secrets (J := J.runBy others) safeguards weights)
section
variable (crew : ∀ weights, J.Crew weights) (seating tried : J.Seating) (choice : J.Secrets → ℕ → List Token × List Token → Prop) (sealer : DeterministicOracleAlgorithm J.Seal) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ)
def verifierFor (commitment : Commitment) (x : X) (proof : Sets.Proof J.sets) := (Sets.verify J.sets commitment (ask x).prompt (ask x).output proof).asExperimentStep.toCommitAndProve
end
variable (one : Sets.OneModel J.sets) (room : J.HasRoom) (standIn : J.StandIn) (crew : ∀ weights, J.Crew weights) {seating : J.Seating} (seats : ∀ number, Seats (seating number))
include one room
include seats
omit one room seats standIn crew in
/-- **Stand-ins and crews exist** where each kit has a safeguard's commitment of its own: any providers, tables and safeguards are a crew. -/
theorem someStandIn (one : Sets.OneFrame J.sets) (own : J.guardOf.Injective) : Nonempty J.StandIn ∧ ∀ (weights : J.Weights) others (tables : (J.runBy others).Tables) safeguards, Tied tables (secrets (J := J.runBy others) safeguards weights) :=
  let ⟨w, quiet⟩ := someQuiet one
  ⟨⟨fun _ => Member.ownTables _, _, quiet fun i => (J.site i).provider.tables.blank, (standIns _ _).1 own w.2⟩, fun w _ T _ => (standIns T _).1 own w.2⟩
end KL.Final.Beside
