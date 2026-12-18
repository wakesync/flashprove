-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsBeside.lean: the kits of KL/FinalKits in the terms of KL/KeyedOnceKitsIndexed. After KL/KeyedKitsIndexed. Definitions. -/
import KL.KeyedOnceKitsIndexed
import KL.OnceSchemeSpun
import KL.FinalOnceKits
noncomputable section
open VerifiableInference in
/-- Sites.firstSlotsSimulator, from a table of answers. -/
def FlashProve.Compiler.Kits.Sites.firstSlotsFrom {Report Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail) (count : ℕ) (table : VerifiableInference.Table) :
    ServiceSimulator (Star.nodes S.node) (Option (List Bool × List ℕ)) (Option (List Report)) := ((S.programSome count).simulatorFrom table).extend (Star.same _).remembering
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
variable (J : Final.Beside)
def outers : (tagged J).Outers := ⟨fun kit => (J.sets kit).Places, Tag, fun kit => Indexed.Rooms.place (J.sets kit), fun kit => (J.sets kit).outer⟩
theorem outers_seals : (outers J).seals = seals J ∧ (outers J).make = J.making := ⟨rfl, rfl⟩
variable {J} (rule : Rule J)
/-- As Rule.taggedAt, under these first bytes. -/
def Rule.namedAt (kit) (N : Names (J.site kit).provider.toStaff.tagged.Mode) :
    Keyed.Provider (J.Tagged kit) J.Weights (Safeguards J) ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) :=
  let staff := (J.site kit).provider.toStaff; let C := staff.tagged.named N
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguards => Cards.Rooms.sideUnder (rule.routines weights safeguards kit).tagged staff.someTagged (weights.1 kit, safeguards.1 kit) N)
    (fun weights safeguards => Cards.Rooms.renewalsUnder (rule.routines weights safeguards kit).tagged staff.links staff.someTagged (weights.1 kit, safeguards.1 kit) N) (fun weights safeguards => (weights.1 kit, safeguards.1 kit))
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => Once.modelProver C.S C.H { rule.model weights kit with } (weights.1 kit)) ((C.firstAt staff.someTagged).safeguard.get rfl) rfl
/-- One kit's service at these one-time indexes: commit proofs and links hash their tags, and batches the tag of their key. -/
def Rule.onceAt (kit) (made : Stamps) : Keyed.Provider (J.Tagged kit) J.Weights (Safeguards J) (Indexed.Rooms.modes (J.sets kit)).model.Randomness ((J.sets kit).setup 0).safeguardPart.Randomness :=
  let rooms := J.sets kit; rule.namedAt kit (rooms.namesTagged (rooms.stamped rooms.own made))
/-- **The provider** at these one-time indexes, before pasting. -/
def Rule.onceProvider (made : J.Made) : (tagged J).Provider := .ofEach (fun kit => rule.onceAt kit (made kit)) <| J.masters.bind fun drawn => each fun kit =>
  (rule.onceAt kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (drawn ∘ J.master kit) own)
def Rule.onceOutset (made : J.Made) (weights : J.Weights) (safeguards : Safeguards J) (kit) (drawn) := let routines := rule.routines weights safeguards; let bytes := Final.Beside.stamped J.own made
  Compiler.Kits.outset ((routines.taggedPartsUnder bytes kit).node (J.site kit).budget) (Final.Beside.secrets safeguards.1 weights kit) (routines.writtenUnder bytes kit drawn)
set_option maxHeartbeats 1600000 in
/-- With its budgets it is the service of KL/FinalOnceKits after its first step, ahead of openings, picks and scores. -/
theorem Rule.onceWhole_isBeside (made weights safeguards) :
    (rule.onceProvider made).whole (J.site · |>.budget) J.masters (rule.onceOutset made) weights safeguards = (rule.routines weights safeguards).besideTagged (Final.Beside.stamped J.own made) := by computes
/-- The service's simulator, at tables and secrets of its own. It makes the one-time indexes on answers of its own, and opens the first slot alone. -/
def onceInner (standIn : J.StandIn) : (tagged J).Inner := .behind J.making.asExperimentStep fun made table =>
  ((Final.Beside.taggedFleetUnder standIn.tables (Final.Beside.stamped J.own made)).sites standIn.secrets).firstSlotsFrom 1 table
end KL.Keyed.Beside
