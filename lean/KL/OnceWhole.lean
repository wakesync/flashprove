-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceWhole.lean: the argument for kits behind a first step that names their bytes and what the one-time indexes add. -/
import KL.OnceKits
import KL.OnceEnding
import KL.FinalKeyedWholeUnder
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open scoped ENNReal Classical
variable {J : Beside}
abbrev Ended : Type := (Tag × Bytes) × ProofFiles × LinkFiles
abbrev endingsAt (bytes : J.Seal) (z : J.Stamps) (kit) := ((J.sets kit).sealingUnder (bytes.1 kit)).endings ((J.sets kit).indexingUnder (bytes.1 kit)) (z kit) (J.sets kit).named ℕ
/-- **The prover's last step**, at a kit. -/
def ending (bytes : J.Seal) (z : J.Stamps) (kit) (known : (endingsAt bytes z kit).Known) (places : (J.sets kit).Places) (files : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm (Sets.KeyedProof J.sets) := do
  let y ← ((J.sets kit).sealingUnder (bytes.1 kit)).ending ((J.sets kit).indexingUnder (bytes.1 kit)) (z kit) known places files
  pure ⟨kit, (places, y.1.1), y.1.2, y.2⟩
/-- The same proof, read off what a service shows. -/
def endedRead (place : Sets.Places J.sets) (_ : List ProofFiles) (file : Option Ended) (own : Option Bytes) : Sets.KeyedProof J.sets :=
  let made := file.getD ((someTag, []), CodeToy.Argument.noFiles, none, none); ⟨place.1, (place.2, made.1.1), made.1.2, { made.2.1 with client := own.getD [] }, made.2.2⟩
def endingAll (bytes : J.Seal) (z : J.Stamps) : Recast J.taggedFace J.interface.Mode J.interface.Published (Option (Ended ⊕ List ProofFiles)) :=
  Recast.all (I := Ride.Linked Unit ℕ) (fun kit => (endingsAt bytes z kit).withLinks _) fun _ => id
theorem endingBack (y) (u : J.Stamps) : (endingAll y u).back = fun m => ⟨m.1, m.2.map fun z => ((J.sets m.1).named z).1⟩ := rfl
section
variable {Y : Type} (first : RandomizedOracleAlgorithm Y) (bytes : Y → J.Seal) (z : Y → J.Stamps) (tables : J.Tables) (seating : J.Seating) {X : Type} (ask : X → ClientRequest) (copy : X → ℕ) (join : ClientRequest → ℕ → X)
  (verifier : Commitment → X → Sets.KeyedProof J.sets → OracleAlgorithm 256 Bool)
def Routines.argumentAt {x : J.Secrets} (routines : Routines x) (safeguards : J.Safeguards) (y : Y) : Argument 256 J.Weights X Unit Commitment J.KeyedKeys (Sets.KeyedProof J.sets) :=
  Whole.argumentAnew (fun kit => (routines.taggedPartsUnder (bytes y) kit).node (J.site kit).budget) J.masters (routines.writtenUnder (bytes y)) (endingsAt (bytes y) (z y)) (fun _ => id) seating.of (ending (bytes y) (z y)) ask copy endRule (secrets safeguards) verifier
/-- C runs the first step, commits under its bytes, and makes the seals of all batches' indexes. At each index committer and prover are those of its team. -/
def argumentBehind (team : ∀ weights, J.Team weights) := byIndex (I := J.Weights) (K := fun _ => Σ _ : Y, J.KeyedKeys) (Pf := Sets.KeyedProof J.sets)
  (fun w => argumentAfter first (Routines.argumentAt (J := J.runBy (team w).others) bytes z seating ask copy verifier (team w).routines (team w).safeguards) verifier) verifier
def endingBehind : Recast (J.taggedFace.also Y) J.interface.Mode (J.interface.Published × Y) (Option (Ended ⊕ List ProofFiles)) := Recast.behind (fun y => endingAll (bytes y) (z y)) _ (fun _ => id) (fun _ => endingBack ..) fun y p => (p, y)
def argumentSimulatorBehind (standIn : J.Secrets) : Simulator 256 Unit Commitment X (Sets.KeyedProof J.sets) :=
  ((Whole.deskAnew ℕ _ seating.of ask copy join endedRead).also Y).simulator ((endingBehind bytes z).simulator (belowBehind first bytes tables standIn)) J.links none (some ([true], [0]))
end
end KL.Final.Beside
