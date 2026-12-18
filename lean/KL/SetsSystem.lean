-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SetsSystem.lean: the definitions under the final statements for several sets of rooms (kits) on one commitment to the weights. The prover names kit and room with each proof. -/
import KL.RoomsSystem
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The kits name one frame of the weights, whose digest doesn't collide, and no kit's statement fixes more of the weights than another's. -/
structure OneFrame : Prop where
  frame : ∀ kit, ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame
  noCollision : let text kit := let files := (sets kit).files 0; reading files.schedules files.layout false; ∀ kit, hexDigest (text 0) = hexDigest (text kit) → text 0 = text kit
  format : ∀ kit other (weights : (sets kit).Weights), ∃ same : (sets other).Weights, same.1 = weights.1
/-- Two kits compute one function of the tensors. Under one frame only short and long bf16 differ (same_or). -/
def Same (kit other : Fin (last + 1)) : Prop := ((sets kit).files 0).layout.lineup.core = ((sets other).files 0).layout.lineup.core
/-- One frame and one function. -/
structure OneModel : Prop extends OneFrame sets where
  function : ∀ kit, Same sets kit 0
instance : Coe (OneModel sets) (OneFrame sets) := ⟨OneModel.toOneFrame⟩
/-- One vector, as the weights of each kit. -/
def Weights : Type := {weights : ∀ kit, (sets kit).Weights // ∀ kit, (weights kit).1 = (weights 0).1}
/-- A kit, one of its rooms, and places in it. -/
abbrev Places : Type := Σ kit, (sets kit).Places
abbrev Proof : Type := Σ kit, (sets kit).Proof
def Takes (prompt output : List Token) : Prop := ∃ kit room, ((sets kit).setup room).WellFormed prompt output
/-- **The relation**: some room of some kit takes the request, and the output is valid in every room that does. -/
def ValidOutput (weights : Weights sets) (prompt output : List Token) : Prop := Takes sets prompt output ∧
  ∀ kit room, ((sets kit).setup room).WellFormed prompt output → ((sets kit).setup room).ValidOutput ((weights.1 kit).at room) prompt output
/-- The same among the kits with the function of this one. -/
def TakesAs (meant : Fin (last + 1)) (prompt output : List Token) : Prop := ∃ kit room, Same sets kit meant ∧ ((sets kit).setup room).WellFormed prompt output
def ValidAs (meant : Fin (last + 1)) (weights : Weights sets) (prompt output : List Token) : Prop := TakesAs sets meant prompt output ∧
  ∀ kit room, Same sets kit meant → ((sets kit).setup room).WellFormed prompt output → ((sets kit).setup room).ValidOutput ((weights.1 kit).at room) prompt output
def nextToken (weights : Weights sets) : List Token → Option Token := (sets 0).nextToken (weights.1 0)
abbrev Randomness : Type := ((sets 0).setup 0).protocols.model.Randomness
def commit (weights : Weights sets) : Randomness sets → DeterministicOracleAlgorithm Commitment := (sets 0).commit (weights.1 0)
def verify (commitment : Commitment) (prompt output : List Token) (proof : Proof sets) : DeterministicOracleAlgorithm Bool := (sets proof.1).verify commitment prompt output proof.2
abbrev Prover : Type := RandomizedOracleAlgorithm (Randomness sets) × (Weights sets → Randomness sets → List Token → List Token → RandomizedOracleAlgorithm (Proof sets))
/-- **The argument system.** Its model is named in systemAtClass. -/
def system (prover : Prover sets) : ArgumentSystem := ⟨Weights sets, Unit, fun _ => (), Randomness sets, Proof sets, fun _ _ => none, prover.1, commit sets, prover.2, verify sets⟩
def systemAtClass (prover : Prover sets) (scoreClass : ℕ) : ArgumentSystem := behind (system sets prover) [scoreClass] (nextToken sets)
/-- **One extractor**: that of kit 0. -/
def extractor (commitment : Commitment) (log : QueryLog) : Option (Weights sets) :=
  ((sets 0).extractor commitment log).bind fun found => if all : ∃ weights : Weights sets, weights.1 0 = found then some all.choose else none
/-- Each kit's safeguard has a commitment that is told ahead; kits may share one. -/
def bitCheck : BitCheck (Fin (last + 1) → Commitment) where
  ClientFiles := Σ kit, (sets kit).bitCheck.ClientFiles
  Shared := Σ kit, (sets kit).bitCheck.Shared
  Evidence := ∀ kit, (sets kit).bitCheck.Evidence
  Reading := Σ kit, (sets kit).bitCheck.Reading
  shared files := ⟨files.1, (sets files.1).bitCheck.shared files.2⟩
  slot files := (sets files.1).bitCheck.slot files.2
  check told prompt output files := (sets files.1).bitCheck.check (told.1, told.2 files.1) prompt output files.2
  read told files evidence := ((sets files.1).bitCheck.read (told.1, told.2 files.1) files.2 (evidence files.1)).bind fun readings => .done fun slot => (readings slot).map (⟨files.1, ·⟩)
def safeguardExtractor (told : Fin (last + 1) → Commitment) (log : QueryLog) : Option (∀ kit, Option (sets kit).Safeguard) := some fun kit => (sets kit).safeguardExtractor (told kit) log
/-- The kit's safeguard is found, and the verdict is right. -/
def IsReading (weights : Weights sets) (safeguards : ∀ kit, Option (sets kit).Safeguard) (prompt output : List Token) (reading : (bitCheck sets).Reading) : Prop :=
  ∃ safeguard ∈ safeguards reading.1, (sets reading.1).IsReading (weights.1 reading.1) safeguard prompt output reading.2
/-- The client's check alone, as a bit check that reads off the proof's kit. -/
def bitCheckOfKit : BitCheck Unit := ⟨Proof sets, Fin (last + 1), Unit, Fin (last + 1), (·.1), fun _ => 0, fun told => verify sets told.1, fun _ kit _ => pure fun _ => some kit⟩
/-- **The system for a named function**: the prompt's first word is the number of a kit, and the verifier takes proofs of kits with its function alone. -/
def verifyAs (meant : Fin (last + 1)) (commitment : Commitment) (prompt output : List Token) (proof : Proof sets) : DeterministicOracleAlgorithm Bool :=
  if Same sets proof.1 meant then verify sets commitment prompt output proof else pure false
def systemByName (prover : Prover sets) : ArgumentSystem := { system sets prover with verify commitment prompt := verifyAs sets (.ofNat _ (prompt.headD 0)) commitment prompt.tail }
/-- The kits' errors add up. -/
def soundnessError (last queries : ℕ) : ℝ≥0∞ := (last + 1) * Rooms.soundnessError queries
def relation : CommitAndProve.IndexedRelation (Weights sets) (List Token × List Token) Unit Unit where
  rel weights text _ := ValidOutput sets weights text.1 text.2
  pp _ := ()
end KL.Final.Sets
