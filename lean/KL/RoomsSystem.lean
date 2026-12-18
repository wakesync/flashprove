-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsSystem.lean: the definitions under the final statements for several setups (rooms) on one pair of commitments. The prover names the room with each proof. -/
import KL.FinalSystem
import KL.CardsRooms
import KL.ToldNear
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical

/-- Both have the same one-time programs and layout, the same function and the same question; the longest request follows the program in both or in none.
Each has an index, check matrices and certificates of its own; they agree on the names of the string and on what the one-time programs read. -/
structure Files.Alike (files other : Files) : Prop where
  programs : files.schedules.model = other.schedules.model ∧ files.schedules.guard = other.schedules.guard ∧ files.schedules.common = other.schedules.common
  matrices : files.schedules.onceKinds = other.schedules.onceKinds ∧ files.schedules.onceCerts = other.schedules.onceCerts
  layout : files.layout.toLayout = other.layout.toLayout
  function : files.layout.lineup.bytes = other.layout.lineup.bytes ∧ files.schedules.terms.toManner = other.schedules.terms.toManner
  long : files.layout.lineup.lengthy = other.layout.lineup.lengthy
/-- Up to 32 sets of public files, each accepted for the stock safeguard or under the same further settings, with whole or shared slots by their numbers. Their batches start from different bytes; places are written behind these. -/
structure Rooms (shared : ℕ → Bool) where
  last : ℕ
  files : Fin (last + 1) → Files
  further : Fin (last + 1) → Option (Says.Further × String)
  accepted : ∀ room : Fin (last + 1), PublicFiles.Accepted ⟨files room, further room, shared room⟩
  listed : ∀ room : Fin (last + 1), PublicFiles.Listed ⟨files room, further room, shared room⟩
  few : last < 32
  apart : ∀ room other : Fin (last + 1), let a := (files room).schedules.describe; let b := (files other).schedules.describe; a = b ∨ shared room ∧ a <+: b → room = other
  alike : ∀ room, (files room).Alike (files 0)
  settings : ∀ room, (further room).map (·.1) = (further 0).map (·.1)
theorem Files.Alike.meaning {a b : Files} (h : a.Alike b) : (pairMeaning b.schedules b.layout).atop (pairMeaning a.schedules a.layout) = pairMeaning a.schedules a.layout := by
  obtain ⟨T, _, ⟨Y, U⟩⟩ := a; obtain ⟨T', _, ⟨_, U'⟩⟩ := b; obtain ⟨-, -, ⟨⟩, ⟨u, q⟩, -⟩ := h; replace u := Lineup.bytes_inj u.symm
  have each : (pair T' ⟨Y, U'⟩).map (·.branch.Format) = (pair T ⟨Y, U⟩).map (·.branch.Format) :=
    (Lineup.core_cards u (·.1)).trans (Lineup.same_weights (·.1))
  unfold Meaning.atop pairMeaning Bridge.meaning; congr 1
  · refine Whole.congr rfl rfl fun x => ?_
    have := congrArg (·[Y.branch x]?) each
    simp only [Bridge.Branched, List.getElem?_map] at this ⊢
    revert this; generalize (pair T' _)[Y.branch x]? = a, (pair T _)[Y.branch x]? = b; cases a <;> cases b <;> simp_all
  · exact congrArg (Guards Y · 3) (by unfold guarding pairAt; rw [show T.terms.toManner = _ from q]; exact guarding_core u)
theorem Files.Alike.secrets {a b : Files} (h : a.Alike b) {x y} (e : Option.map Prod.fst x = Option.map Prod.fst y) (s t) : let M := PublicFiles.meaning ⟨a, x, s⟩; let N := PublicFiles.meaning ⟨b, y, t⟩
    (a.schedules.pair.shape = b.schedules.pair.shape ∧ a.schedules.pair.bare = b.schedules.pair.bare) ∧ M.Format = N.Format ∧ M.Shaped = N.Shaped := by
  refine ⟨by simp only [Papers.pair, Papers.programs, Programs.shape, Pair.bare, h.programs, show a.schedules.index.spare = b.schedules.index.spare from congrArg (·.spare) h.programs.2.2, and_self], ?_⟩
  have k := And.intro (congrArg (·.Format) h.meaning).symm (congrArg (·.Shaped) h.meaning).symm
  obtain _ | ⟨X, _⟩ := x <;> obtain _ | ⟨_, _⟩ := y <;> cases e; · exact k
  obtain ⟨T, _, ⟨Y, U⟩⟩ := a; obtain ⟨T', _, ⟨_, U'⟩⟩ := b; obtain ⟨-, -, ⟨⟩, ⟨u, q⟩, -⟩ := h; exact X.upon_near (Lineup.bytes_inj u) q k

noncomputable section
namespace Rooms
variable {shared : ℕ → Bool} (rooms : Rooms shared)
abbrev Room : Type := Fin (rooms.last + 1)
/-- Each room is a setup. -/
def setup (room : rooms.Room) : Setup := ⟨⟨rooms.files room, rooms.further room, shared room⟩, rooms.accepted room, rooms.listed room⟩
/-- A room with places in it. -/
abbrev Places : Type := Σ room, (rooms.setup room).Places

/-! ## Weights, valid outputs, verdicts -/

def Weights : Type := (rooms.setup 0).Weights
def Safeguard : Type := (rooms.setup 0).Safeguard
variable {rooms} in
/-- The same vector, as the weights of a room. -/
def Weights.at (weights : rooms.Weights) (room : rooms.Room) : (rooms.setup room).Weights :=
  have k := (rooms.alike room).secrets (rooms.settings room) false false; ⟨weights.1, (congrArg (clip · _) k.1.1).trans weights.2.1, (congrFun k.2.1 _).mpr weights.2.2⟩
variable {rooms} in
def Safeguard.at (safeguard : rooms.Safeguard) (room : rooms.Room) : (rooms.setup room).Safeguard :=
  have k := (rooms.alike room).secrets (rooms.settings room) false false; ⟨safeguard.1, (congrArg (clip · _) k.1.2).trans safeguard.2.1, (congrFun k.2.2 _).mpr safeguard.2.2⟩
/-- **The relation**: some room takes the request, and the output is valid in every room that does. -/
def ValidOutput (weights : rooms.Weights) (prompt output : List Token) : Prop := (∃ room, (rooms.setup room).WellFormed prompt output) ∧
  ∀ room, (rooms.setup room).WellFormed prompt output → (rooms.setup room).ValidOutput (weights.at room) prompt output
/-- The function of all rooms (roomsAgree). -/
def nextToken : rooms.Weights → List Token → Option Token := (rooms.setup 0).nextToken

/-! ## The protocol and its compilation -/

/-- The one-time proofs that all rooms share, and the batch of each. -/
def protocols : Modes rooms.Places rooms.Weights rooms.Safeguard ℕ := { (rooms.setup 0).protocols with Name := ℕ, Proof := ProofFiles, batch places := (rooms.setup places.1).protocols.batch places.2 }
/-- A proof carries its room, its places, and links or none. -/
abbrev Proof : Type := rooms.Places × ProofFiles × LinkFiles
def commit := (rooms.setup 0).commit
def commitSafeguard := (rooms.setup 0).commitSafeguard
def check (commitment : Commitment) (prompt output : List Token) (proof : rooms.Proof) : DeterministicOracleAlgorithm Bool := do
  pure (← ((rooms.protocols.linked proof.1).check false commitment prompt output proof.2).run).isSome
def verify (commitment : Commitment) (prompt output : List Token) (proof : rooms.Proof) : DeterministicOracleAlgorithm Bool := (rooms.check commitment prompt output proof).underRule endRule
abbrev Prover : Type := let Randomness := rooms.protocols.model.Randomness
  RandomizedOracleAlgorithm Randomness × (rooms.Weights → Randomness → List Token → List Token → RandomizedOracleAlgorithm rooms.Proof)
/-- **The argument system.** Its model is named in systemAtClass. -/
def system (prover : rooms.Prover) : ArgumentSystem := (compileAtAnyMode rooms.protocols (fun _ _ => none) prover.1 prover.2).underRule endRule
def systemAtClass (prover : rooms.Prover) (scoreClass : ℕ) : ArgumentSystem := behind (rooms.system prover) [scoreClass] rooms.nextToken
/-- A reading is the batch's room and places with a verdict. -/
def bitCheck : BitCheck := (rooms.protocols.bitCheckLinked false).underRule endRule
def extractor : Commitment → QueryLog → Option rooms.Weights := (rooms.setup 0).extractor
def safeguardExtractor : Commitment → QueryLog → Option rooms.Safeguard := (rooms.setup 0).safeguardExtractor
def IsReading (weights : rooms.Weights) (safeguard : rooms.Safeguard) (prompt output : List Token) (reading : rooms.bitCheck.Reading) : Prop :=
  (rooms.setup reading.1.1).IsVerdict (weights.at reading.1.1) (safeguard.at reading.1.1) prompt output reading.2
/-- The rooms' errors don't add up. Collisions count three times, as masks have up to 32 lengths. -/
def collisions (queries checks : ℕ) : ℝ≥0∞ := 2 * collisionError (queries + checks * 2 ^ 49)
def errorForMany (queries checks : ℕ) : ℝ≥0∞ := Final.errorForMany queries checks + collisions queries checks
def soundnessError (queries : ℕ) : ℝ≥0∞ := errorForMany queries 1
end Rooms
end
end KL.Final
