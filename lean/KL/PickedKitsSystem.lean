-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsSystem.lean: the kits of KL/KeyedOnceKitsSealed under any bytes for their digests. Programs, plans, rules and relation stay. Definitions. -/
import KL.KeyedOnceKitsSealed
import KL.PickedUnder
noncomputable section
namespace KL.Picked
open FlashProve FlashProve.Compiler VerifiableInference in
/-- Kits.Outers.named, with the simulator of a service for each list of earlier queries. -/
def madeKits {K : Keyed.Kits} (Y : K.Outers) (provider : Y.Made → K.Provider) {Key : Type} (key : Key → Y.seals.Place × ℕ) (index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag))
    (model : Commitment → QueryLog → Option K.Model) (safeguards : (Fin K.guards → Commitment) → QueryLog → Option K.Safeguards) (inner : CommitAndProve.Trace 256 → K.Inner) (count : ℕ) :
    CommitAndProve.Preprocessing.NamedAfter 256 Key K.Model K.Safeguards Keyed.Request Unit := let O := Y.ahead provider key index; let P := Y.serving provider
  ⟨O.argument, O.linking, O.extractor (Y.seals.extractor P key index model safeguards), fun asked => O.simulator (Y.seals.simulator P key index (Keyed.Kits.simulator P _ (inner asked) count))⟩
namespace Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Keyed (Request)
open Keyed.Beside (Safeguards)
open Keyed.Indexed.Rooms (Tagged place)
open CommitAndProve.Preprocessing (NamedAfter)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
section
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (bytes : rooms.Seal)
/-- Rooms.modesUnder, at a room, places in it and a tag. -/
def modes : Modes (Tagged rooms) rooms.Weights rooms.Safeguard ℕ :=
  { (rooms.setup 0).modesUnder (bytes.at 0) with Name := ℕ, Proof := ProofFiles, batch m := ((rooms.setup m.1).modesUnder (bytes.at m.1)).batch m.2 }
def part : Committed (modes bytes).Name rooms.Safeguard := (rooms.setup 0).partUnder (bytes.at 0)
/-- What the digests of the sealed files open to in the log. -/
def weightsOf : Commitment → QueryLog → Option rooms.Weights := (rooms.setup 0).extractorUnder (bytes.at 0)
def safeguardOf : Commitment → QueryLog → Option rooms.Safeguard := (rooms.setup 0).safeguardExtractorUnder (bytes.at 0)
/-- One index for each room. -/
def roomsIndex : DeterministicOracleAlgorithm (List (Paths.Indexed Tag)) := (rooms.indexingUnder bytes).run
/-- The check of the seals of the one-time indexes. -/
def takes : Stamps → Check Unit := (rooms.setup 0).takesUnder (bytes.at 0)
end
variable {J : Beside} (bytes : J.Seal)
def kits : Keyed.Kits := { Keyed.Beside.kits J with
  Mode kit := J.Tagged kit, modes kit := modes (bytes.1 kit), part kit := part (bytes.1 kit), Fits kit mode := ((J.sets kit).setup mode.1).WellFormed }
def outers : (kits bytes).Outers := ⟨fun kit => (J.sets kit).Places, Tag, fun kit => place (J.sets kit), fun kit => (J.sets kit).outerUnder (bytes.1 kit)⟩
/-- **The indexer** makes one index for each room of each kit. -/
def index {Key : Type} (room : Key → Σ kit, (J.sets kit).Room) : DeterministicOracleAlgorithm (Key → Paths.Indexed Tag) := do
  let none : Paths.Indexed Tag := ⟨someTag, [], fun _ => [], default⟩
  let made ← (List.finRange _).mapM fun kit => (roomsIndex (bytes.1 kit)).bind fun own => .done fun room : ℕ => own.getD (Fin.ofNat ((J.sets kit).last + 1) room) none
  pure fun name => made.getD (room name).1 (fun _ => none) (room name).2
def modelOf (commitment : Commitment) (log : QueryLog) : Option J.Weights :=
  (weightsOf (bytes.1 0) commitment log).bind fun found => if all : ∃ weights : J.Weights, weights.1 0 = found then some all.choose else none
def safeguardsOf (digest : Fin J.guards → Commitment) (log : QueryLog) : Option (Safeguards J) :=
  if all : ∃ safeguards : Safeguards J, ∀ master, safeguardOf (bytes.1 (J.keeper master)) (digest master) log = some (safeguards.1 _) then some all.choose else none
variable (rule : Keyed.Beside.Rule J)
/-- One kit's service at these one-time indexes. -/
def serving (kit) (made : Stamps) : Keyed.Provider (J.Tagged kit) J.Weights (Safeguards J) (modes (bytes.1 kit)).model.Randomness (part (bytes.1 kit)).Randomness :=
  let rooms := J.sets kit; rule.namedAt kit (rooms.namesTagged (rooms.stamped (bytes.1 kit) made))
/-- **The provider** at these one-time indexes, before pasting. -/
def provider (made : J.Made) : (kits bytes).Provider := .ofEach (fun kit => serving bytes rule kit (made kit)) <| J.masters.bind fun drawn => each fun kit =>
  (serving bytes rule kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (drawn ∘ J.master kit) own)
def outset (made : J.Made) (weights : J.Weights) (safeguards : Safeguards J) (kit) (drawn) := let routines := rule.routines weights safeguards; let bytes := Beside.stamped bytes made
  Compiler.Kits.outset ((routines.taggedPartsUnder bytes kit).node (J.site kit).budget) (Beside.secrets safeguards.1 weights kit) (routines.writtenUnder bytes kit drawn)
set_option maxHeartbeats 1600000 in
/-- With its budgets it is the sealed service of KL/FinalOnceKits after its first step, ahead of openings, picks and scores. -/
theorem whole_isBeside (made weights safeguards) :
    (provider bytes rule made).whole (J.site · |>.budget) J.masters (outset bytes rule made) weights safeguards = (rule.routines weights safeguards).besideTagged (Beside.stamped bytes made) := by computes
variable {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ)
abbrev roomOf (name : Key) : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
/-- **Argument, links and extractor under these bytes**, with the simulator of the service for each list of earlier queries. -/
def keyed [Lifetime] (inner : CommitAndProve.Trace 256 → (kits bytes).Inner) : NamedAfter 256 Key J.Weights (Safeguards J) Request Unit :=
  madeKits (outers bytes) (provider bytes rule) key (index bytes (roomOf key)) (modelOf bytes) (safeguardsOf bytes) inner Lifetime.turns
end Kits
end KL.Picked
