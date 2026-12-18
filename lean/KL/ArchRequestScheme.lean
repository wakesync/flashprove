-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchRequestScheme.lean: the schemes of KL/FinalTop and KL/KeyedGRunTop with one key for each room. A request carries its score and bits, and the proof names its places. Definitions. -/
import KL.ArchRequest
import KL.RequestSystem
import KL.KeyedGRunKitsKeysJoined
import KL.KeyedRootKeysTop
import KL.KeyedGRunAny
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {Key Model Safeguards Request Room : Type}
/-- A room's keys are those of one of its names, without the name. -/
def RoomKeys.unnamed {lam} {A : Argument lam Key Model Safeguards Request} {room : Key → Room} {Name Index Seal : Type} (home : Room → Key) (name : Key → Name) (pk : A.ProverKey ≃ Name × Index) (vk : A.VerifierKey ≃ Name × Seal) : RoomKeys A room :=
  ⟨fun _ => Index, fun _ => Seal, fun keys ρ => ((pk (keys.2 (home ρ)).1).2, (vk (keys.2 (home ρ)).2).2), fun key index => pk.symm (name key, index), fun key sealed => vk.symm (name key, sealed)⟩
/-- With tries, a room's keys hold the parts of the rooms that may run for it. -/
def RoomKeys.tried {R} {A : Argument 256 Key Model Safeguards Request} {room : Key → Room} (P : RoomKeys A room) (T : Try R A) (tried : Key → Key) : RoomKeys (T.argument tried) room :=
  let Runs ρ := {other // ∃ name bit, room name = ρ ∧ room (ranAt tried name bit) = other}; let below (keys : (T.argument tried).Keys) : A.Keys := (keys.1, fun name => ((keys.2 name).1.2 false, (keys.2 name).2 false))
  ⟨fun ρ => ∀ other : Runs ρ, P.Prover other, fun ρ => ∀ other : Runs ρ, P.Verifier other, fun keys _ => (fun other => (P.made (below keys) other).1, fun other => (P.made (below keys) other).2),
    fun name parts => (name, fun bit => P.prover _ (parts ⟨_, name, bit, rfl, rfl⟩)), fun name parts bit => P.verifier _ (parts ⟨_, name, bit, rfl, rfl⟩)⟩
end CommitAndProve.Preprocessing
namespace KL.Arch
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open KL.Keyed (alone)
open Lifetime (turns)

/-! ## Request and relation -/

/-- **A request.** Who picks seed and temperature is outside, so a cheating provider may. The score is one of 42 classes, and the bits are the revealed part of the safeguards' verdict. -/
structure Request where
  (prompt reply : List Token)
  seed : Fin 8 → Token
  temperature : Token
  score : Fin 42
  bits : ℕ
def Request.words (x : Request) : List Token := List.ofFn x.seed ++ x.temperature :: x.prompt
/-- What the functions of the files read: score, seed, temperature and prompt. -/
def Request.text (x : Request) : List Token := x.score :: x.words
def Request.below (x : Request) : Keyed.Request := ⟨x.words, x.reply, some x.bits⟩
/-- The request as klv reads it. -/
def Request.asked (x : Request) : OnRequest.Request := ⟨x.text, x.reply, x.bits⟩
section
variable {Mode Room W S : Type}
/-- **The relation**: the room's files list score and temperature, the reply is within the score, and the bits are the verdict. A proof shows nothing more than room, request and places. -/
def relation (allows : Room → List Token → Bool) (Valid : Room → W → List Token → List Token → Prop) (IsVerdict : Room → W → S → List Token → List Token → ℕ → Prop) (Takes : Room → Request → Prop) : Relation Room W S Request Unit where
  holds ρ weights safeguard x := allows ρ x.text ∧ Valid ρ weights x.text x.reply ∧ IsVerdict ρ weights safeguard x.text x.reply x.bits
  takes ρ x := allows ρ x.text ∧ Takes ρ x
  shown _ _ _ _ := ()
variable (room : Mode → Room) (Takes : Mode × Fin 42 → Keyed.Request → Prop)
/-- A room takes a request that some of its places take. -/
def SomePlaces (ρ : Room) (x : Request) : Prop := ∃ mode, room mode = ρ ∧ Takes (mode, x.score) x.below
/-- **The law of the places**, which is public: a number up to a bound is drawn, and names places of the room that take the request. With bound 0 it is a rule. -/
structure Placing where
  draws : Room → Request → ℕ
  place : Room → Request → ℕ → Mode
  stays : ∀ ρ x r, room (place ρ x r) = ρ
  fits : ∀ ρ x, SomePlaces room Takes ρ x → ∀ r ≤ draws ρ x, Takes (place ρ x r, x.score) x.below
variable {room Takes}
def Placing.moves (placing : Placing room Takes) (allows : Room → List Token → Bool) : Moves (Mode × Fin 42) Keyed.Request Room Request :=
  ⟨Mode, (room ·.1), fun mode x => (mode, x.score), Request.below, fun ρ x => allows ρ x.text, placing.draws, placing.place, placing.stays⟩
/-- The bit of a try is the same at all places that may be drawn. -/
def Placing.Even (placing : Placing room Takes) (R : Relation Room W S Request Bool) (kept : Mode × Fin 42 → W → S → Keyed.Request → Bool) : Prop :=
  ∀ ρ weights safeguard x, R.holds ρ weights safeguard x → R.takes ρ x → ∀ r ≤ placing.draws ρ x, kept (placing.place ρ x r, x.score) weights safeguard x.below = R.shown ρ weights safeguard x
end
/-- **Not empty, in one room.** A total room takes every well-formed request that its files allow. At each listed score and allowed temperature there is a right request, and a wrong one with the same reply and other bits.
If the score allows no gap, there is also an allowed and well-formed reply that is wrong with any bits. -/
def Met {Room W S Shown : Type} (R : Relation Room W S Request Shown) (ρ : Room) (total : Prop) (files : PublicFiles) : Prop :=
  (total → ∀ x : Request, files.WellFormed x.text x.reply → files.allows x.text → R.takes ρ x) ∧ ∀ weights safeguard (score : Fin 42) temperature, files.schedules.scores.testBit score → temperature ≤ min files.schedules.hottest 320 →
    (∃ x, (x.score = score ∧ x.temperature = temperature) ∧ R.holds ρ weights safeguard x ∧ (total → R.takes ρ x) ∧ ∃ bits, ¬R.holds ρ weights safeguard { x with bits }) ∧
    (score.1 % 7 = 0 → ∃ x : Request, (x.score = score ∧ x.temperature = temperature) ∧ files.allows x.text ∧ files.WellFormed x.text x.reply ∧ ∀ bits, ¬R.holds ρ weights safeguard { x with bits })
variable [Lifetime]

/-! ## One setup: one key -/

namespace OneSetup
open Keyed.OneSetup (PublicParameters Planner Par)
/-- Takes is that of the provider below: alone in a batch, or among others. -/
def relation (Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop) (pp : PublicParameters) : Relation Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  Arch.relation (fun _ => pp.files.allows) (fun _ => pp.files.ValidOutput) (fun _ => pp.files.IsVerdict) (SomePlaces (fun _ => ()) (Takes pp))
def claims (Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop) : Claims := { Keyed.OneSetup.claims with Key _ := Unit, Request _ := Request, relation := relation Takes }
abbrev Placings (Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop) : Type := ∀ pp : PublicParameters, pp.Passes → Placing (fun _ => ()) (Takes pp)
abbrev alone (pp : PublicParameters) := pp.relation.takes
abbrev among (pp : PublicParameters) := (Keyed.AsRun.OneSetup.relation pp).takes
variable {pp : PublicParameters} {passes : pp.Passes}
/-- The prover key is the index, and the verifier key its tag and seal. -/
def roomKeys (rule : Keyed.OneSetup.Rule passes) : RoomKeys (Keyed.Once.OneSetup.keyed rule).argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => (passes.first, 0)) pp.key (.refl _) (.refl _)
def keyed (rule : Keyed.OneSetup.Rule passes) (placing : Placing (fun _ => ()) (alone pp)) : Named 256 Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  (Keyed.Once.OneSetup.keyed rule).moved (placing.moves fun _ => pp.files.allows) (roomKeys rule)
def named (rules : Keyed.OneSetup.Rules) (placings : Placings alone) (pp : PublicParameters) : Named 256 Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.OneSetup.Passes pp) fun passes => keyed (rules pp passes.toPasses) (placings pp passes.toPasses)
def scheme (planner : Planner) (rules : Keyed.OneSetup.Rules) (placings : Placings alone) : Scheme.WithLinks 256 (claims alone) :=
  Named.scheme (C := claims alone) (fun spec par => ⟨planner spec par, spec, par⟩) (named rules placings) Par.requests Par.links fun _ => turns
def roomKeysAsRun {seating} (run : Keyed.AsRun.OneSetup.Run passes seating) : RoomKeys (Keyed.AsRun.OneSetup.keyed run).argument fun _ => () := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun _ => (passes.first, 0)) pp.key (.refl _) (.refl _)
def keyedAsRun {seating} (run : Keyed.AsRun.OneSetup.Run passes seating) (placing : Placing (fun _ => ()) (among pp)) : Named 256 Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  (Keyed.AsRun.OneSetup.keyed run).moved (placing.moves fun _ => pp.files.allows) (roomKeysAsRun run)
def namedAsRun {seatings} (runs : Keyed.AsRun.OneSetup.Runs seatings) (placings : Placings among) (pp : PublicParameters) : Named 256 Unit pp.files.Weights pp.files.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.OneSetup.Passes pp) fun passes => keyedAsRun (runs pp passes.toPasses) (placings pp passes.toPasses)
def schemeAsRun (planner : Planner) {seatings} (runs : Keyed.AsRun.OneSetup.Runs seatings) (placings : Placings among) : Scheme.WithLinks 256 (claims among) :=
  Named.scheme (C := claims among) (fun spec par => ⟨planner spec par, spec, par⟩) (namedAsRun runs placings) Par.requests Par.links fun _ => turns
end OneSetup

/-! ## Rooms -/

namespace Rooms
open Keyed.Rooms (PublicParameters Planner)
open Keyed.OneSetup (Par)
variable (pp : PublicParameters)
/-- The same vector is read as weights of the room. -/
def Valid (ρ : pp.Room) (weights : pp.Weights) (text reply : List Token) : Prop := ∃ are : pp.AreRooms, (pp.room ρ).ValidOutput (Final.Rooms.Weights.at (rooms := are.rooms) weights ρ) text reply
def IsVerdict (ρ : pp.Room) (weights : pp.Weights) (safeguard : pp.Safeguard) (text reply : List Token) (bits : ℕ) : Prop :=
  ∃ are : pp.AreRooms, (pp.room ρ).IsVerdict (Final.Rooms.Weights.at (rooms := are.rooms) weights ρ) (Final.Rooms.Safeguard.at (rooms := are.rooms) safeguard ρ) text reply bits
abbrev alone := pp.relation.takes
abbrev among := (Keyed.AsRun.Rooms.relation pp).takes
variable {pp}
/-- Some places of the room. -/
def home (passes : pp.Passes) (ρ : pp.Room) : pp.Mode := ⟨ρ, (Final.Proof.facts (passes.rooms.setup ρ)).2.1.some⟩
variable (Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop)
def relation (pp : PublicParameters) : Relation pp.Room pp.Weights pp.Safeguard Request Unit := Arch.relation (fun ρ => (pp.room ρ).allows) (Valid pp) (IsVerdict pp) (SomePlaces (·.1) (Takes pp))
def claims : Claims := { Keyed.Rooms.claims with Key := PublicParameters.Room, Request _ := Request, relation := relation Takes }
abbrev Placings : Type := ∀ pp : PublicParameters, pp.Passes → Placing (fun mode : pp.Mode => mode.1) (Takes pp)
variable {passes : pp.Passes}
def roomKeys (rule : passes.Rule) : RoomKeys (Keyed.Once.Rooms.keyed passes rule).argument (·.1.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (home passes ·, 0) pp.key (.refl _) (.refl _)
def keyed (rule : passes.Rule) (placing : Placing (fun mode : pp.Mode => mode.1) (alone pp)) : Named 256 pp.Room pp.Weights pp.Safeguard Request Unit :=
  (Keyed.Once.Rooms.keyed passes rule).moved (placing.moves fun ρ => (pp.room ρ).allows) (roomKeys rule)
def named (rule : Keyed.Rooms.Rule) (placings : Placings alone) (pp : PublicParameters) : Named 256 pp.Room pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.Rooms.Passes pp) fun passes => keyed (rule pp passes.toPasses) (placings pp passes.toPasses)
def scheme (planner : Planner) (rule : Keyed.Rooms.Rule) (placings : Placings alone) : Scheme.WithLinks 256 (claims alone) :=
  Named.scheme (C := claims alone) planner.derive (named rule placings) Par.requests Par.links fun _ => turns
def roomKeysAsRun {seating} (run : Keyed.AsRun.Rooms.Run passes seating) : RoomKeys (Keyed.AsRun.Rooms.keyed run).argument (·.1.1) := .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (home passes ·, 0) pp.key (.refl _) (.refl _)
def keyedAsRun {seating} (run : Keyed.AsRun.Rooms.Run passes seating) (placing : Placing (fun mode : pp.Mode => mode.1) (among pp)) : Named 256 pp.Room pp.Weights pp.Safeguard Request Unit :=
  (Keyed.AsRun.Rooms.keyed run).moved (placing.moves fun ρ => (pp.room ρ).allows) (roomKeysAsRun run)
def namedAsRun {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings : Placings among) (pp : PublicParameters) : Named 256 pp.Room pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.Rooms.Passes pp) fun passes => keyedAsRun (runs pp passes.toPasses) (placings pp passes.toPasses)
def schemeAsRun (planner : Planner) {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings : Placings among) : Scheme.WithLinks 256 (claims among) :=
  Named.scheme (C := claims among) planner.derive (namedAsRun runs placings) Par.requests Par.links fun _ => turns
end Rooms

/-! ## Any keys -/

namespace Any
open Keyed.Any (PublicParameters Planner Par)
variable (pp : PublicParameters)
def Valid (ρ : pp.Name) (weights : pp.Weights) (text reply : List Token) : Prop := ∃ are : pp.AreKeys, (pp.publicFiles ρ).ValidOutput (Keys.Weights.at (keys := are.keys) weights ρ) text reply
def IsVerdict (ρ : pp.Name) (weights : pp.Weights) (safeguard : pp.Safeguard) (text reply : List Token) (bits : ℕ) : Prop :=
  ∃ are : pp.AreKeys, (pp.publicFiles ρ).IsVerdict (Keys.Weights.at (keys := are.keys) weights ρ) (Keys.Safeguard.at (keys := are.keys) safeguard ρ) text reply bits
abbrev alone := pp.relation.takes
abbrev among := (Keyed.AsRun.Any.relation pp).takes
variable {pp} (Takes : ∀ pp : PublicParameters, pp.Key → Keyed.Request → Prop)
def relation (pp : PublicParameters) : Relation pp.Name pp.Weights pp.Safeguard Request Unit := Arch.relation (fun ρ => (pp.publicFiles ρ).allows) (Valid pp) (IsVerdict pp) (SomePlaces (·.1) (Takes pp))
def claims : Claims := { Keyed.Any.claims with Key := PublicParameters.Name, Request _ := Request, relation := relation Takes }
abbrev Placings : Type := ∀ pp : PublicParameters, pp.Passes → Placing (fun mode : pp.Mode => mode.1) (Takes pp)
variable {passes : pp.Passes}
def home (passes : pp.Passes) (ρ : pp.Name) : pp.Mode := ⟨ρ, (Final.Proof.facts (passes.keys.setup ρ)).2.1.some⟩
/-- Prover and verifier key are the number of the setup alone. -/
def roomKeys (rule : passes.Rule) : RoomKeys (Keyed.Once.Any.keyed passes rule).argument (·.1.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => pp.key name, fun name _ => pp.key name⟩
def keyed (rule : passes.Rule) (placing : Placing (fun mode : pp.Mode => mode.1) (alone pp)) : Named 256 pp.Name pp.Weights pp.Safeguard Request Unit :=
  (Keyed.Once.Any.keyed passes rule).moved (placing.moves fun ρ => (pp.publicFiles ρ).allows) (roomKeys rule)
def named (rule : Keyed.Any.Rule) (placings : Placings alone) (pp : PublicParameters) : Named 256 pp.Name pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.Any.Passes pp) fun passes => keyed (rule pp passes.toPasses) (placings pp passes.toPasses)
def scheme (planner : Planner) (rule : Keyed.Any.Rule) (placings : Placings alone) : Scheme.WithLinks 256 (claims alone) :=
  Named.scheme (C := claims alone) planner.derive (named rule placings) Par.requests Par.links fun _ => turns
def roomKeysAsRun {seating} (run : Keyed.AsRun.Any.Run passes seating) : RoomKeys (Keyed.AsRun.Any.keyed run).argument (·.1.1) := ⟨fun _ => Unit, fun _ => Unit, fun _ _ => ((), ()), fun name _ => pp.key name, fun name _ => pp.key name⟩
def keyedAsRun {seating} (run : Keyed.AsRun.Any.Run passes seating) (placing : Placing (fun mode : pp.Mode => mode.1) (among pp)) : Named 256 pp.Name pp.Weights pp.Safeguard Request Unit :=
  (Keyed.AsRun.Any.keyed run).moved (placing.moves fun ρ => (pp.publicFiles ρ).allows) (roomKeysAsRun run)
def namedAsRun {seatings} (runs : Keyed.AsRun.Any.Runs seatings) (placings : Placings among) (pp : PublicParameters) : Named 256 pp.Name pp.Weights pp.Safeguard Request Unit :=
  .ifPasses (Keyed.Once.Any.Passes pp) fun passes => keyedAsRun (runs pp passes.toPasses) (placings pp passes.toPasses)
def schemeAsRun (planner : Planner) {seatings} (runs : Keyed.AsRun.Any.Runs seatings) (placings : Placings among) : Scheme.WithLinks 256 (claims among) :=
  Named.scheme (C := claims among) planner.derive (namedAsRun runs placings) Par.requests Par.links fun _ => turns
end Any

/-! ## Kits -/

namespace Kits
open Keyed.SeveralKits (PublicParameters Planner Par)
variable {copies : ℕ}
abbrev Room (pp : PublicParameters) : Type := Σ kit, (pp.kit kit).Room
abbrev room {pp : PublicParameters} (place : pp.Place) : Room pp := ⟨place.1, place.2.1⟩
/-- At each room the relation of its kit, on the kit's reading of the secrets. -/
def relation (pp : PublicParameters) : Relation (Room pp) pp.Model pp.Safeguards Request Unit := Arch.relation (fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (fun ρ weights => Rooms.Valid (pp.kit ρ.1) ρ.2 (weights.1 _))
  (fun ρ weights safeguards => Rooms.IsVerdict (pp.kit ρ.1) ρ.2 (weights.1 _) (safeguards.1 _)) (SomePlaces room pp.relation.takes)
def claims : Claims := { Keyed.SeveralKits.claims with Key := Room, Request _ := Request, relation := relation }
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing room pp.relation.takes
def roomKeys {pp : PublicParameters} (passes : pp.Passes copies) (rule : Keyed.Beside.Rule passes.beside) : RoomKeys (Keyed.Once.Kits.keyed passes rule).argument (room ·.1) :=
  .unnamed (Index := Paths.Indexed Tag) (Seal := Tag × Bytes) (fun ρ => (⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, 0)) pp.key (.refl _) (.refl _)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (rule : Keyed.Beside.Rule passes.beside) (placing : Placing room pp.relation.takes) : Named 256 (Room pp) pp.Model pp.Safeguards Request Unit :=
  (Keyed.Once.Kits.keyed passes rule).moved (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys passes rule)
def named (rule : Keyed.SeveralKits.Rule copies) (placings : Placings copies) (pp : PublicParameters) : Named 256 (Room pp) pp.Model pp.Safeguards Request Unit :=
  .ifPasses (Keyed.Once.Kits.Passes copies pp) fun passes => keyed passes.toPasses (rule pp passes.toPasses) (placings pp passes.toPasses)
def scheme (planner : Planner) (rule : Keyed.SeveralKits.Rule copies) (placings : Placings copies) : Scheme.WithLinks 256 (claims) :=
  Named.scheme (C := claims) planner.derive (named rule placings) Par.requests Par.links Par.turns
end Kits

/-! ## Kits that share a commitment -/

section
variable {K : Keyed.Kits} (Y : K.Outers)
/-- Tag and seal of a room's index, and the commit keys of its kit. -/
abbrev OwnSeal (kit : K.Kit) : Type := (Y.Tag × Bytes) × Option (Paths.Once (K.modes kit).Name) × Option (Paths.Once (K.modes kit).Name)
end
namespace Shared
open Keyed.OwnCounts (PublicParameters Planner Par)
variable {copies : ℕ}
abbrev Room (pp : PublicParameters) : Type := Σ kit, (pp.kit kit).Room
abbrev room {pp : PublicParameters} (place : pp.Place) : Room pp := ⟨place.1, place.2.1⟩
abbrev among (pp : PublicParameters) := (Keyed.AsRun.Kits.relation pp).takes
def relation (pp : PublicParameters) : Relation (Room pp) pp.Model pp.Safeguards Request Unit := Arch.relation (fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (fun ρ weights => Rooms.Valid (pp.kit ρ.1) ρ.2 (weights.1 _))
  (fun ρ weights safeguards => Rooms.IsVerdict (pp.kit ρ.1) ρ.2 (weights.1 _) (safeguards.1 _)) (SomePlaces room (among pp))
/-- **The bit**: whether the try is kept. It may follow room, secrets and request. -/
abbrev Bit : Type := ∀ pp : PublicParameters, Room pp → pp.Model → pp.Safeguards → Request → Bool
def claims (bit : Bit) : Claims := { Keyed.OwnCounts.claims with Key := Room, Request _ := Request, Shown _ := Bool, relation pp := (relation pp).showing (bit pp) }
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing room (among pp)
def home {pp : PublicParameters} (passes : pp.Passes copies) (ρ : Room pp) : pp.Key := (⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, 0)
variable {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept)
def roomKeys {pp : PublicParameters} (passes : pp.Passes copies) : RoomKeys (Keyed.Joined.WithKeys.own passes (provider.runs pp passes) (provider.keys pp passes)).argument (room ·.1) where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := OwnSeal (Keyed.Beside.outers passes.beside) ρ.1
  made keys ρ := ((keys.2 (home passes ρ)).1.2, (keys.2 (home passes ρ)).2.1.2, (keys.1.1.2 ρ.1).1, (keys.1.2.2 ρ.1).1)
  prover name index := (pp.key name, index)
  verifier name own := ⟨(pp.key name, own.1), own.2⟩
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (placing : Placing room (among pp)) : NamedByKey 256 (Room pp) pp.Model pp.Safeguards Request Bool pp.Kit :=
  (Keyed.Joined.WithKeys.keyed provider passes).moved (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) ((roomKeys provider passes).tried (provider.attempt pp passes) order.key)
def named (placings : Placings copies) (pp : PublicParameters) : NamedByKey 256 (Room pp) pp.Model pp.Safeguards Request Bool pp.Kit :=
  .ifPasses (Keyed.InOrder.OwnCounts.Passes copies order pp) fun passes => keyed provider passes.once (placings pp passes.once)
def scheme (planner : Planner) (placings : Placings copies) (bit : Bit) : Scheme.WithLinksByKey 256 (claims bit) :=
  ⟨planner.derive, fun pp => (named provider placings pp).argument, PublicParameters.Kit, fun _ ρ => ρ.1, fun pp => (named provider placings pp).linking, fun pp kit => (pp.kit kit).par.requests, fun pp kit => (pp.kit kit).par.links, Par.turns⟩
end Shared

/-! ## Under a pinned root -/

namespace Rooted
open Keyed.OwnRoot (PublicParameters Planner)
open Shared (Room room among)
variable {copies : ℕ}
/-- The request is allowed, and right for the kits at all weights with the tensors of the rows. -/
def relation (pp : PublicParameters) : Relation (Room pp.kits) pp.Model pp.kits.Safeguards Request Unit := let R := Shared.relation pp.kits
  ⟨fun ρ rows safeguards x => ((pp.kits.kit ρ.1).room ρ.2).allows x.text ∧ ∀ weights, pp.Of rows weights → R.holds ρ weights safeguards x, R.takes, fun _ _ _ _ => ()⟩
abbrev Bit : Type := ∀ pp : PublicParameters, Room pp.kits → pp.Model → pp.kits.Safeguards → Request → Bool
def claims (bit : Bit) : Claims := { Keyed.OwnRoot.claims with Key pp := Room pp.kits, Request _ := Request, Shown _ := Bool, relation pp := (relation pp).showing (bit pp) }
abbrev Placings (copies : ℕ) : Type := ∀ pp : PublicParameters, pp.Passes copies → Placing room (among pp.kits)
def home {pp : PublicParameters} (passes : pp.Passes copies) (ρ : Room pp.kits) : pp.kits.Key := (⟨ρ.1, Rooms.home (passes.each ρ.1) ρ.2⟩, 0)
variable {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept)
/-- The verifier's part also has tag and seal for the kit's twin. -/
def roomKeys {pp : PublicParameters} (passes : pp.Passes copies) : RoomKeys (Keyed.Joined.UnderRoot.WithKeys.below passes (provider.runs pp passes) (provider.keys pp passes)).argument (room ·.1) where
  Prover _ := Paths.Indexed Tag
  Verifier ρ := OwnSeal (Keyed.Beside.outers passes.tree.beside) ρ.1 × Tag × Bytes
  made keys ρ := ((keys.2 (home passes ρ)).1.2.2, ((keys.2 (home passes ρ)).2.1.1.2, keys.1.1.2.1 ρ.1, keys.1.2.2 ρ.1), keys.1.1.2.2 ρ.1)
  prover name index := (name, pp.kits.key name, index)
  verifier name own := (⟨(pp.kits.key name, own.1.1), own.1.2⟩, own.2)
def keyed {pp : PublicParameters} (passes : pp.Passes copies) (placing : Placing room (among pp.kits)) : NamedByKey 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit :=
  (Keyed.Joined.UnderRoot.WithKeys.keyed provider passes).moved (placing.moves fun ρ => ((pp.kits.kit ρ.1).room ρ.2).allows) ((roomKeys provider passes).tried (provider.attempt pp passes) order.key)
def named (placings : Placings copies) (pp : PublicParameters) : NamedByKey 256 (Room pp.kits) pp.Model pp.kits.Safeguards Request Bool pp.kits.Kit :=
  .ifPasses (Keyed.Joined.UnderRoot.Passes copies order pp) fun passes => keyed provider passes.once (placings pp passes.once)
def scheme (planner : Planner) (placings : Placings copies) (bit : Bit) : Scheme.WithLinksByKey 256 (claims bit) :=
  ⟨planner.derive, fun pp => (named provider placings pp).argument, (·.kits.Kit), fun _ ρ => ρ.1, fun pp => (named provider placings pp).linking, fun pp kit => (pp.kits.kit kit).par.requests, fun pp kit => (pp.kits.kit kit).par.links, Keyed.OwnCounts.Par.turns⟩
end Rooted
end KL.Arch
