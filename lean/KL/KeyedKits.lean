-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKits.lean: several kits of rooms on one commitment to the weights as a preprocessing commit-and-prove argument with links. A key names a kit, a room, places in it and a class.
Kits may compute different functions of the one vector, and each key has the function of its room. The indexer's check is a proposition, not a program. -/
import KL.KeyedKitsSound
import KL.KeyedKitsServes
import KL.KeyedKitsHidden
noncomputable section
namespace KL.Keyed.SeveralKits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Named Claims Scheme)
open OneSetup (Pinned)
open scoped ENNReal Classical
variable [Lifetime]

/-! ## Steps 1 and 2 -/

/-- The spec's text for each kit. -/
abbrev Spec : Type := List OneSetup.Spec
/-- The parameters' text for each kit; N and the most links, as for one setup; and the most requests and links in all. -/
structure Par where
  texts : List String
  (requests links turns : ℕ)
/-- What a planner gives: rooms for each kit, and the masters of their safeguards. -/
structure Planned where
  (last guards : ℕ)
  rooms : Fin (last + 1) → Rooms.Planned
  guardOf : Fin (last + 1) → Fin guards
  keeper : Fin guards → Fin (last + 1)
/-- **Any function** that is fixed before the hash function. Its own hashing isn't counted. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
abbrev Kit : Type := Fin (pp.last + 1)
/-- A kit is rooms as in KL/KeyedRooms, under its own texts. -/
def kit (kit : pp.Kit) : Rooms.PublicParameters := ⟨pp.rooms kit, pp.spec.getD kit ⟨[], []⟩, pp.par.texts.getD kit "", pp.par.requests, pp.par.links⟩
/-- One vector, as the weights of each kit. -/
def Model : Type := {weights : ∀ kit, (pp.kit kit).Weights // ∀ kit, (weights kit).1 = (weights 0).1}
/-- One vector for each master, as the safeguard of each kit on it. -/
def Safeguards : Type := {safeguards : ∀ kit, (pp.kit kit).Safeguard // ∀ kit, (safeguards kit).1 = (safeguards (pp.keeper (pp.guardOf kit))).1}
structure Staffed : Prop where
  each : ∀ kit, (pp.kit kit).Passes
  weights : Nonempty pp.Model
variable {pp} in
/-- A kit with the staff that the public parameters name. It proves where it is asked. -/
def Staffed.site (staffed : pp.Staffed) (kit : pp.Kit) : Site := let own := staffed.each kit
  ⟨own.rooms, (own.staff (staffed.weights.map (·.1 kit))).asAsked, ⟨pp.par.links, pp.par.requests⟩⟩
/-- The fields of KL.Final.Beside. -/
structure AreKits : Prop extends pp.Staffed where
  keeps : ∀ master, pp.guardOf (pp.keeper master) = master
  alike : ∀ kit, let site := toStaffed.site; let other := site (pp.keeper (pp.guardOf kit))
    (site kit).stamp false = (site 0).stamp false ∧ (site kit).stamp true = other.stamp true ∧ (site kit).papers.index.onWord = other.papers.index.onWord
variable {pp} in
def AreKits.beside (are : pp.AreKits) : Final.Beside := ⟨pp.last, pp.guards, are.site, pp.guardOf, pp.keeper, are.keeps, are.alike⟩
/-- **The indexer's check**: that of each kit, and that the kits can stand on common masters. It asks that weights exist, and that no two kept files collide under BLAKE2b.
The privacy error reads a bound on the working copies of all kits, first and renewed. -/
structure Passes (copies : ℕ) : Prop extends pp.AreKits where
  count : pp.spec.length = pp.last + 1 ∧ pp.par.texts.length = pp.last + 1
  oneFrame : Sets.OneFrame toAreKits.beside.sets
  kept : Sets.Kept toAreKits.beside.sets
  common : toAreKits.beside.Common
  room : toAreKits.beside.HasRoom
  /-- Each request and each link is counted once for each kit. -/
  turns : pp.par.requests ≤ pp.par.turns ∧ pp.par.turns * (pp.last + 1) ≤ Lifetime.turns
  few : pp.guards ≤ 16 ∧ (pp.last + 1) * (pp.par.links + 1) ≤ copies

/-! ## The relation -/

abbrev Place : Type := Σ kit, (pp.kit kit).Mode
/-- A kit, a room with places, and a class. -/
abbrev Key : Type := pp.Place × Fin 42
def key (name : pp.Key) : pp.Place × ℕ := (name.1, name.2)
/-- **At each key the relation of its kit**, on the kit's reading of the secrets. -/
def relation : Relation pp.Key pp.Model pp.Safeguards Request Unit := Keyed.relation pp.key (fun place weights => (pp.kit place.1).Valid place.2 (weights.1 _))
  (fun place weights safeguards => (pp.kit place.1).IsVerdict place.2 (weights.1 _) (safeguards.1 _)) fun place => (pp.kit place.1).Admitted place.2
end PublicParameters

/-! ## The scheme -/

variable {copies : ℕ}
namespace PublicParameters.Passes
variable {pp : PublicParameters} (passes : pp.Passes copies)
/-- Tables and secrets for the simulator, by choice. -/
def standIn : passes.beside.StandIn := (passes.common.standIn (fun _ _ _ _ _ => rfl) passes.oneFrame).some
end PublicParameters.Passes
variable (copies) in
/-- How the provider fills its tables, at all public parameters that pass. -/
abbrev Rule : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), Beside.Rule passes.beside
def claims : Claims := ⟨Spec, Par, PublicParameters, PublicParameters.Key, PublicParameters.Model, PublicParameters.Safeguards, fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩

namespace Proof
open CommitAndProve.Preprocessing
variable {pp : PublicParameters} (passes : pp.Passes copies)
theorem relation_eq (are : pp.AreKits) : pp.relation = Beside.relation are.beside pp.key := by
  unfold PublicParameters.relation Beside.relation
  congr 1
  · exact funext₂ fun m _ => funext₂ fun _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
  · exact funext₃ fun m _ _ => funext₃ fun _ _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(are.each m.1).toAreRooms, v⟩⟩
end Proof
theorem rulesExist : Nonempty (Rule copies) := ⟨fun _ passes => (Beside.rules passes.common fun _ _ _ _ _ => rfl).1.some⟩
omit [Lifetime] in
/-- A right request is right at its kit, in the terms of KL/KeyedRooms. -/
theorem holds_atKit {pp : PublicParameters} (kit : pp.Kit) (mode scoreClass) (request : Request) : (pp.relation.takes (⟨kit, mode⟩, scoreClass) request ↔ (pp.kit kit).relation.takes (mode, scoreClass) request) ∧
    ∀ weights safeguards, pp.relation.holds (⟨kit, mode⟩, scoreClass) weights safeguards request ↔ (pp.kit kit).relation.holds (mode, scoreClass) (weights.1 kit) (safeguards.1 kit) request := ⟨.rfl, fun _ _ => .rfl⟩
open Klp.Rooms in
/-- **Not empty**, behind klv's keep of each room with the tie, klr's yeses on each kit and klr beside. -/
theorem checkers_givePasses {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit)) (pinned : ∀ kit, (sets kit).Room → Pinned) (spec : Fin (last + 1) → Dsl.Files) (parameters : Fin (last + 1) → String)
    (read : ∀ kit i, let own := pinned kit i; ((sets kit).setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement (spec kit) (parameters kit)).isSome)
    {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Line} (runs : ∀ kit i, let files := (sets kit).files i; let own := pinned kit i
      room files.certificates files.oneTimeNames files.batchNames (plans kit i) (first kit i) (some own.statement) own.tokens own.pin own.texts = some (lines kit i))
    (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit))) {links : ℕ} (yes : beside (List.ofFn fun kit => (lines kit 0, links)))
    (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (masters : Final.Beside.Masters sets (lines · 0)) (fewMasters : masters.count ≤ 16) :
    ∃ checked : ∀ kit, (sets kit).Room → Scrolls, (∀ kit i, (plans kit i).map Klp.Rooms.wide = some (checked kit i)) ∧ (∀ kit, 2 ^ 13 ≤ (lines kit 0).serves ∧ 1 ≤ (lines kit 0).links) ∧
      ∀ requests turns, 1 ≤ requests → (∀ kit, requests ≤ min (lines kit 0).serves (2 ^ 15)) → requests ≤ turns → turns * (last + 1) ≤ Lifetime.turns →
        let pp : PublicParameters := ⟨⟨last, masters.count, fun kit => let rooms := sets kit; ⟨rooms.last, kinds kit, pinned kit, rooms.files, rooms.further, checked kit, first kit⟩, masters.of, masters.keeper⟩,
          List.ofFn spec, List.ofFn parameters, requests, links, turns⟩
        pp.Passes ((last + 1) * (links + 1)) ∧ (Nonempty pp.Safeguards ∧ ∀ kit, ¬first kit 0) ∧ ∀ kit i, ∃ places,
          (¬first kit i → ∀ (scoreClass : Fin 42) (request : Request), ((pp.kit kit).room i).WellFormed (scoreClass :: request.words) request.reply → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request) ∧ ∀ weights safeguards,
          (∀ scoreClass, ∃ request, request.bits.isSome ∧ pp.relation.holds (⟨kit, i, places⟩, scoreClass) weights safeguards request ∧ (¬first kit i → pp.relation.takes (⟨kit, i, places⟩, scoreClass) request)) ∧
          ∃ request : Request, request.bits = none ∧ ((pp.kit kit).room i).WellFormed (0 :: request.words) request.reply ∧ ¬pp.relation.holds (⟨kit, i, places⟩, 0) weights safeguards request := by
  have lined kit i : ((sets kit).setup i).Lined (plans kit i) (first kit i) (lines kit i) := ⟨_, _, _, _, (read kit i).1, runs kit i⟩
  obtain ⟨one, ⟨w⟩⟩ : Sets.OneFrame sets ∧ Nonempty (Sets.Weights sets) := let ⟨_, _, _, k, _⟩ := Final.Beside.checkedOnMasters sets lined fit (fun _ => ⟨links, 0⟩) (fun _ => Nat.zero_le _) yes free kept masters; ⟨k.1, k.2.2.2.2⟩
  choose checked planned sized _ each using fun kit => Rooms.checker_givesPasses (sets kit) (pinned kit) (spec kit) (parameters kit) (read kit) (runs kit) (fit kit) ⟨w.1 kit⟩
  refine ⟨checked, planned, sized, fun requests turns some few le all => ?_⟩; intro pp
  have linked kit : links ≤ min (lines kit 0).links (2 ^ 15) := ((of_decide_eq_true yes).2 _ (List.mem_ofFn.2 ⟨kit, rfl⟩)).1
  replace each kit := each kit requests links some (le_min (le_min_iff.1 (few kit)).1 ((le_min_iff.1 (few kit)).2.trans (by have := Lifetime.least; omega))) (linked kit)
  have e kit : pp.kit kit = ⟨⟨_, kinds kit, pinned kit, (sets kit).files, (sets kit).further, checked kit, first kit⟩, spec kit, parameters kit, requests, links⟩ := by
    have at' {α : Type} {d : α} (f : Fin (last + 1) → α) : (List.ofFn f).getD kit d = f kit := by rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos kit.2]; rfl
    exact congrArg₂ (fun a b => (⟨_, a, b, requests, links⟩ : Rooms.PublicParameters)) (at' spec) (at' parameters)
  have passes kit : (pp.kit kit).Passes := e kit ▸ (each kit).1
  have staffed : pp.Staffed := ⟨passes, ⟨w⟩⟩
  have frames i j (e : masters.of i = masters.of j) : ((sets i).files 0).schedules.guard.frame = ((sets j).files 0).schedules.guard.frame := masters.alike.elim (fun own => own e ▸ rfl) fun y => y.1 i j e
  obtain ⟨alike, room⟩ := Final.Beside.checked staffed.site masters.of masters.keeper masters.keeps frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩) few yes
  have are : pp.AreKits := ⟨staffed, masters.keeps, alike⟩
  have common : are.beside.Common := masters.alike.elim (Final.Beside.common_ofOwn (J := are.beside)) fun y =>
    Final.Beside.common_ofLines (J := are.beside) frames (first := (first · 0)) (fun kit => ⟨lined kit 0, planned kit 0⟩) y.2.1 y.2.2
  refine ⟨⟨are, ⟨List.length_ofFn, List.length_ofFn⟩, one, kept, common, room, ⟨le, all⟩, fewMasters, le_rfl⟩, ⟨⟨(Beside.spread common fun _ => (are.beside.site _).provider.tables.blank).choose⟩, fun kit => (Final.Rooms.Proof.sizes (passes kit).planned).1⟩, fun kit i => ?_⟩
  obtain ⟨places, takes, right⟩ := ((each kit).2 i).2
  refine ⟨places, takes, fun w s => ?_⟩
  obtain ⟨yes, request, a, b, wrong⟩ := right (w.1 kit) (s.1 kit)
  have is := (passes kit).toAreRooms; have is' := (each kit).1.toAreRooms
  exact ⟨fun c => let ⟨request, a, ⟨⟨_, valid⟩, verdict⟩, b⟩ := yes c; ⟨request, a, ⟨⟨is, valid⟩, fun bits m => ⟨is, (verdict bits m).2⟩⟩, b⟩, request, a, b, fun ⟨⟨_, valid⟩, verdict⟩ => wrong ⟨⟨is', valid⟩, fun bits m => ⟨is', (verdict bits m).2⟩⟩⟩
end KL.Keyed.SeveralKits
