-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootOwn.lean: public parameters, check and relation for kits under one root, each with its own N and links. After KL/KeyedRootPlanned, KeyedOnceRootPlanned and KeyedGRootScheme; inputs and keys are those of KL/KeyedGKits. The indexer's check is a proposition, not a program. -/
import KL.KeyedGRootScheme
import KL.KeyedGKitsSecure
noncomputable section
namespace KL.Keyed.OwnRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Claims)
open SeveralKits (Spec)
open OwnCounts (Par)
open UnderRoot (Planned)
open Keyed.Kits.Root (KitFiles)
open Quick.Run (L)
open scoped ENNReal Classical
variable [Lifetime]
/-- **Any function** that is fixed before the hash function. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
abbrev kits : OwnCounts.PublicParameters := ⟨pp.toKits, pp.spec, pp.par⟩
abbrev papers : Bond.Root := pp.twins.root (pp.twins.maker pp.root)
/-- **The model**: rows of the root that are paired with some vector of weights. -/
def Model : Type := {rows : RootRows pp.papers // ∃ weights : pp.kits.Model, Bond.Equal pp.papers.pairs (weights.1 0).1 rows.1}
/-- In each kit the weights have the tensors of the rows that the root lists. -/
def Of (rows : pp.Model) (weights : pp.kits.Model) : Prop := ∀ kit, let files := (pp.kits.kit kit).room 0
  (pp.twins.root (pp.twinOf kit)).Weighs files.schedules files.layout rows.1.1 (weights.1 kit).1
/-- **The relation of the kits**, at all weights with the tensors of the rows. -/
def relation : Relation pp.kits.Key pp.Model pp.kits.Safeguards Request Unit :=
  ⟨fun name rows safeguards request => ∀ weights, pp.Of rows weights → pp.kits.relation.holds name weights safeguards request, pp.kits.relation.takes, fun _ _ _ _ => ()⟩
/-- The masters of a ring, and klo's tests of each twin. -/
structure AreJoined : Prop extends pp.kits.AreKits where
  owns : ∀ j, pp.master (pp.owner j).1 (pp.owner j).2 = j
  stamps : ∀ i guard, let site := toStaffed.site; let other := pp.owner (pp.master i guard)
    other.2 = guard ∧ (site i).stamp guard = (site other.1).stamp guard ∧ (guard → (site i).papers.index.onWord = (site other.1).papers.index.onWord)
  owned : ∀ kit, (pp.owner (pp.master kit true)).1 = pp.keeper (pp.guardOf kit)
  joined : ∀ e, let site := toStaffed.site (pp.twins.memberOf e); let files := site.rooms.setup 0; let root := pp.twins.root e
    (root.ahead files.schedules files.layout false ()).isSome ∧ root.planned files.schedules false (site.provider.plans 0) (pp.twins.plans e) (tier (root.on files.schedules false).pair) ∧ root.beside files.schedules false Bond.zeroRequest
variable {pp} in
def AreJoined.bound (are : pp.AreJoined) (e) : let site := are.site (pp.twins.memberOf e); Bound (site.rooms.setup 0) (site.provider.plans 0) false :=
  ⟨pp.twins.root e, pp.twins.plans e, Bond.zeroRequest, (are.joined e).1, (are.joined e).2.1, (are.joined e).2.2⟩
/-- Each kit has a twin. All twins stand on one root, which lists all tensors, and pair the same places. -/
structure AreTwins : Prop extends pp.AreJoined where
  same : ∀ e, (toAreJoined.bound e).told = (toAreJoined.bound (pp.twins.maker (pp.twins.rootOf e))).told
  own : ∀ kit, pp.twins.memberOf (pp.twinOf kit) = kit
  one : ∀ e, pp.twins.rootOf e = pp.root
  pairs : ∀ e, (pp.twins.root e).pairs = (pp.twins.root (pp.twins.maker (pp.twins.rootOf e))).pairs
  listed : ∀ kit, let setup kit := (toStaffed.site kit).rooms.setup 0; let root kit := pp.twins.root (pp.twinOf kit); ListsAll (setup kit) (root kit) ∧ OneRoot (setup kit) (setup 0) (root kit) (root 0)
variable {pp} in
/-- The grove, beside any tables. -/
def AreTwins.tree (are : pp.AreTwins) (tables : are.beside.Tables) : Tree where
  last := pp.last
  masters := pp.masters
  site := are.site
  master := pp.master
  owner := pp.owner
  owns := are.owns
  alike := are.stamps
  tables := tables
  ties := ⟨pp.twins.roots, pp.twins.count, pp.twins.memberOf, pp.twins.rootOf, fun _ => false, fun e => { are.bound e with rows := (are.bound e).rows.choose, equal := (are.bound e).rows.choose_spec }, pp.twins.maker, pp.twins.makes, fun e => ⟨rfl, are.same e⟩⟩
  root := pp.root
  twinOf := pp.twinOf
  twins kit := ⟨are.own kit, are.one _, rfl⟩
  guards := pp.guards
  guardOf := pp.guardOf
  keeper := pp.keeper
  keeps := are.keeps
  owned := are.owned
  level kit := (are.alike kit).1
  under := ⟨fun _ => 0, fun kit => pp.twins.root (pp.twinOf kit), fun kit => (congrArg (fun i => TakesRoot ((are.site i).rooms.setup 0) _) (are.own kit)).mp (are.joined _).1, fun kit => (are.listed kit).2⟩
  checks kit := ⟨rfl, (are.listed kit).1⟩
  alone := ⟨fun e => ⟨rfl, are.pairs e⟩, are.one⟩
/-- **The indexer's check**: that of UnderRoot.Once.Passes, at each kit's own counts. Each request and each link is one turn. It asks that weights exist, and that no two kept files collide under BLAKE2b. -/
structure Passes (copies : ℕ) : Prop extends pp.AreTwins where
  count : pp.spec.length = pp.last + 1 ∧ pp.par.kits.length = pp.last + 1
  oneFrame : Sets.OneFrame toAreKits.beside.sets
  kept : Sets.Kept toAreKits.beside.sets
  common : toAreKits.beside.Common
  room : (toAreTwins.tree fun _ => Member.ownTables _).ring.HasRoom
  twinsKept : (toAreTwins.tree fun _ => Member.ownTables _).under.Kept
  formed : Sets.AllFormedOnce toAreKits.beside.sets
  bare : ∀ kit, (pp.twins.root (pp.twinOf kit)).papers.guard.part.near = none
  rooms : ∑ kit, ((pp.kits.kit kit).last + 1) ≤ 32
  turns : 1 ≤ pp.par.turns ∧ pp.par.turns ≤ Lifetime.turns
  few : 2 * (pp.last + 1) + pp.guards ≤ 35 ∧ ∑ kit, ((pp.kits.kit kit).par.links + 1) ≤ copies
namespace Passes
variable {pp} {copies : ℕ} (passes : pp.Passes copies)
/-- Tables and secrets for the simulator, by choice. -/
def standInKits : passes.beside.StandIn := (passes.common.standIn (fun _ _ _ _ _ => rfl) passes.oneFrame).some
def tree : Tree := passes.toAreTwins.tree passes.standInKits.tables
theorem stands : ∃ standIn : passes.tree.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn := Tree.stands (T := passes.tree) passes.standInKits.quiet passes.standInKits.tied
def standIn : passes.tree.ring.circle.Secrets := passes.stands.choose
theorem hasRoom : passes.tree.ring.HasRoom := let room := passes.room; ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩
theorem relation_eq : pp.relation = passes.tree.relation pp.kits.key := by
  rw [relation, OwnCounts.Proof.relation_eq passes.toAreKits]; rfl
theorem shaped : passes.tree.under.TwinsFormed := Tree.twinsFormed passes.formed passes.twinsKept passes.bare
end Passes
end PublicParameters
def claims : Claims := ⟨Spec, Par, PublicParameters, (·.kits.Key), PublicParameters.Model, (·.kits.Safeguards), fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩
/-- How the provider picks weights and fills its tables, at all public parameters that pass. -/
abbrev Rule (copies : ℕ) : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), passes.tree.Rule
theorem rulesExist {copies} : Nonempty (Rule copies) := ⟨fun _ passes => (Tree.someRule (T := passes.tree) (Beside.rules passes.common fun _ _ _ _ _ => rfl).1.some).some⟩
section
variable {pp : PublicParameters}
/-- Weights of the same rows give the same relation. -/
theorem holds_atWeights (are : pp.AreTwins) {rows weights} (of : pp.Of rows weights) (name safeguards request) : pp.relation.holds name rows safeguards request ↔ pp.kits.relation.holds name weights safeguards request := by
  refine ⟨(· weights of), fun right other of' => ?_⟩
  rw [OwnCounts.Proof.relation_eq are.toAreKits] at right ⊢
  exact (congrFun₂ (UnderRoot.valid_eq (are.tree fun _ => Member.ownTables _) of of' pp.kits.key name) ..).mp right
/-- Each model has weights, and all weights have a model. -/
theorem rowsAndWeights (are : pp.AreTwins) : (∀ rows, ∃ weights, pp.Of rows weights) ∧ ∀ weights, ∃ rows, pp.Of rows weights := let T := are.tree fun _ => Member.ownTables _
  ⟨fun rows => rows.2.imp fun _ => Tree.of_ofEqual (T := T) (rows := rows), fun weights => (Tree.someRows (T := T) weights).imp fun _ => Tree.of_ofEqual (T := T)⟩
end
variable {copies : ℕ} {pp : PublicParameters} (passes : pp.Passes copies)
/-- Step 7 alone, under seals that the provider brings. -/
def underSeals (root masters : List Commitment) (x : ((Tag × Bytes) × Tag × Bytes) × pp.kits.Key × (KitFiles × Bytes) × Option Keyed.Proof.Sound.Link × Request × Keyed.Proof) : CommitAndProve.OracleAlgorithm 256 Bool := let T := passes.tree
  decides (Kits.Root.checkUnderSeals (Y := Beside.outers T.beside) T.under.twinOnce (pp.kits.key x.2.1) x.1 root masters x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
/-- With BLAKE2b, klo's check of the kit's twin passes, from this digest to the root, under this tag and seal. -/
def TwinPasses (kit : pp.kits.Kit) (root own : Commitment) (bond : Bond.Given) (stamp : Tag × Bytes) : Prop := (passes.tree.under.checkOnce kit root own (bond, stamp)).evaluate blake2b = true
/-- The request is right in this room at all weights of the kit with the tensors of the root's rows, and so are the bits that the program prints for the client's slot. -/
def RightOnDigests (c : Commitment × (Fin pp.guards → Commitment)) (log : QueryLog) (kit : pp.kits.Kit) (room : (pp.kits.kit kit).Room) (client : Client) (answer : Entry.Said) : Prop :=
  let T := passes.tree; let rooms := T.beside.sets kit; let files := rooms.setup room
  ∃ rows ∈ T.extractor c.1 log, ∃ safeguard ∈ rooms.safeguardExtractor (c.2 (pp.guardOf kit)) log, ∀ weights, T.under.Of kit rows.1.1 weights → let w := Final.Rooms.Weights.at weights room
    files.ValidOutput w client.1 client.2.1 ∧ ∀ bits ∈ answer.2.bind (·.lookup (number (((L client.2.2).drop 1).take 4))), files.IsVerdict w (Final.Rooms.Safeguard.at safeguard room) client.1 client.2.1 bits
end KL.Keyed.OwnRoot
