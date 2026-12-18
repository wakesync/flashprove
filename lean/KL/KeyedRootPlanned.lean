-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootPlanned.lean: public parameters, check and relation for kits under one root. Inputs, keys and safeguards are those of KL/KeyedKits. The indexer's check is a proposition, not a program. -/
import KL.KeyedRootRules
import KL.KeyedRootTwins
import KL.KeyedKits
noncomputable section
namespace KL.Keyed.UnderRoot
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Claims)
open SeveralKits (Spec Par)
open scoped ENNReal Classical
variable [Lifetime]
/-- What a planner gives: the kits, all masters, and twins with the texts of the root. -/
structure Planned extends toKits : SeveralKits.Planned where
  masters : ℕ
  master : Fin (last + 1) → Bool → Fin masters
  owner : Fin masters → Fin (last + 1) × Bool
  twins : Final.Twins (last + 1)
  root : Fin twins.roots
  twinOf : Fin (last + 1) → Fin twins.count
/-- **Any function** that is fixed before the hash function. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
abbrev kits : SeveralKits.PublicParameters := ⟨pp.toKits, pp.spec, pp.par⟩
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
/-- **The indexer's check**: that of the kits under keys, with the room of a ring, and the twins. It asks that weights exist, and that no two kept files collide under BLAKE2b. -/
structure Passes (copies : ℕ) : Prop extends pp.AreTwins where
  count : pp.spec.length = pp.last + 1 ∧ pp.par.texts.length = pp.last + 1
  oneFrame : Sets.OneFrame toAreKits.beside.sets
  kept : Sets.Kept toAreKits.beside.sets
  common : toAreKits.beside.Common
  room : (toAreTwins.tree fun _ => Member.ownTables _).ring.HasRoom
  twinsKept : (toAreTwins.tree fun _ => Member.ownTables _).under.Kept
  formed : Sets.AllFormed toAreKits.beside.sets
  rooms : ∑ kit, ((pp.kits.kit kit).last + 1) ≤ 32
  /-- Each request and each link is counted once for each kit. -/
  turns : pp.par.requests ≤ pp.par.turns ∧ pp.par.turns * (pp.last + 1) ≤ Lifetime.turns
  few : 2 * (pp.last + 1) + pp.guards ≤ 36 ∧ (pp.last + 1) * (pp.par.links + 1) ≤ copies
namespace Passes
variable {pp} {copies : ℕ} (passes : pp.Passes copies)
/-- Tables and secrets for the simulator, by choice. -/
def standInKits : passes.beside.StandIn := (passes.common.standIn (fun _ _ _ _ _ => rfl) passes.oneFrame).some
def tree : Tree := passes.toAreTwins.tree passes.standInKits.tables
theorem stands : ∃ standIn : passes.tree.ring.circle.Secrets, standIn.Quiet ∧ Ring.Tied standIn := Tree.stands (T := passes.tree) passes.standInKits.quiet passes.standInKits.tied
def standIn : passes.tree.ring.circle.Secrets := passes.stands.choose
theorem hasRoom : passes.tree.ring.HasRoom := let room := passes.room; ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩
theorem relation_eq : pp.relation = passes.tree.relation pp.kits.key := by
  rw [relation, SeveralKits.Proof.relation_eq passes.toAreKits]; rfl
end Passes
end PublicParameters
def claims : Claims := ⟨Spec, Par, PublicParameters, (·.kits.Key), PublicParameters.Model, (·.kits.Safeguards), fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩
/-- How the provider picks weights and fills its tables, at all public parameters that pass. -/
abbrev Rule (copies : ℕ) : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), passes.tree.Rule
theorem rulesExist {copies} : Nonempty (Rule copies) := ⟨fun _ passes => (Tree.someRule (T := passes.tree) (Beside.rules passes.common fun _ _ _ _ _ => rfl).1.some).some⟩
end KL.Keyed.UnderRoot
