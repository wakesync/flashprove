-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKits.lean: kits on one commitment to the weights, each with its own N and links, as a scheme with links by key. After KL/KeyedKits and KL/KeyedOnceKitsSealed; planned rooms, rules, argument and extractor are theirs. -/
import KL.KeyedGKitsSteps
import KL.KeyedOnceKitsSealed
noncomputable section
namespace KL.Keyed.OwnCounts
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation NamedByKey Claims Scheme)
open SeveralKits (Spec Planned)
open scoped ENNReal Classical
variable [Lifetime]

/-! ## Steps 1 and 2 -/

/-- For each kit the parameters' text, N and the most links, as for one setup; and the most requests and links of all kits together, which may be fewer than a kit's N. -/
structure Par where
  kits : List OneSetup.Par
  turns : ℕ
/-- **Any function** that is fixed before the hash function. Its own hashing isn't counted. -/
abbrev Planner : Type := Spec → Par → Planned
structure PublicParameters extends Planned where
  spec : Spec
  par : Par
namespace PublicParameters
variable (pp : PublicParameters)
abbrev Kit : Type := Fin (pp.last + 1)
/-- A kit is rooms as in KL/KeyedRooms, under its own texts and counts. -/
def kit (kit : pp.Kit) : Rooms.PublicParameters := ⟨pp.rooms kit, pp.spec.getD kit ⟨[], []⟩, pp.par.kits.getD kit ⟨"", 0, 0⟩⟩
/-- One vector, as the weights of each kit. -/
def Model : Type := {weights : ∀ kit, (pp.kit kit).Weights // ∀ kit, (weights kit).1 = (weights 0).1}
/-- One vector for each master, as the safeguard of each kit on it. -/
def Safeguards : Type := {safeguards : ∀ kit, (pp.kit kit).Safeguard // ∀ kit, (safeguards kit).1 = (safeguards (pp.keeper (pp.guardOf kit))).1}
structure Staffed : Prop where
  each : ∀ kit, (pp.kit kit).Passes
  weights : Nonempty pp.Model
variable {pp} in
/-- A kit with the staff that the public parameters name, and its own budget. It proves where it is asked. -/
def Staffed.site (staffed : pp.Staffed) (kit : pp.Kit) : Site := let own := staffed.each kit
  ⟨own.rooms, (own.staff (staffed.weights.map (·.1 kit))).asAsked, ⟨(pp.kit kit).par.links, (pp.kit kit).par.requests⟩⟩
/-- The fields of KL.Final.Beside. -/
structure AreKits : Prop extends pp.Staffed where
  keeps : ∀ master, pp.guardOf (pp.keeper master) = master
  alike : ∀ kit, let site := toStaffed.site; let other := site (pp.keeper (pp.guardOf kit))
    (site kit).stamp false = (site 0).stamp false ∧ (site kit).stamp true = other.stamp true ∧ (site kit).papers.index.onWord = other.papers.index.onWord
variable {pp} in
def AreKits.beside (are : pp.AreKits) : Final.Beside := ⟨pp.last, pp.guards, are.site, pp.guardOf, pp.keeper, are.keeps, are.alike⟩
/-- **The indexer's check**: that of Keyed.Once.Kits.Passes, at each kit's own counts. Each request and each link is one turn, and the copies are the kits' first copies and links. -/
structure Passes (copies : ℕ) : Prop extends pp.AreKits where
  count : pp.spec.length = pp.last + 1 ∧ pp.par.kits.length = pp.last + 1
  oneFrame : Sets.OneFrame toAreKits.beside.sets
  kept : Sets.Kept toAreKits.beside.sets
  common : toAreKits.beside.Common
  room : toAreKits.beside.HasRoom
  turns : 1 ≤ pp.par.turns ∧ pp.par.turns ≤ Lifetime.turns
  few : pp.guards ≤ 16 ∧ ∑ kit, ((pp.kit kit).par.links + 1) ≤ copies
  formed : Sets.AllFormedOnce toAreKits.beside.sets
  rooms : ∑ kit, ((pp.kit kit).last + 1) ≤ 32

/-! ## The relation -/

abbrev Place : Type := Σ kit, (pp.kit kit).Mode
/-- A kit, a room with places, and a class. -/
abbrev Key : Type := pp.Place × Fin 42
def key (name : pp.Key) : pp.Place × ℕ := (name.1, name.2)
def kitOf (name : pp.Key) : pp.Kit := name.1.1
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
def keyed (rule : Beside.Rule passes.beside) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := let J := passes.beside
  (Beside.outers J).namedByKit rule.onceProvider pp.key (Beside.index J (Beside.roomOf pp.key)) (Sets.extractor J.sets) (Beside.safeguardsExtractor J) (Beside.onceInner passes.standIn) Lifetime.turns
end PublicParameters.Passes
variable (copies) in
/-- How the provider fills its tables, at all public parameters that pass. -/
abbrev Rule : Type := ∀ (pp : PublicParameters) (passes : pp.Passes copies), Beside.Rule passes.beside
def named (rule : Rule copies) (pp : PublicParameters) : NamedByKey 256 pp.Key pp.Model pp.Safeguards Request Unit pp.Kit := .ifPasses (pp.Passes copies) fun passes => passes.keyed (rule pp passes)
def claims : Claims := ⟨Spec, Par, PublicParameters, PublicParameters.Key, PublicParameters.Model, PublicParameters.Safeguards, fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩
end KL.Keyed.OwnCounts
