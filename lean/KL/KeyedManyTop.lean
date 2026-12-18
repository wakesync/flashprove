-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManyTop.lean: the single theorem for one working copy of the weights under the safeguards of several kits. The indexer's check is a proposition, not a program. -/
import KL.KeyedMany
import KL.KeyedKits
noncomputable section
namespace KL.Keyed.ManySafeguards
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Relation Named Claims Scheme)
open SeveralKits (Spec Par)
open scoped ENNReal Classical
variable [Lifetime]
/-- What a planner gives: rooms for each kit. Each kit has a safeguard of its own. -/
structure Planned where
  last : ℕ
  rooms : Fin (last + 1) → Rooms.Planned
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
abbrev Safeguards : Type := ∀ kit, (pp.kit kit).Safeguard
abbrev Each : Prop := ∀ kit, (pp.kit kit).Passes
variable {pp} in
def Each.sets (each : pp.Each) (kit : pp.Kit) : Final.Rooms (pp.rooms kit).kinds := (each kit).rooms
variable {pp} in
/-- A keeper on the plans of the public parameters, whose copies and anchors have room. -/
def Each.Keeper (each : pp.Each) : Type := {keeper : Sets.Keeper each.sets // (∀ kit, (keeper.staff kit).first = (pp.rooms kit).first ∧ (keeper.staff kit).plans = (pp.rooms kit).plans) ∧ keeper.Renews ⟨pp.par.links, pp.par.requests⟩}
/-- **The indexer's check**: that of each kit, that the kits can share one copy, and that no two kept files collide under BLAKE2b. -/
structure Passes : Prop where
  each : pp.Each
  count : pp.spec.length = pp.last + 1 ∧ pp.par.texts.length = pp.last + 1
  kept : Sets.Kept each.sets
  keeper : Nonempty each.Keeper
  turns : pp.par.requests ≤ pp.par.turns ∧ pp.par.turns + 8 * pp.par.links ≤ 2 ^ 18
abbrev Place : Type := Σ kit, (pp.kit kit).Mode
/-- A kit, a room with places, and a class. -/
abbrev Key : Type := pp.Place × Fin 42
def key (name : pp.Key) : pp.Place × ℕ := (name.1, name.2)
/-- **At each key the relation of its kit**, on the kit's reading of the weights and on its safeguard. -/
def relation : Relation pp.Key pp.Model pp.Safeguards Request Unit := Keyed.relation pp.key (fun place weights => (pp.kit place.1).Valid place.2 (weights.1 _))
  (fun place weights safeguards => (pp.kit place.1).IsVerdict place.2 (weights.1 _) (safeguards _)) fun place => (pp.kit place.1).Admitted place.2
end PublicParameters
/-- The provider's tables, at all public parameters that pass. -/
abbrev Rule : Type := ∀ (pp : PublicParameters) (passes : pp.Passes), passes.each.Keeper
def claims : Claims := ⟨Spec, Par, PublicParameters, PublicParameters.Key, PublicParameters.Model, PublicParameters.Safeguards, fun _ => Request, fun _ => Unit, PublicParameters.relation⟩
def Planner.derive (planner : Planner) (spec : Spec) (par : Par) : PublicParameters := ⟨planner spec par, spec, par⟩
namespace Proof
variable {pp : PublicParameters} (passes : pp.Passes) (keeper : passes.each.Keeper)
theorem relation_eq : pp.relation = OneCopy.relation keeper.1 pp.key := by
  unfold PublicParameters.relation OneCopy.relation
  congr 1
  · exact funext₂ fun m _ => funext₂ fun _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(passes.each m.1).toAreRooms, v⟩⟩
  · exact funext₃ fun m _ _ => funext₃ fun _ _ _ => propext ⟨fun ⟨_, v⟩ => v, fun v => ⟨(passes.each m.1).toAreRooms, v⟩⟩
  · funext m l; unfold OneCopy.Admits; rw [(keeper.2.1 m.1).1]; rfl
end Proof
theorem rulesExist : Nonempty Rule := ⟨fun _ passes => passes.keeper.some⟩
end KL.Keyed.ManySafeguards
