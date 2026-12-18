-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedHalls.lean: definitions and steps for statements 4 and 5, for picked halls under keys. After KL/FinalOwnHallSeats. -/
import KL.FinalKeyedHall
import KL.CourtUpTo
import KL.RecastChosen
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
open Beside (keyedPart)
namespace Hall
variable {G : Floor} (J : Hall G)
def seatsAdding : Recast J.tseated J.seated.Mode J.seated.Published (keyedTurns Unit).BatchFile := (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.seat i).adding) keyedPart).beside _
def addingAt : ∀ w, Recast (J.face.moded (J.TTurn w)) (J.Turn w) J.face.Published (keyedTurns Unit).BatchFile
  | .first => J.seatsAdding.showing (Sum.elim _root_.id fun _ => (fun _ => (default, []), fun _ => default, fun _ => [])) .inl
  | .board => ⟨Unit, fun _ _ => pure (), fun p _ => p, fun _ => _root_.id, _root_.id, fun _ _ => rfl, fun _ _ _ => pure (none, _root_.id), keyedPart⟩
/-- What the seats add: seals at the start, tags and the indexes' openings with each batch. -/
def adding : Recast J.tcourt J.interface.Mode J.interface.Published (keyedTurns Unit).BatchFile := (Recast.all (I := J.face) (fun i => J.addingAt (who i)) keyedPart).beside _
abbrev keyedSeated : Interface := ((keyedTurns Unit).all fun i => Option (J.seat i).Places).also ((Fin J.m → Star.Posted) × (Fin J.k → List Bytes))
abbrev keyedFace : Interface := { keyedTurns Unit with Published := J.face.Published }
abbrev keyedAsRun : Interface := (J.keyedFace.all fun i => J.Turn (who i)).also (Fin 0 → Star.Posted)
variable {J}
/-- As Hall.Ways.ServedAsRun‡, by the checks under keys. -/
def Ways.KeyedServed (ways : J.Ways) (x : J.Secrets) (hash : Hash) (view : ServiceView J.keyedAsRun) : Prop := (∃ own, ServiceView.only (I := J.keyedFace) view.without 0 = posted (I := J.keyedSeated) Sum.inl own ∧
  (∀ i, (ways i).KeyedServed (x.own i) hash (ServiceView.only (I := keyedTurns Unit) own.without i)) ∧ J.Begun hash own.published)
end Hall
namespace Halls
variable {G : Floor} (J : Halls G)
abbrev taggedFace : Interface := ownFace (Σ ids, (J.hall ids).tcourt.Mode) (Σ ids, (J.hall ids).interface.Published) ℕ
abbrev keyedAsRun : Interface := { keyedTurns Unit with Mode := J.interface.Mode, Published := J.interface.Published }
/-- A batch's file has the tag and the seal of its index. -/
abbrev keyedInterface : Interface := naming J.keyedAsRun
def addingBy (R : ∀ ids, type_of% (J.hall ids).adding) : Recast J.taggedFace J.interface.Mode J.interface.Published (keyedTurns Unit).BatchFile :=
  Recast.chosen (I := Ride.Linked Unit ℕ) R (fun ids => ((R ids).start default (fun _ => (default, .inr []), fun _ => default)).evaluate blake2b) keyedPart
/-- The picked hall adds its seats' seals, tags and openings. -/
def adding := J.addingBy fun ids => (J.hall ids).adding
variable {J} (x : J.Secrets)
namespace Crew
variable (crew : J.Crew)
def marks : Labels J.interface.Mode (Option ℕ) := { (J.runBy crew.other).classes with label m := (crew.ways m.1).labelAt (crew.secrets _) _ m.2.2 }
/-- As Crew.Served. -/
def KeyedServed (hash : Hash) (view : ServiceView J.keyedInterface) : Prop := (view.published.1 = J.pick (Hall.shownId (J := (J.runBy crew.other).hall _) view.published.2 ∘ J.named) ∧
  (crew.ways _).KeyedServed (crew.secrets _) hash (ServiceView.among (I := keyedTurns Unit) _ view.published.2 (KL.asRun view))) ∧ ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (crew.ways _).standsFor shown.2.1.1.2⟩ = shown.1
end Crew
end Halls
namespace Halls
variable {G : Floor} {J : Halls G}
namespace Keyed
open Hall.Keyed
open _root_.KL.Final.Halls.Proof (ids_eq Started ids_ask id_turned)
abbrev below [Lifetime] (x z : J.Secrets) (q : ℕ) : Limits J.taggedFace.Mode := ⟨fun m => (inner (x m.1) (z _) q).admits m.2, Lifetime.turns, q, 2 ^ 64⟩
abbrev plain [Lifetime] (x z : J.Secrets) : Limits J.interface.Mode := ⟨fun m => (Hall.Proof.inner (x m.1) (z _)).admits m.2, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
theorem keeps [Lifetime] (crew : J.Crew) (z m l) (y : J.limits.admits m l) : let m' := crew.route m l; (plain crew.secrets z).admits m' (l.map (crew.marks.tag m')) ∧ (⟨m'.1, (crew.ways _).standsFor m'.2⟩ : J.interface.Mode) = m :=
  ((crew.ways _).keeps (crew.secrets m.1) (z _) m.2 l y).imp_right (congrArg (Sigma.mk m.1))
end Keyed
end Halls
end KL.Final
