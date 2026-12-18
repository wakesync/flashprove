-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedCourt.lean: definitions and steps for statements 4 and 5 under keys, for kits under roots, with judges beside them, in one view. After KL/FinalOwnCourtRoutine. -/
import KL.FinalOwnCourtRoutine
import KL.FinalRingKeyed
import KL.FinalKeyedJudgeServe
import KL.FinalKeyedShown
import KL.CourtUpTo
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who)
open scoped ENNReal Classical
namespace Court
variable (J : Court)
/-- Kits and judges have the form that keys ask. -/
def Formed : Prop := J.ring.Formed ∧ ∀ j, (J.judge j).Formed
abbrev TaggedTurn (w : Who J.judges) : Type := w.Turn J.ring.taggedFace.Mode Entry.Judge.Pairs fun _ => Unit × Tag
abbrev taggedFace : Interface := (J.face.all fun i => J.TaggedTurn (who i)).also (Fin 0 → Star.Posted)
abbrev keyedFace : Interface := J.face.as Unit J.face.Published (keyedTurns Unit).BatchFile
abbrev keyedInterfaceAsRun : Interface := (J.keyedFace.all fun i => J.Turn (who i)).also (Fin 0 → Star.Posted)
/-- Kits and judges add seals, tags and openings. The board has no index. -/
def addingAt : ∀ w, Recast (J.face.moded (J.TaggedTurn w)) (J.Turn w) J.face.Published (keyedTurns Unit).BatchFile
  | .first => J.ring.adding.showing (Sum.elim id default) Sum.inl
  | .board => ⟨Unit, fun _ _ => pure (), fun files _ => files, fun _ => id, id, fun _ _ => rfl, fun _ _ _ => pure (none, id), Beside.keyedPart⟩
  | .other j => ((J.judge j).adding.withLinks _).showing (Sum.elim default id) Sum.inr
def adding : Recast J.taggedFace J.interface.Mode J.interface.Published (keyedTurns Unit).BatchFile := (Recast.all (I := J.face) (fun i => J.addingAt (who i)) Beside.keyedPart).also _
variable {J} (x : J.Secrets)
def labelAt : ∀ w, J.Turn w → ClientRequest → Option ℕ | .first => (Ring.Proof.labels x.kits).label | .board | .other _ => fun _ _ => none
def labels : Labels J.interface.Mode (Option ℕ) := { J.classes with label m := labelAt x _ m.2 }
end Court
namespace Ring.Keyed
open Ring.Proof Compiler.Joint
variable {J : Ring} (formed : J.Formed) {x : J.circle.Secrets}
include formed
theorem quietly (quiet : x.Quiet) (i m) : (J.staff i).troupe.Fits (x.own i) m [] := have _ := formed; Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (nothing _)
end Ring.Keyed
namespace Court.Keyed
open Compiler.Joint
variable {J : Court} (x : J.Secrets)
abbrev tagsTake (w : Who J.judges) : J.TaggedTurn w → List ClientRequest → Prop :=
  w.admits (fun m l => m.2.elim (l = []) ((J.ring.staff m.1).tagged.Fits (x.kits.own _) · l)) fun j m l => m.elim (l = []) fun _ => l.length ≤ (J.judge j).schedules.slots
abbrev plainTake (w : Who J.judges) : J.Turn w → List ClientRequest → Prop :=
  w.admits (fun m => ((Ring.Proof.sites x.kits x.kits).node m.1).takes m.2) fun j m l => m.elim (l = []) fun _ => l.length ≤ (J.judge j).schedules.slots
abbrev tags [Lifetime] (q : ℕ) : Limits J.taggedFace.Mode := .all (fun i => tagsTake x (who i)) Lifetime.turns q (2 ^ 64)
abbrev plain [Lifetime] : Limits J.interface.Mode := .all (fun i => plainTake x (who i)) Lifetime.turns (2 ^ 64) (2 ^ 64)
abbrev tagAt (w m r) := (J.carrier w).write () (labelAt x w m r) r
/-- What is told below classes and picks. -/
def tellsAt : ∀ w, VerifiableInference.Batch (J.Turn w) → PMF (Option (List Bool × List ℕ) × Option (List ℕ))
  | .first => leakOfAll fun i => ((Ring.Proof.sites x.kits x.kits).node i).leak (x.kits.own i) | .board => fun _ => PMF.pure (none, none) | .other j => leakWithLinks (Judge.Provider.leakWithBits (x.judge j).2 (x.judge j).1)
theorem keeps [Lifetime] (m l) (y : J.limits.admits m l) : (plain x).admits (route x m l) (l.map ((labels x).tag (route x m l))) ∧ (⟨(route x m l).1, J.standsFor _ (route x m l).2⟩ : J.interface.Mode) = m :=
  have kept : ∀ (w : Who J.judges) m l, w.admits J.ring.circle.limits.admits (fun j => (J.provider j).limitsWithLinks.admits) m l → let m' := routeAt x w m l; plainTake x w m' (l.map (tagAt x w m')) ∧ J.standsFor w m' = m := fun
    | .first => Ring.Proof.keeps _ _ | .board => fun _ _ a => ⟨List.map_eq_nil_iff.2 a, rfl⟩
    | .other _ => fun | none, _, a => ⟨List.map_eq_nil_iff.2 a, rfl⟩ | some _, _, a => ⟨(List.length_map _).trans_le a, rfl⟩
  (kept _ m.2 l y).imp_right (congrArg (Sigma.mk m.1))
theorem leak_eq : leak x = routedLeak (I := J.keyedInterfaceAsRun) (route x) ((labels x).leak (leakOfAll fun i => tellsAt x (who i))) := funext fun b => by
  have leaks : ∀ w b, leakAt x w b = let m := routeAt x w b.mode (b.members.map (·.1)); (tellsAt x w ⟨m, b.members.map fun r => (tagAt x w m r.1, r.2)⟩).map fun y => ((m, b.corrupted.map (labelAt x w m), y.1), y.2) := fun
    | .first, b => (congrFun (Ring.Proof.leak_eq x.kits x.kits) b).trans (PMF.map_comp ..)
    | .board, _ => Eq.symm (PMF.pure_map _ (none, none))
    | .other j, ⟨m, l⟩ => congrArg (fun u => (leakWithLinks _ ⟨m, u⟩).map _) (List.map_id' l).symm
  rw [leak, leaks]; exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
variable {x} (formed : J.Formed)
include formed
variable (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).Secrets}
include room quiet stands
omit room quiet stands formed
variable (J) in
def taggedPasses : ∀ w, J.TaggedTurn w → Unit → List Bool → Option (List Bool × List ℕ)
  | .first => fun m _ c => m.2.map fun _ => (c, List.range c.length) | .board => fun _ _ _ => none | .other _ => fun m _ c => m.map fun _ => (c, List.range c.length)
end Court.Keyed
end KL.Final
