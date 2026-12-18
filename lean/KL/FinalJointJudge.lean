-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointJudge.lean: statements 4 and 5 for kits under roots, with judges beside them, in one view. -/
import KL.FinalJoint
import KL.JointCourt
import KL.JointJudge
noncomputable section
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
open Compiler.Joint (Who who)
open scoped ENNReal Classical
/-- **Kits under roots and judges**; each judge has commitments of its own. -/
structure Court where
  ring : Ring
  judges : ℕ
  judge : Fin judges → Judge
  provider : ∀ j, (judge j).Provider
  budget : Fin judges → LinkBudget
namespace Court
variable (J : Court)
structure Secrets where
  kits : J.ring.circle.Secrets
  judge : ∀ j, (J.judge j).Weights × (J.judge j).Safeguard
/-- What klq says of judges. -/
def Renews : Prop := ∀ j, (J.provider j).Renews (J.budget j)
structure HasRoom : Prop where
  kits : J.ring.HasRoom
  few : J.judges ≤ 16
  renews : J.Renews
/-- A turn is the kits', a judge's, or the board's, which shows any pairs that the scheduler names. -/
abbrev Turn (w : Who J.judges) : Type := w.Turn J.ring.circle.interface.Mode Entry.Judge.Pairs fun _ => Unit
abbrev face : Interface := Compiler.Joint.anyFace J.ring.circle.interface.Published ℕ
abbrev interfaceAsRun : Interface := (J.face.all fun i => J.Turn (who i)).also (Fin 0 → Star.Posted)
abbrev interface : Interface := naming J.interfaceAsRun
def limits [Lifetime] : Limits J.interface.Mode := .all (fun i => (who i).admits J.ring.circle.limits.admits fun j => (J.provider j).limitsWithLinks.admits) Lifetime.turns (2 ^ 64) (2 ^ 64)
def node (j) := (J.provider j).node (J.budget j)
abbrev Tables : Type := (∀ i, (J.ring.site i).member.Tables) × ∀ j, (J.provider j).Tables
def taking (tables : J.Tables) : Court := { J with ring := J.ring.taking tables.1, provider j := (J.provider j).taking (tables.2 j) }
def error [Lifetime] : ℝ≥0∞ := (J.ring.copies + 1) * Lifetime.turns / 2 ^ 154 + J.judges * Lifetime.square / 2 ^ 172
def standsFor : ∀ w, J.Turn w → J.Turn w | .first => fun m => ⟨m.1, (J.ring.site _).member.standsFor m.2⟩ | .board | .other _ => id
/-- Only kits write classes. -/
def carrier : Who J.judges → Carrier Unit (Option ℕ) | .first => Member.classes | .board | .other _ => { write _ _ := id, unwrite _ := id, Clean _ _ := True, unwrite_write _ _ _ _ _ := rfl }
def classes : Carrier J.interface.Mode (Option ℕ) :=
  { write m := (J.carrier (who m.1)).write (), unwrite m := (J.carrier (who m.1)).unwrite (), Clean _ _ := True, unwrite_write m _ _ _ _ := by cases who m.1 <;> rfl }
variable {J} (x : J.Secrets)
def routeAt : ∀ w, J.Turn w → List ClientRequest → J.Turn w | .first => Circle.route x.kits | .board | .other _ => fun asked _ => asked
def route (asked : J.interface.Mode) (requests : List ClientRequest) : J.interface.Mode := ⟨asked.1, routeAt x _ asked.2 requests⟩
def Secrets.taking (tables) : (J.taking tables).Secrets := ⟨x.kits.taking tables.1, x.judge⟩
def leakAt : ∀ w, VerifiableInference.Batch (J.Turn w) → PMF ((J.Turn w × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ))
  | .first, batch => Circle.leak x.kits batch
  | .board, batch => PMF.pure ((batch.mode, batch.corrupted.map fun _ => none, none), none)
  | .other j, batch => (leakWithLinks (Judge.Provider.leakWithBits (x.judge j).2 (x.judge j).1) batch).map fun told => ((batch.mode, batch.corrupted.map fun _ => none, told.1), told.2)
/-- Each one's own leak. -/
def leak (batch : VerifiableInference.Batch J.interface.Mode) : PMF ((J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  (leakAt x _ ⟨batch.mode.2, batch.members⟩).map fun told => ((⟨batch.mode.1, told.1.1⟩, told.1.2), told.2)
end Court
end KL.Final
