-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnHall.lean: statement 5 for picked halls, by one simulator for all tables and all rules for the roots' rows. -/
import KL.FinalJointPicked
import KL.GluePair
import KL.GlueBands
import KL.GlueDrawn
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Seat
variable {s : Seat} {T T' g} (t : s.Tie T g) (t' : s.Tie T' g)
/-- The same root, plans and request. -/
def Tie.Like : Prop := t'.joined.root = t.joined.root ∧ t'.joined.plans = t.joined.plans ∧ t'.joined.request = t.joined.request
variable {t t'}
theorem Tie.Like.eq (k : t.Like t') : let u := t'.joined; (u.root = t.joined.root ∧ u.told = t.joined.told ∧ u.places = t.joined.places ∧ u.plansOf = t.joined.plansOf ∧ u.both = t.joined.both) ∧
    (∀ x y, u.Matches (t'.own x) y = t.joined.Matches (t.own x) y) ∧ (∀ T'', t.Like (t'.taking T'')) ∧ ∀ {x y x' y'} (a : t.joined.Matches (t.own x) y) (b : u.Matches (t'.own x') y'),
    ∃ D : Ridden p128 Bool (s.cast.S.Both s.planned × Salts), ∀ c, D.only c = bif c then u.fixed b (t'.draws ·.1) else t.joined.fixed a (t.draws ·.1) := by
  obtain ⟨_, _, _, t⟩ := t; obtain ⟨_, _, _, _, _, _, _, _, _, rows, equal⟩ := t'; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := k
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun a b => t.pair (rule := ⟨rows, equal⟩) a b _⟩
end Seat
namespace Hall
variable {G : Floor} (J : Hall G)
/-- Other tables, and twins and bonds under other rules for the roots' rows. -/
structure Other where
  tables : J.Tables
  tie : ∀ e, (J.seat (J.memberOf e)).Tie (tables _) (J.guard e)
  like : ∀ e, (J.tie e).Like (tie e)
/-- The same seats, masters, roots, twins and bonds, with them. -/
def runBy (other : J.Other) : Hall G := { J with
  tables := other.tables, tie := other.tie
  same e := by simp only [(other.like _).eq.1.2.1]; exact J.same e }
variable {J}
namespace Proof
open _root_.KL.Final.Joined Halls.Proof
variable {other : J.Other} {x : (J.runBy other).Secrets} {standIn : J.Secrets}
theorem roomBy (k : J.HasRoom) : (J.runBy other).HasRoom := by
  have t e := (other.like e).eq.1
  refine ⟨k.1, k.2, k.3, k.4, fun e => (congrArg (fun r : Bond.Root => ∀ i, (J.seat i).Apart r.papers.describe) (t e).1).mpr (k.5 e), ?_, ?_⟩ <;> simp only [joined, runBy, t]
  exacts [k.6, k.7]
theorem classesBy : J.classes = (J.runBy other).classes := by unfold classes; simp only [show (J.runBy other).seatAt = J.seatAt from funext fun | .first | .board => rfl]; rfl
variable (other standIn) in
def moved : (J.runBy other).Secrets := ⟨standIn.own, standIn.rows, fun e => ((other.like e).eq.2.1 ..).mpr (standIn.tied e)⟩
end Proof
end Hall
namespace Halls
variable {G : Floor} (J : Halls G)
abbrev Other : Type := ∀ ids, (J.hall ids).Other
/-- The same halls with other tables and rules. -/
def runBy (other : J.Other) : Halls G := { J with hall ids := (J.hall ids).runBy (other ids) }
end Halls
end KL.Final
