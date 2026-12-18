-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOneTable.lean: kits on one safeguard's master whose stack has no further rows. What the provers load is then the safeguard, so no premise on routines is left. -/
import KL.FinalOnceBegun
import KL.FinalRingOnceBegun
import KL.FinalJointHall
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Paths KL.Klp.Rooms HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem Spun.load_plain {p} [Big p] {S : Spun p} (plain : S.index.spare = 0) (W : S.Witnesses) (string x) : (W.load string x).2.1 = x.2.1 := by
  have b : S.toPair.bare = S.guard.shape := by rw [Pair.bare, plain]; rfl
  refine Eq.trans (clip_congr fun l hl => if_pos (b ▸ hl)) ?_
  exact (congrArg (clip · _) b).symm.trans x.2.2.1
theorem Spun.load_same {p} [Big p] {S S' : Spun p} (a : S.index.spare = 0) (b : S'.index.spare = 0) {W : S.Witnesses} {W' : S'.Witnesses} {x x'} (e : Subtype.val (Prod.snd x) = Subtype.val (Prod.snd x')) (s s') : (W.load s x).2.1 = (W'.load s' x').2.1 :=
  (load_plain a ..).trans (e.trans (load_plain b ..).symm)
namespace Final
namespace Beside
variable (J : Beside)
/-- The safeguards' stacks hold the safeguard alone. -/
def Plain : Prop := ∀ kit, ((J.sets kit).setup 0).schedules.index.spare = 0
variable {J}
/-- One vector of weights, and one table for each safeguard's master. It speaks of the provider's secrets; no program or proof tests it. -/
def OneTable (x : J.Secrets) : Prop := ∀ kit, (x kit).1.1 = (x 0).1.1 ∧ (x kit).2.1 = (x (J.keeper (J.guardOf kit))).2.1
theorem Plain.fit (plain : J.Plain) {x : J.Secrets} (one : OneTable x) {routines : Routines x} (picks : ∀ kit, (J.site kit).provider.PicksBy (routines kit)) : routines.Fit := fun i =>
  ⟨picks i, (one i).1, fun s => Spun.load_same (plain i) (by exact plain _) (one i).2 s s⟩
/-- **The number stands in klr's lines.** No program says yes to it. -/
theorem plain_ofLines {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Klp.Rooms.Line} (lined : ∀ i, ((J.sets i).setup 0).Lined (plans i) (first i) (lines i) ∧ (plans i).map Klp.Rooms.wide = some ((J.site i).provider.plans 0))
    (none : ∀ i, (lines i).guard.form.2.spare = 0) : J.Plain := fun i =>
  let ⟨⟨_, _, _, _, a, b⟩, e⟩ := lined i; (congrArg (·.form.2.spare) ((room_side _ _ _ _ _ _ _ _ _ a.read b e).1 true)).symm.trans (none i)
/-- **Such secrets exist** at any weights and any table for each master. -/
theorem Common.oneTable (common : J.Common) (asked : ∀ kit weights safeguard places requests, (J.site kit).provider.pick weights safeguard places requests = places) (weights : J.Weights) (safeguard : ∀ j, (J.sets (J.keeper j)).Safeguard) :
    ∃ safeguards : J.Safeguards, (∀ kit, (safeguards kit).1 = (safeguard (J.guardOf kit)).1) ∧ OneTable (secrets safeguards weights) := by
  obtain ⟨g, e, _, t⟩ := common.tied asked weights safeguard
  have same (a b) (h : a = b) : Subtype.val (safeguard a) = Subtype.val (safeguard b) := by cases h; rfl
  exact ⟨g, e, fun i => ⟨(t i).1, (e i).trans ((same _ _ (J.keeps _).symm).trans (e _).symm)⟩⟩
end Beside
namespace Ring
variable (J : Ring)
def Plain : Prop := ∀ i, ((J.site i).rooms.setup 0).schedules.index.spare = 0
variable {J}
/-- Kits on one master hold one vector of weights, or one table. -/
def OneTable (x : J.circle.Secrets) : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1; (x.own i).1.1 = (x.own (other false)).1.1 ∧ (x.own i).2.1 = (x.own (other true)).2.1
theorem Plain.tied (plain : J.Plain) {x : J.circle.Secrets} (one : OneTable x) : Tied x := fun i =>
  ⟨(one i).1, fun s => Spun.load_same (plain i) (by exact plain _) (one i).2 s s⟩
/-- **The number stands in klr's lines.** -/
theorem plain_ofLines {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Klp.Rooms.Line} (lined : ∀ i, ((J.site i).rooms.setup 0).Lined (plans i) (first i) (lines i) ∧ (plans i).map Klp.Rooms.wide = some ((J.site i).provider.plans 0))
    (none : ∀ i, (lines i).guard.form.2.spare = 0) : J.Plain := fun i =>
  let ⟨⟨_, _, _, _, a, b⟩, e⟩ := lined i; (congrArg (·.form.2.spare) ((room_side _ _ _ _ _ _ _ _ _ a.read b e).1 true)).symm.trans (none i)
/-- **Rules under roots** from any routines whose picks fit, and the provers of twins and bonds. -/
def Plain.rules (plain : J.Plain) {x : J.circle.Secrets} (one : OneTable x) (routine : ∀ i, Rooms.Routine (J.site i).provider.toStaff (x.own i).2 (x.own i).1) (picks : ∀ i, (J.site i).provider.PicksBy (routine i))
    (hand : ∀ e, (J.circle.tie e).bound.Hand ((routine (J.ties.memberOf e)).tables, x.own _)) (rows : ∀ e, (hand e).rows = x.rows (J.ties.rootOf e)) : Rules x :=
  ⟨routine, picks, fun i => ⟨(one i).1, fun s => Spun.load_same (plain i) (by exact plain _) (one i).2 s s⟩, hand, rows⟩
end Ring
/-- The same for the seats of a hall. -/
theorem Hall.tied_ofOneTable {G} {J : Hall G} {x : J.Secrets} (plain : ∀ i, (J.seat i).papers.index.spare = 0)
    (one : ∀ i, let other guard := (J.owner (J.master i guard)).1; (x.own i).1.1 = (x.own (other false)).1.1 ∧ (x.own i).2.1 = (x.own (other true)).2.1) : Hall.Tied x := fun i =>
  have k i : ((J.seat i).troupe (J.tables i)).S.index.spare = 0 := by have := plain i; revert this; generalize J.tables i = T; revert T; generalize J.seat i = s; cases s <;> exact fun _ => id
  ⟨(one i).1, funext fun s => Spun.load_same (k i) (k _) (one i).2 s s⟩
end Final
end KL
