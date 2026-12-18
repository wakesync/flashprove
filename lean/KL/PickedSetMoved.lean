-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetMoved.lean: KL/PickedSetTop for the schemes of KL/ArchPickedAll, with one key for each room and score and bits in the request. -/
import KL.PickedSetTop
import KL.ArchPickedAll
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open Setting
variable {Key M G Rq Sh Room Asked Group : Type} {l : Trace 256} {ζ : ℕ → ℝ≥0∞}
theorem Overlay.Through.hidesBy {K' Rq' Sh' T : Type} {B : Argument 256 Key M G Rq} {O : Overlay B K' Rq'} {X : O.Through} {R : Relation Key M G Rq Sh} {R' : Relation K' M G Rq' Sh'} {budget budget'} {tag : _ → T} {tag'} (C : X.Carries R R' budget budget' tag tag')
    {S : Oracle 256 → Simulator B Sh} {S' : Oracle 256 → Simulator O.argument Sh'} (Y : ∀ f, X.Simulates R R' (S f) (S' f)) (h : HidesBy l R B budget S ζ) : HidesBy l R' O.argument budget' S' ζ := fun m g t V Z fair bound =>
  Below.map _ (fun f => (real_eq C fair f).1) (fun f => (ideal_eq (V := V) C fair (Y f)).1) (h m g t (X.watcher V Z) _ (fair_asker (V := V) C fair) fun _ => Drawing.down_bound _ _ _ _ _ _ (bound _))
variable {A : Argument 256 Key M G Rq} (X : Moves Key Rq Room Asked) (P : RoomKeys A X.room)
/-- The simulator draws the place, and runs the one below. -/
def Moves.setter (S : Setter A Sh) : Setter (X.argument P) Sh :=
  { S with
    start := S.start.bind fun o => .pure (o.map fun started => ((X.keys P started.1.1, started.1.2), started.2))
    prove := fun st x shown => .sample (X.draws x.1 x.2) fun r => let place := X.place x.1 x.2 r; (S.prove st (X.key place x.2, X.request x.2) shown).bind fun out => .pure ((place, out.1), out.2) }
def Moves.linkingSetter {L : Linking A} (S : L.Setter Sh) : (X.linking P L).Setter Sh := ⟨X.setter P S.toSetter, S.renew⟩
def Moves.byKeySetter {L : LinkingByKey A Group} (S : L.Setter Sh) : (X.byKey P L).Setter Sh := ⟨X.setter P S.toSetter, S.renew⟩
variable [Nonempty Asked] {X P} {R : Relation Key M G Rq Sh} {R' : Relation Room M G Asked Sh} (faithful : P.Faithful) (C : X.Carries R R')
include faithful C
theorem Moves.hidesBy {L : Linking A} {S : L.Setter Sh} {requests links turns} (h : HidesBy l R.withLinks L.argument (renewing links requests turns) (fun f => (S.at f).linked) ζ) :
    HidesBy l R'.withLinks (X.linking P L).argument (renewing links requests turns) (fun f => ((X.linkingSetter P S).at f).linked) ζ := by
  obtain ⟨any⟩ := ‹Nonempty Asked›
  have e f : (X.linkingSetter P S).at f = ⟨X.simulator P (S.at f).toSimulator, (S.at f).renew⟩ := Linking.Setter.at_eq _ (run_bind ..) (fun _ _ => rfl) (fun _ _ _ => congrArg _ (funext fun _ => run_bind ..)) fun _ => rfl
  simp only [e]; exact Overlay.Through.hidesBy (Moves.linkingCarries any faithful C Moves.tagged_renewing) (fun f => Moves.linkingSimulates any faithful C (S.at f)) h
theorem Moves.hidesByKey {L : LinkingByKey A Group} {S : L.Setter Sh} {group : Room → Group} {requests links : Group → ℕ} {turns} (h : HidesBy l R.withLinks (L.argument (group <| X.room ·)) (byGroup (group <| X.room ·) turns fun g => renewing (links g) (requests g) turns) (fun f => (S.at f).linked _) ζ) :
    HidesBy l R'.withLinks ((X.byKey P L).argument group) (byGroup group turns fun g => renewing (links g) (requests g) turns) (fun f => ((X.byKeySetter P S).at f).linked group) ζ := by
  obtain ⟨any⟩ := ‹Nonempty Asked›
  have e f : (X.byKeySetter P S).at f = ⟨X.simulator P (S.at f).toSimulator, (S.at f).renew⟩ := LinkingByKey.Setter.at_eq _ (run_bind ..) (fun _ _ => rfl) (fun _ _ _ => congrArg _ (funext fun _ => run_bind ..)) fun _ _ => rfl
  simp only [e]; exact Overlay.Through.hidesBy (Moves.linkedCarries any faithful C Moves.tagged_byGroup) (fun f => Moves.linkedSimulates any faithful C (S.at f)) h
end CommitAndProve.Preprocessing
namespace KL.Arch.Picked
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Given CommitAndProve CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Setting
open KL.Arch.Proof
variable [Lifetime]
/-- **Zero knowledge for one setup, by a simulator that reads no query.** -/
theorem OneSetup.hidesBySetting (planner : Keyed.OneSetup.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.OneSetup.Sealer asks) (rules : Keyed.OneSetup.Rules) (placings) :
    (OneSetup.scheme planner sealer rules placings).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.OneSetup.Takes pp d => let rule := rules pp takes.1.toPasses
      ((placings pp takes.1.toPasses).moves fun _ => pp.files.allows).linkingSetter (roomKeys d.1 rule) (KL.Picked.OneSetup.setter d.1 rule)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 :=
  have C pp (passes : Keyed.OneSetup.PublicParameters.Passes pp) := carriesAlike (allows := fun _ => pp.files.allows) (R := pp.relation) (R' := Arch.OneSetup.relation Arch.OneSetup.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  NamedAfter.hidesBySetting (C := Arch.OneSetup.claims _) (KL.Picked.OneSetup.Proof.few few sealer) Keyed.Once.setError_le fun _ _ _ takes =>
    ⟨⟨(KL.Picked.OneSetup.Proof.hides _ takes.1 _).1.map _, takes.1.requests.2.2⟩, fun _ le => Moves.hidesBy (faithful _ _) (C _ _) (KL.Picked.OneSetup.Proof.sets _ takes.1 _ le)⟩
/-- **The same for rooms.** -/
theorem Rooms.hidesBySetting (planner : Keyed.Rooms.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Rooms.Sealer asks) (rule : Keyed.Rooms.Rule) (placings) :
    (Rooms.scheme planner sealer rule placings).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.Rooms.Takes pp d => let bytes := d.1 takes.toAreRooms; let own := rule pp takes.toPasses
      ((placings pp takes.toPasses).moves fun ρ => (pp.room ρ).allows).linkingSetter (roomKeys bytes own) (KL.Picked.Rooms.setter takes.toPasses bytes own)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (27 * 2 ^ 47) else 1 :=
  have C pp (passes : Keyed.Rooms.PublicParameters.Passes pp) := carriesAlike (allows := fun ρ => (pp.room ρ).allows) (R := pp.relation) (R' := Arch.Rooms.relation Arch.Rooms.alone pp) (placings pp passes) (fun _ _ _ _ => holds_iff) fun _ _ => And.right
  NamedAfter.hidesBySetting (C := Arch.Rooms.claims _) (KL.Picked.Rooms.Proof.few few sealer) Keyed.Once.setError_le fun _ _ _ takes =>
    ⟨⟨(KL.Picked.Rooms.Proof.hides takes.toChecked _ _).1.map _, (le_min_iff.1 takes.requests.2).2⟩, fun _ le => Moves.hidesBy (faithful _ _) (C _ _) (KL.Picked.Rooms.Proof.sets takes.toChecked _ _ le)⟩
namespace Kits
open Keyed.SeveralKits (Planner PublicParameters)
variable {copies : ℕ} {pp : PublicParameters}
def belowSetter (passes : pp.Passes copies) (bytes : passes.beside.Seal) (rule : Keyed.Beside.Rule passes.beside) : (below passes bytes rule).linking.Setter Unit := KL.Picked.Kits.setter (J := passes.beside) bytes rule pp.key passes.standIn
def setter (passes : pp.Passes copies) (bytes : passes.beside.Seal) (rule : Keyed.Beside.Rule passes.beside) (placing : Placing Arch.Kits.room pp.relation.takes) :
    ((below passes bytes rule).moved (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys passes bytes rule)).linking.Setter Unit :=
  (placing.moves fun ρ => ((pp.kit ρ.1).room ρ.2).allows).linkingSetter (roomKeys passes bytes rule) (belowSetter passes bytes rule)
theorem sets {d} (takes : KL.Picked.Kits.Takes copies pp d) (rule) {l} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) : let bytes := d.1 takes.toAreKits
    HidesBy l pp.relation.withLinks (below takes.toPasses bytes rule).linking.argument (renewing pp.par.links pp.par.requests pp.par.turns) (fun f => ((belowSetter takes.toPasses bytes rule).at f).linked)
      fun t => if t ≤ 2 ^ 64 then copies * (9 * Lifetime.turns) / 2 ^ 160 + (Keyed.Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 5 * stuckAt l else 1 := by
  have fewer : takes.toAreKits.beside.copies ≤ copies := le_of_eq_of_le (Fin.sum_const (pp.last + 1) (pp.par.links + 1)) takes.few.2
  refine (congrArg (fun R : Relation _ _ _ _ _ => HidesBy l R.withLinks _ _ _ _) (Keyed.SeveralKits.Proof.relation_eq takes.toAreKits)).mpr ?_
  exact HidesBy.within (KL.Picked.Kits.Proof.sets (J := takes.toAreKits.beside) _ _ _ takes.toPasses.standIn takes.formed takes.rooms takes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(takes.each 0).requests.1, takes.turns⟩ le) (by unfold Keyed.Beside.plainError; gcongr)
theorem plain {d} (takes : KL.Picked.Kits.Takes copies pp d) (rule) : Coinless (2 ^ 56) (below takes.toPasses (d.1 takes.toAreKits) rule).argument.index :=
  (KL.Picked.Kits.Proof.hides (J := takes.toAreKits.beside) (d.1 takes.toAreKits) rule _ takes.toPasses.standIn takes.formed takes.rooms takes.room (fun _ => ⟨le_rfl, le_rfl⟩) ⟨(takes.each 0).requests.1, takes.turns⟩).1
attribute [local irreducible] HidesBy belowSetter KL.Picked.Kits.keyed roomKeys in
theorem setsMoved {d} (takes : KL.Picked.Kits.Takes copies pp d) (rule : Keyed.Beside.Rule takes.toPasses.beside) (placing : Placing Arch.Kits.room pp.relation.takes) {l : QueryLog} (le : l.length ≤ 2 ^ 64 + 2 * 2 ^ 56) : let bytes := d.1 takes.toAreKits
    HidesBy l (Arch.Kits.relation pp).withLinks ((below takes.toPasses bytes rule).moved (Placing.moves placing fun ρ => ((pp.kit ρ.1).room ρ.2).allows) (roomKeys takes.toPasses bytes rule)).linking.argument (renewing pp.par.links pp.par.requests pp.par.turns)
      (fun f => ((setter takes.toPasses bytes rule placing).at f).linked)
      fun t => if t ≤ 2 ^ 64 then copies * (9 * Lifetime.turns) / 2 ^ 160 + (Keyed.Indexed.Proof.most + Lifetime.turns * 2 ^ 24 : ℕ) * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + 5 * stuckAt l else 1 := by
  have k := Moves.hidesBy (faithful takes.toPasses (d.1 takes.toAreKits) rule) (carriesAlike (allows := fun ρ : Arch.Kits.Room pp => ((pp.kit ρ.1).room ρ.2).allows) (R := pp.relation) (R' := Arch.Kits.relation pp) placing (fun _ _ _ _ => holds_iff) fun _ _ => And.right) (sets takes rule le)
  exact k
attribute [local irreducible] HidesBy setter in
/-- **The same for kits.** -/
theorem hidesBySetting (planner : Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Kits.Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings) :
    (scheme planner sealer rule placings).HidesBySetting (fun pp d => NamedAfter.setterIf fun takes : KL.Picked.Kits.Takes copies pp d => setter takes.toPasses (d.1 takes.toAreKits) (rule pp takes.toPasses) (placings pp takes.toPasses))
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 :=
  NamedAfter.hidesBySetting (C := Arch.Kits.claims) (KL.Picked.Kits.Proof.few few sealer) Keyed.Beside.plainError_le fun _ _ _ takes => ⟨⟨(plain takes _).map _, takes.turns.1⟩, fun _ => setsMoved takes _ _⟩
end Kits
end KL.Arch.Picked
