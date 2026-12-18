-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceCourt.lean: statements 4 and 5 under all keys for kits under roots, with judges beside them, in one view. After KL/FinalKeyedCourt. -/
import KL.FinalKeyedCourt
import KL.FinalRingOnceShown
import KL.FinalStarOnce
import KL.FinalOnceJudgeServe
import KL.RecastAlongside
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference
open Compiler.Joint (Who who)
open scoped ENNReal Classical
namespace Judge
variable (judge : Judge) (tags : Bool → Bytes)
abbrev namesAt : Names judge.kernel.Mode := judge.kernel.ownNames.stamped tags
abbrev kernelAt : Spun p128 := judge.kernel.under (judge.namesAt tags) judge.schedules.describe.length
variable {judge} in
def Routine.under {plans s w} (routine : Routine judge plans s w) (budget : LinkBudget) : Service (turnsAt (Unit × Tag)) := let H := plans.plans judge.schedules.pair; let trees := max judge.kernel.forest judge.kernel.atLink.forest; let n := judge.schedules.describe.length
  ((judge.kernel.dressedTagged H routine.tables ((), someTag) trees (judge.namesAt tags) n).linkingService (judge.kernel.laterTagged H routine.tables (plans.links judge.schedules.pair) ((), someTag) trees (judge.namesAt tags) n) (w, s)).within budget
abbrev stampingBy (made : Stamps) := let x := judge.stamped made; let n := judge.schedules.describe.length
  (judge.kernel.sealingAt x n judge.schedules.indexFrame).stamped (judge.kernel.indexingAt x n judge.schedules.indexFrame ()) (.refl _) ℕ (judge.outer.stamp made)
end Judge
namespace Court
variable (J : Court)
/-- The one-time programs of kits and judges. -/
abbrev Program : Type := (Fin J.ring.n × Bool) ⊕ Fin J.judges × Bool
def indexes : Indexes p128 J.Program := ⟨J.ring.indexes.all.map Sum.inl ++ ((List.finRange J.judges).product [false, true]).map Sum.inr,
  Sum.elim J.ring.indexes.system fun y => Guarded.stack (J.judge y.1).kernel y.2, Sum.elim J.ring.indexes.frame fun y => (J.judge y.1).onceFrame y.2⟩
/-- Kits and judges have the form that keys ask, and a frame names one index. -/
def FormedOnce : Prop := ((∀ i, (J.ring.site i).rooms.FormedOnce) ∧ ∀ j, (J.judge j).FormedOnce) ∧
  ∀ y z, let N := J.indexes; N.has y → N.has z → N.frame y = N.frame z → (N.system y).OneIndex (N.system z)
abbrev Made : Type := J.Program → Indexed Tag
/-- **The first step**: kits and judges make the indexes of their one-time programs. -/
def making : DeterministicOracleAlgorithm J.Made := do
  let kits ← J.ring.making
  let judges ← DeterministicOracleAlgorithm.each fun j => (J.judge j).outer.make
  pure (Sum.elim (Function.uncurry kits) (Function.uncurry judges))
/-- The start also shows the tags and seals. -/
abbrev onceInterfaceAsRun : Interface := { J.keyedInterfaceAsRun with Published := J.interface.Published × (J.Program → Tag × Bytes) }
abbrev onceInterface : Interface := naming J.onceInterfaceAsRun
variable {J}
def stampingAt (made : J.Made) : ∀ w, Recast (J.face.moded (J.TaggedTurn w)) (J.Turn w) J.face.Published (keyedTurns Unit).BatchFile
  | .first => (Ring.stamping fun i g => made (.inl (i, g))).showing (Sum.elim id default) Sum.inl
  | .board => J.addingAt .board
  | .other j => (((J.judge j).stampingBy fun g => made (.inr (j, g))).withLinks _).showing (Sum.elim default id) Sum.inr
def stamping (made : J.Made) : type_of% J.adding := (Recast.all (I := J.face) (fun i => stampingAt made (who i)) Beside.keyedPart).alongside pure
theorem back (made : J.Made) : (stamping made).back = J.adding.back := funext fun m => congrArg (Sigma.mk m.1) (congrFun ((show ∀ w, (stampingAt made w).back = (J.addingAt w).back from fun | .first | .board | .other _ => rfl) _) m.2)
variable (J) in
/-- All add the openings of their one-time indexes to their first files; kits and judges add seals, tags and openings to the files of their batches. -/
def addingOnce : Recast (J.taggedFace.also J.Made) J.interface.Mode J.onceInterfaceAsRun.Published (keyedTurns Unit).BatchFile :=
  Recast.behind stamping _ Beside.keyedPart back fun made published => (published, fun y => ((made y).tag, (made y).sealed))
section
variable (t : J.Program → Bytes)
def nodeAt (j : Fin J.judges) : Star.Node ℕ := let P := J.provider j; ((J.judge j).kernelAt fun g => t (.inr (j, g))).node P.planned ((P.tables.named _).tagged _) (P.plans.links (J.judge j).schedules.pair) ((), someTag) (J.budget j)
abbrev kitsAt (standIn : J.ring.circle.Secrets) := Ring.programAt (t ∘ .inl) standIn (Ring.ownFiles (t ∘ .inl) standIn)
def programAt (standIn : J.ring.circle.Secrets) := Compiler.Joint.courtProgram Entry.Judge.Pairs Compiler.Joint.noStock (kitsAt t standIn) (nodeAt t)
def innerAt (standIn : J.ring.circle.Secrets) : ∀ w, Opening (Compiler.Joint.memberProgram Entry.Judge.Pairs (kitsAt t standIn) (nodeAt t) w).simulator Unit Bool
  | .first => Later.begun (Ring.openingUnderTags _ standIn _) _ | .board => Later.begun (Later.board _) _ | .other j => Later.begun (Later.program (nodeAt t j)) _
def wholeAt (standIn : J.ring.circle.Secrets) : Opening (programAt t standIn).simulator Unit Bool := Later.begun (Later.all fun i => innerAt t standIn (who i)) _
end
variable (J) in
/-- **The simulator** draws IDs and samples, lays them, and adds the same on its own answers. -/
def onceSimulator (standIn : J.ring.circle.Secrets) : ServiceSimulator J.onceInterface (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := routedSimulator (I := J.onceInterfaceAsRun) (ServiceSimulator.grading (I := J.onceInterfaceAsRun)
  (J.addingOnce.simulator (J.indexes.simulator (I := J.taggedFace) id fun t => (programAt t standIn).simulator.extend (Star.same _).remembering)) J.classes)
variable (J) in
/-- The same, which makes a client's file when it is shown. -/
def onceOpening (standIn : J.ring.circle.Secrets) : Opening (J.onceSimulator standIn) J.interface.Mode (Option ℕ × Bool) :=
  Afterwards.named (I := J.onceInterfaceAsRun) (Later.labelled (Later.recast (Later.ahead (I := J.taggedFace) fun _ => Later.kept (wholeAt _ standIn)) J.addingOnce) J.classes)
variable (x : J.Secrets)
def courtAt (t : J.Program → Bytes) (kits : Service J.ring.taggedFace) (judge : Routines x) : Service J.taggedFace :=
  Compiler.Joint.court _ Compiler.Joint.noStock (Compiler.Joint.member _ kits fun j => (judge j).under (fun g => t (.inr (j, g))) (J.budget j)) Compiler.Joint.noRoot
def onceOver (tagged : (J.Program → Bytes) → Service J.taggedFace) : Service J.onceInterface :=
  routed (I := J.onceInterfaceAsRun) (route x) (Service.grading (I := J.onceInterfaceAsRun) ((Service.after J.making.asExperimentStep fun made => tagged (J.indexes.tags made)).recast J.addingOnce :) (labels x))
def OnceServedAt (hash : Hash) (stamps : J.Program → Tag × Bytes) : ∀ w, ServiceView (J.keyedFace.moded (J.Turn w)) → Prop
  | .first, view => ∃ own, view = Compiler.Joint.posted (I := J.ring.keyedInterfaceAsRun) Sum.inl own ∧ Ring.ServedUnder x.kits hash own fun i g => stamps (.inl (i, g))
  | .board, _ => True
  | .other j, view => ∃ own, view = Compiler.Joint.posted (I := keyedTurns Unit) Sum.inr own ∧ Judge.Provider.OnceServed (J.budget j) (x.judge j).2 (x.judge j).1 hash own
/-- As KeyedServed, by the checks under all keys. -/
def OnceServed (hash : Hash) (view : ServiceView J.onceInterface) : Prop := let own : ServiceView J.keyedInterfaceAsRun := { asRun view with published := view.published.1 }
  ((∀ i, OnceServedAt x hash view.published.2 (who i) (ServiceView.only (I := J.keyedFace) own.without i))) ∧
    ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, J.standsFor _ shown.2.1.1.2⟩ = shown.1
variable {x}
def Rules.onceUnruled (rules : Rules x) : Service J.onceInterface := onceOver x fun t => courtAt x t (Ring.taggedBesides x.kits (rules.1.proversAt (t ∘ .inl)) (rules.1.filesAt (t ∘ .inl))) rules.2
/-- **The service** under all keys and these rules, and the one that first draws them. -/
def Rules.onceService (rules : Rules x) : Service J.onceInterface := rules.onceUnruled.underRule endRule
def onceDrawnBy {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan J.onceInterface.Call)) : Service J.onceInterface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (rules c).onceUnruled
end Court

/-! ## Proofs -/

open Compiler.Joint in
theorem court_few {Mode Note Files Report n k} {O : Fin n → Type} {s : Service (ownFace Mode Files Report)} {o : ∀ j, Service (Ride.Linked (O j) Report)} {K : Fin k → Star.Stock} {y a}
    (u : ∀ σ, (∀ m l, (s.batch σ m l).QueryBound a) ∧ ∀ i z, (s.part σ i z).QueryBound 0) (v : ∀ j σ, (∀ m l, ((o j).batch σ m l).QueryBound a) ∧ ∀ i z, ((o j).part σ i z).QueryBound 0) (σ) :
    (∀ m l, ((court Note K (member Note s o) y).batch σ m l).QueryBound a) ∧ ∀ i z, ((court Note K (member Note s o) y).part σ i z).QueryBound 0 :=
  have each : ∀ w σ, (∀ m l, ((member Note s o w).batch σ m l).QueryBound a) ∧ ∀ i z, ((member Note s o w).part σ i z).QueryBound 0 := fun | .first => u | .board => fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩ | .other j => v j
  ⟨fun _ _ => qb_done ((each ..).1 ..) _, fun i _ => by simp only [court, Service.also, Service.all]; cases σ.2[i]?; exacts [trivial, qb_done ((each ..).2 ..) _]⟩
namespace Judge.Provider
variable {judge : Judge} (provider : judge.Provider) {s w} (routine : Routine judge provider.plans s w) (budget : LinkBudget) (tags : Bool → Bytes)
abbrev tablesAt (W : judge.kernel.Witnesses) : (judge.kernelAt tags).Witnesses := (W.named _).tagged _
def nextAt : Star.Node ℕ := let W₀ := tablesAt tags provider.tables
  ((judge.kernelAt tags).band (fun _ => tablesAt tags routine.tables) (W₀, W₀.model.blank, W₀.blank) (· = (tablesAt tags routine.tables, w, s))).node provider.planned (provider.plans.links judge.schedules.pair) ((), someTag) budget
    fun _ requests => requests.length ≤ judge.schedules.slots
theorem nextAt_eq : let N := provider.nextAt routine budget tags
    @Eq (Service (turnsAt (Unit × Tag))) (N.service (tablesAt tags routine.tables, w, s)) (routine.under tags budget) ∧
    @Eq (Star.Program (turnsAt (Unit × Tag)) _ _) N.program ((judge.kernelAt tags).node provider.planned (tablesAt tags provider.tables) (provider.plans.links judge.schedules.pair) ((), someTag) budget).program ∧
    ∀ b : VerifiableInference.Batch (Option (Unit × Tag)), PMF.pure (N.tells (tablesAt tags routine.tables, w, s) b) = leakWithLinks (leakWithBits s w) ⟨b.mode.map (·.1), b.members⟩ :=
  have k {p} [Big p] (S : Spun p) (H W W₀ L first V a x) : let N := (S.band (fun _ => W) (W₀, W₀.model.blank, W₀.blank) V).node H L first budget a
      @Eq (Service (Ride.Linked S.Mode ℕ)) (N.service (W, x)) ((S.node H W L first budget).service x) ∧ @Eq (Star.Program (Ride.Linked S.Mode ℕ) _ _) N.program (S.node H W₀ L first budget).program ∧ N.leak (W, x) = leakWithLinks (S.tells W x) :=
    ⟨rfl, (Star.Node.pull_program ((S.band (fun _ => W) (W₀, W₀.model.blank, W₀.blank) V).node H L first budget a) (W₀, ·) (fun _ => True) (W₀.model.blank, W₀.blank) W₀.admits).symm, rfl⟩
  (k (judge.kernelAt tags) ..).imp_right (.imp_right fun e b => (congrFun ((Star.Node.leak_eq ..).symm.trans e) b).trans (by rw [← Proof.tells_own provider routine]; obtain ⟨_ | _, _⟩ := b <;> rfl))
variable {budget}
set_option maxHeartbeats 800000 in
theorem nextAtGood (formed : judge.FormedOnce) (renews : provider.Renews budget) : let A := provider.nextAt routine budget tags; ∃ a b z o, Nonempty (A.Good ⟨a, A.budget.batches, b, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ z o (2 ^ 54)) ∧
    A.budget.links ≤ 2 ^ 15 ∧ z.states ≤ 2 ^ 26 + 2 ∧ z.oracles ≤ 2 ^ 24 ∧ z.slots ≤ 2 ^ 24 ∧ z.start ≤ 2 ^ 48 ∧ z.batch ≤ 2 ^ 51 := by
  let S := judge.kernel; have k := (Bool.and_eq_true_iff.1 provider.accepted).1
  obtain ⟨-, -, -, effort⟩ := Proof.planned provider; obtain ⟨⟨yes, one, -⟩, h, own⟩ := Proof.readyAt formed provider routine (judge.namesAt tags)
  obtain ⟨-, -, guess, u, v, y, z⟩ := honest_plain (S := S) k rfl rfl rfl
  obtain ⟨⟨-, links, hopes, -, rare⟩, -⟩ := links_plain (S := S) k renews.1 rfl rfl rfl renews.2.2.2 0 0
  obtain ⟨-, -, broad, start⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 renews.1).2
  have most : tier judge.schedules.pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  exact ⟨_, _, _, _, Spun.Band.nodeGood (S := judge.kernelAt tags) ((), someTag) yes one h.plans ⟨by rintro _ rfl; rw [Proof.admitsAll] at own; exact own, (h.meets.at _).less nofun, _, h.meets.totals⟩ h.sizes.1 h.hopes h.overflow guess
    ⟨le_rfl, Nat.mul_le_mul_left _ renews.2.2.2⟩ (PairLinks.passes_named _ _ links) (Spun.hopes_named hopes _) rare ((add_le_add effort start).trans (by norm_num)) renews.2.1, renews.2.2.1,
    max_le (show 4 * S.widest + 2 ≤ _ by have : S.widest ≤ _ := u; omega) (show 4 * S.atLink.widest + 2 ≤ _ by have : S.atLink.widest ≤ _ := broad; omega), max_le u broad, max_le v v, max_le y start, max_le (z.trans most) (z.trans most)⟩
end Judge.Provider
namespace Ring.Once
open Ring.Proof Compiler.Joint _root_.KL.Final.Joined
variable {J : Ring} (formed : J.Formed) {x : J.circle.Secrets}
include formed
set_option maxHeartbeats 800000 in
theorem ownFew (t : J.Tags) (room : J.HasRoom) (quiet : x.Quiet) (r) : (ownFiles t x r).QueryBound (2 ^ 60) := by
  have node := nodes t (x := x) formed (fun i => (room.renews i).1) fun i => Rooms.Proof.idle (J.staff i)
  have most := room.roots.few; obtain ⟨-, -, m, -⟩ := alone x room quiet
  let C := J.circle; let U := (wheel J).star (proversAt t) (C.tie · |>.free) fun e => (C.tie e).secret (x.tied e); let z := (wheel J).hands (proversAt t) (C.tie · |>.free) (fun e => (C.tie e).secret (x.tied e)) x.own fun e => (C.tie e).secret (x.tied e)
  let S := onSites (sites t x fun i => (J.staff i).blank) U C.memberOf
  rw [show ownFiles t x = S.files ⟨x.own, z.y, z.data⟩ from rfl]
  exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.ties.m * (2 ^ 53 + 2 ^ 48 + 2) + J.ties.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
    (Star.files_few (S := S) (fun i => FewAlg.queryBound ((node i).choose_spec.choose_spec.some.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (each (C.tie (C.maker j))) _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (each (C.tie e)) ((freeFacts _).2.2.2.1.trans (Nat.le_add_right ..)) ((C.tie e).secret (x.tied e), fun _ _ => 0, fun _ _ => 0) _ _ _ _)
set_option maxHeartbeats 800000 in
theorem made [Lifetime] (t : J.Tags) (room : J.HasRoom) (quiet : x.Quiet) (stands : Tied x) : let P := programAt t x (ownFiles t x)
    Nonempty (Σ s, Star.Meet (I := J.taggedFace) s P (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns) ∧ ∀ σ m r a, (P.batch σ m r a).QueryBound (3 * 2 ^ 53) := by
  have files := ownFew formed t room quiet
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  let T := sites t x x.own; let P i := (J.site i).provider.taking (J.tables i)
  choose places shows wide some fit using room.roots.members
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨_, ⟨good⟩⟩ := Fleet.good (ready t formed) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied stands)) (fun | i, false => (le_max_left ..).trans (size i) | i, true => (le_max_right ..).trans (size i)) (x := x.own) (admits := fun i => (J.staff i).tagged.Fits (x.own i))
    (fun i m l => have e := (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1; ⟨fun a => (congrFun₃ e ..).mpr a.met, (congrFun₃ e ..).mpr ((Final.Keyed.Proof.fits (formed i) (J.staff i) ..).2 (Keyed.quietly formed quiet i _)).met⟩)
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r)) (fun i => (room.renews i).1.2.2) (fun | i, false => room.spares i false | i, true => room.spares i true) wide
  have nodes i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes t formed (fun i => (room.renews i).1) (Keyed.quietly formed quiet) i; ⟨_, _, _, _, _, le_rfl, k⟩
  have few : T.m ≤ 16 ∧ T.n ≤ 2 ^ 16 := ⟨room.roots.few.1, room.few⟩
  rw [← show Compiler.Joint.program T ((fleetAt t).firsts x.own) (ownFiles t x) = programAt t x (ownFiles t x) from narrow_program ((fleetAt t).sites x.own) ..]
  exact ⟨⟨_, meet (x := x.own) good nodes (fun r => ⟨files r, files r⟩) _ (by clear * - few; simp only [Kits.turn, T] at few ⊢; omega) _⟩,
    fun σ _ _ _ => Ride.qb_mono _ (((program_asks files good _).2 σ).1 _ _ _) (by norm_num [Kits.turn])⟩
end Ring.Once
namespace Court.Once
open Compiler.Joint Court.Keyed
variable {J : Court} (x : J.Secrets)
def TagsAt (made : J.Made) (h : Hash) : ∀ w, J.TaggedTurn w → Prop
  | .first => Ring.Once.TagsAt (J.indexes.tags made ∘ .inl) h | .board => fun _ => True
  | .other j => fun m : Option (Unit × Tag) => let A := J.judge j; ∀ y ∈ m, Sealing.Tagged (A.kernel.indexingAt (A.stamped fun g => made (.inr (j, g))) A.schedules.describe.length A.schedules.indexFrame ()) (.refl _) h y
def ShowsAt (t : J.Program → Bytes) (h : Hash) : ∀ w, ServiceView (J.face.moded (J.TaggedTurn w)) → Prop
  | .first, view => ∃ own, view = posted (I := J.ring.taggedFace) Sum.inl own ∧ Ring.Once.Shows x.kits (t ∘ .inl) h own
  | .board, _ => True
  | .other j, view => ∃ own, view = posted (I := turnsAt (Unit × Tag)) Sum.inr own ∧ let P := J.provider j; let tags g := t (.inr (j, g))
      (SearchesFind h → ((J.judge j).kernelAt tags).Shows P.planned (Judge.Provider.tablesAt tags P.tables) (P.plans.links (J.judge j).schedules.pair) ((), someTag) P.trees ((x.judge j).1, (x.judge j).2) (J.budget j) h own) ∧ KL.Keyed.Lies own
def toldAt : ∀ w, VerifiableInference.Batch (J.TaggedTurn w) → PMF (Option (List Bool × List ℕ) × Option (List ℕ))
  | .first => leakOfAll fun i => ((Ring.Keyed.sites x.kits x.kits.own).node i).leak (x.kits.own i) | .board => fun _ => PMF.pure (none, none)
  | .other j => fun b => leakWithLinks (Judge.Provider.leakWithBits (x.judge j).2 (x.judge j).1) ⟨b.mode.map (·.1), b.members⟩
variable {x}
theorem tagsAt (made : J.Made) (h) : ∀ w c p m, TagsAt made h w ((stampingAt made w).mode (((stampingAt made w).start c p).evaluate h) m)
  | .first, c, _, _ => Ring.Once.tagsAt (J := J.ring) _ _ c _ _ | .board, _, _, _ => trivial | .other _, _, _, none => fun _ e => by cases e
  | .other j, _, _, some _ => fun _ e => by cases e; exact Outer.tagged_mode ..
theorem partsAt (made : J.Made) : ∀ w, (stampingAt made w).part = Beside.keyedPart | .first | .board => rfl | .other _ => funext fun | none | some (.inl _) | some (.inr _) => rfl
theorem taking (tables) : (∀ s, onceOver x s = (onceOver (x.taking tables) s :)) ∧ ∀ hash view, OnceServed (x.taking tables) hash view → OnceServed x hash view := by
  let K := J.taking tables
  have a w y l : routeAt x w y l = routeAt (x.taking tables) w y l := by cases w <;> rfl
  have b hash s w v : OnceServedAt (x.taking tables) hash s w v → OnceServedAt x hash s w v := by cases w <;> exact id
  have c w m : K.standsFor w m = J.standsFor w m := by cases w <;> rfl
  have d : J.addingOnce = K.addingOnce := by
    have e made : stamping (J := J) made = stamping (J := K) made := congrArg (fun R => (Recast.all (I := J.face) (fun i => R (who i)) Beside.keyedPart).alongside _) (show stampingAt (J := J) made = stampingAt (J := K) made from funext fun | .first | .board | .other _ => rfl)
    unfold addingOnce; congr 1; exacts [funext e, funext fun m => (congrFun (back (J := J) fun _ => Indexes.nothing) m).symm.trans ((congrArg (·.back m) (e _)).trans (congrFun (back (J := K) _) m))]
  have e w m r : tagAt x w m r = tagAt (x.taking tables) w m r := by cases w <;> rfl
  refine ⟨fun s => ?_, fun _ _ k => ⟨fun i => b _ _ _ _ (k.1 i), fun y m => (congrArg (Sigma.mk y.2.1.1.1) (c (who _) _).symm).trans (k.2 y m)⟩⟩
  rw [onceOver, d]
  exact congrArg₂ (fun r t => routed (I := J.onceInterfaceAsRun) r (Service.onRequests (I := J.onceInterfaceAsRun) t (Service.recast K.addingOnce (Service.after J.making.asExperimentStep fun made => s (J.indexes.tags made)) :))) (funext₂ fun m l => congrArg (Sigma.mk m.1) (a ..)) (funext₂ fun m r => e _ m.2 r)
variable (formed : J.FormedOnce)
include formed
theorem kits : J.ring.FormedOnce := ⟨formed.1.1, fun i j g g' => formed.2 (.inl (i, g)) (.inl (j, g'))⟩
theorem good : J.indexes.Good := ⟨fun y => by rcases y with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ <;> simp [indexes, Ring.indexes], fun
  | .inl y => (Ring.Once.good (kits formed)).formed y | .inr y => (formed.1.2 y.1).2.1.1 y.2, formed.2⟩
theorem makes (h) : J.making.evaluate h = J.indexes.made h := funext fun y => by
  simp only [making, evaluate_bind, evaluate_pure, Ring.Once.makes, DeterministicOracleAlgorithm.evaluate_each]
  obtain y | ⟨j, g⟩ := y; · rfl
  show (Guarded.makeOnce ..).evaluate h g = _
  cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl
theorem keepsStamped [Lifetime] (q made k m l) (y : (Keyed.plain x).admits m l) : (Keyed.tags x q).admits ((stamping made).mode k m) l :=
  have kept : ∀ w k m l, plainTake x w m l → tagsTake x w ((stampingAt made w).mode k m) l := fun
    | .first, k => Ring.Once.keepsStamped (kits formed) q _ k | .board, _ => fun _ _ => id | .other _, _ => fun | none, _, a | some _, _, a => a
  kept _ (k.1 _) m.2 l y
theorem adds (few : J.ring.n ≤ 16) (made : J.Made) : (stamping made).Asks ((J.judges + 2) * (2 ^ 57 + 2 ^ 53) + 0) (5 * 2 ^ 47 + 4) :=
  have each : ∀ w, (stampingAt made w).Asks (2 ^ 57 + 2 ^ 53) (5 * 2 ^ 47 + 4) := fun
    | .first => have k := Ring.Once.adds (kits formed) fun i g => made (.inl (i, g)); ⟨fun c _ => ManyProofsKit.qb_mono (by omega) (k.1 c _), k.2⟩
    | .board => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
    | .other j => have k := (Judge.Proof.stampedAsks (formed.1.2 j) fun g => made (.inr (j, g))).withLinks (List ProofFiles); ⟨fun c _ => ManyProofsKit.qb_mono (by norm_num) (k.1 c _), k.2⟩
  (Recast.Asks.all (I := J.face) (part := Beside.keyedPart) fun i => each (who i)).alongside fun _ => trivial
theorem blind (made : J.Made) : Final.Keyed.Proof.Blind (stamping made) :=
  have each : ∀ w, Final.Keyed.Proof.Blind (stampingAt made w) := fun
    | .first => Ring.Once.blind (kits formed) _
    | .board => fun _ _ _ => trivial
    | .other j => Final.Keyed.Proof.Blind.withLinks (R := (J.judge j).stampingBy _) (Final.Once.Proof.blindStamped (fun _ _ _ => Final.Keyed.Proof.blind_then (Final.Keyed.Proof.blind_then (Judge.Proof.pasteAsksAt (formed.1.2 j) ..))) _) _
  fun _ m => each _ _ m.2
theorem first (few : J.ring.n ≤ 16 ∧ J.judges ≤ 16) : J.making.asExperimentStep.QueryBound (2 ^ 48) :=
  Ride.qb_mono _ (Ride.qb_bind (q := J.judges * 2 ^ 42 + 0) (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) (DeterministicOracleAlgorithm.each _) _ (DeterministicOracleAlgorithm.each_asks fun j => (Judge.Proof.cheapOnce (formed.1.2 j)).1))
    J.ring.making _ (DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1.1 i)).1)) (by omega)
set_option maxHeartbeats 800000 in
theorem servedAt {hash} (finds : SearchesFind (endRule.on hash)) : let made := J.making.evaluate (endRule.on hash); ∀ w {u v}, ShowsAt x (J.indexes.tags made) (endRule.on hash) w u → (∀ y ∈ u.batches, TagsAt made (endRule.on hash) w y.1) →
    ServiceView.onRequests (tagAt x w) v = (stampingAt made w).view (endRule.on hash) u → OnceServedAt x hash (fun y => ((made y).tag, (made y).sealed)) w v := by
  intro made w
  have is : made = Sum.elim (Function.uncurry (J.ring.making.evaluate (endRule.on hash))) (Function.uncurry fun j => (J.judge j).outer.make.evaluate (endRule.on hash)) := by
    simp only [made, making, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]
  obtain _ | _ | j := w
  · rintro _ v ⟨u, rfl, a⟩ tags e
    replace e := e.trans (Recast.view_showing (Ring.stamping fun i g => made (.inl (i, g))) (fun _ => rfl) _ u)
    have same := congrArg (·.published) e
    obtain ⟨c, _, b, p, q, r⟩ := v; cases same
    exact ⟨⟨c, _, b, p, q, r⟩, rfl, Ring.Once.servedOf (kits formed) (made := fun i g => made (.inl (i, g))) (funext₂ fun i g => congrFun is (.inl (i, g))) finds a tags
      (congrArg (fun w : ServiceView (J.keyedFace.moded (J.Turn .first)) => ({ w with published := w.published.elim id default } : ServiceView J.ring.keyedInterfaceAsRun)) e)⟩
  · exact fun _ _ _ _ _ => trivial
  rintro _ v ⟨u, rfl, a, lies⟩ tags e
  let P := J.provider j; let A := J.judge j; let z : Stamps := fun g => made (.inr (j, g)); let N := A.stamped z; let n := A.schedules.describe.length; let L := P.plans.links A.schedules.pair
  have own : z = A.outer.make.evaluate (endRule.on hash) := funext fun g => congrFun is (.inr (j, g))
  have k := Sealing.serves (T := Spun.dressedTypes (A.kernel.tagged 0) P.planned) (honest := A.kernel.dressedTagged P.planned P.tables ((), someTag) P.trees N n) (later := A.kernel.laterTagged P.planned P.tables L ((), someTag) P.trees N n) (x := x.judge j)
    (X := A.kernel.sealingAt N n A.schedules.indexFrame) (relation := A.kernel.relation (x.judge j).1) (right := (A.kernel.IsRight · (x.judge j).1.1 (x.judge j).2.1)) (slots := fun _ => A.schedules.slots)
    (Spun.linkedTagged A.kernel _ _ L _ _ _ _) (Spun.honestAt _ _ (formed.1.2 j).1 _ _ _) (fun _ => ⟨rfl, rfl, rfl⟩) (fun y m => tags y m) (a finds)
  obtain ⟨one, m, o, b, c, d⟩ := Outer.serves (own ▸ Judge.Proof.bridged (formed.1.2 j) _ : A.outer.Bridges (A.kernel.sealingAt (A.stamped z) n A.schedules.indexFrame) (A.outer.stamp z) _) (a finds).choose_spec.2.2.1 lies k
  exact ⟨_, Eq.trans (by simp only [ServiceView.onRequests, tagAt, carrier, id, List.map_id']) (e.trans (Recast.view_showing ((A.stampingBy z).withLinks _) (fun _ => rfl) _ u)),
    one, m, Judge.Proof.opensAt P ⟨o.1.imp fun _ a m => a (m, someTag), fun m => o.2 (m, someTag)⟩, b, (c · ()), Judge.Proof.onceBatches d⟩
set_option maxHeartbeats 800000 in
theorem found [Lifetime] (hands : Ring.Proof.Hands x.kits) (judge : Routines x) (renews : J.Renews) (tied : Ring.Tied x.kits) :
    HoldsInEveryRun (I := J.onceInterface) (onceOver x fun t => courtAt x t (Ring.taggedBesides x.kits (Ring.proversAt (t ∘ .inl)) (Ring.filesOf x.kits (Ring.proversAt (t ∘ .inl)) fun e => (J.ring.circle.tie e).bound.wide.only (hands.held e))) judge) J.limits
      fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  let s (t : J.Program → Bytes) := member Entry.Judge.Pairs (Ring.taggedBesides x.kits (Ring.proversAt (t ∘ .inl)) (Ring.filesOf x.kits (Ring.proversAt (t ∘ .inl)) fun e => (J.ring.circle.tie e).bound.wide.only (hands.held e))) fun j => (judge j).under (fun g => t (.inr (j, g))) (J.budget j)
  have each t : ∀ w, HoldsInEveryRun (s t w) ⟨tagsTake x w, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩ fun h view => ShowsAt x t h w view := fun
    | .first => holds_showing _ (Ring.Once.found _ (Ring.Once.formed' (kits formed)) tied _ (Ring.Once.pass _ hands))
    | .board => fun _ _ _ _ => trivial
    | .other j => holds_showing _ (by
      let P := J.provider j; let A := J.judge j
      obtain ⟨⟨a, b, c⟩, p, o⟩ := Judge.Proof.readyAt (formed.1.2 j) P (judge j) (A.namesAt fun g => t (.inr (j, g)))
      obtain ⟨⟨-, u, -, light, -⟩, -⟩ := links_plain (S := A.kernel) (Bool.and_eq_true_iff.1 P.accepted).1 (renews j).1 rfl rfl rfl (renews j).2.2.2 0 0
      rw [Judge.Proof.admitsAll] at o
      exact (Spun.Own.servesInRuns (S := A.kernelAt _) _ P.trees a p.plans (PairLinks.passes_named _ _ u) b o p.meets.totals c p.sizes.2 (fun b => Pair.toils_named (S := A.kernel.atLink.toPair) _ _ (light b)) _ _ _ _).both (KL.Keyed.lies Spun.onCopies _ _))
  have all t := holds_also (more := fun _ => posts Compiler.Joint.noStock Compiler.Joint.noRoot) (Q := fun _ _ _ => True)
    (holds_together (I := J.face) (M := fun i => J.TaggedTurn (who i)) fun i => each t (who i)) fun _ _ _ => trivial
  have added := Recast.holdsBehind (R := stamping) (same := back) (kept := fun (made : J.Made) published => (published, fun y => ((made y).tag, (made y).sealed))) (first := J.making.asExperimentStep) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits)
    (keepsStamped formed _) (fun _ => rfl) (G := fun made h m => TagsAt made h (who m.1) m.2)
    (fun made h c p m => by rw [stamping, Recast.alongside_start]; simp only [Recast.alongside, Recast.all, DeterministicOracleAlgorithm.evaluate_each]; exact tagsAt made h _ _ _ _) fun made => all (J.indexes.tags made)
  have := Routing.holds (I := J.onceInterfaceAsRun) (route := route x) (admits := J.limits.admits) (back := fun m => ⟨m.1, J.standsFor _ m.2⟩) (keeps x)
    (HoldsInEveryRun.onRequests (I := J.onceInterfaceAsRun) (change := (labels x).tag) added fun _ _ => id)
  rintro run _ view seen finds hash rfl
  refine (this run _ view seen).imp_left ?_
  rintro ⟨made, m, u, ⟨⟨shows, -⟩, tags⟩, v⟩
  obtain rfl : made = J.making.evaluate (endRule.on hash) := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)
  let made := J.making.evaluate (endRule.on hash); let own : ServiceView J.keyedInterfaceAsRun := { asRun view with published := view.published.1 }
  have e : ServiceView.onRequests (I := J.keyedInterfaceAsRun) (labels x).tag own = _ := (congrArg (fun a : ServiceView J.onceInterfaceAsRun => ({ a with published := a.published.1 } : ServiceView J.keyedInterfaceAsRun)) v).trans (Recast.view_alongside ..)
  rw [show view.published.2 = fun y => ((made y).tag, (made y).sealed) from congrArg (·.published.2) v]
  refine fun i => servedAt formed finds _ (shows i) (fun y m => ?_) ((ServiceView.only_onRequests (I := J.keyedFace) (labels x).tag own.without i).trans ((congrArg (fun w : ServiceView J.keyedInterfaceAsRun => ServiceView.only (I := J.keyedFace) w.without i) e).trans
    (Recast.only_view (I := J.face) (R := fun i => stampingAt made (who i)) (fun _ => partsAt _ _) _ u.without i)))
  · obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
    split at c <;> cases c
    obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n
variable (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).Secrets}
include room quiet stands
set_option maxHeartbeats 1600000 in
theorem across [Lifetime] (t : J.Program → Bytes) (hands : Ring.Proof.Hands x.kits) (judge : Routines x) (tied : Ring.Tied x.kits) {q} (fewer : q ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) :
    let K := J.runBy other; let v := courtAt x t (Ring.taggedBesides x.kits (Ring.proversAt (J := K.ring) (t ∘ .inl)) (Ring.filesOf x.kits (Ring.proversAt (J := K.ring) (t ∘ .inl)) fun e => (K.ring.circle.tie e).bound.wide.only (hands.held e))) judge
    (Timid v ∧ v.start.QueryBound (2 ^ 74) ∧ ∀ σ, (∀ m l, (v.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (v.part σ i y).QueryBound 0) ∧ v.AsksAtMost (2 ^ 74) (3 * 2 ^ 53) 0 ∧
      ZeroKnowledgeBy (I := J.taggedFace) ((programAt t standIn).simulator.extend (Star.same _).remembering) v (leakOfAll fun i => toldAt x (who i)) (Keyed.tags x q :) (J.ring.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 155 + (J.judges * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  intro K v; let b := Ring.Proof.moved other.kits standIn; have F := Ring.Once.formed' (kits formed); let r : J.ring.Tags := t ∘ .inl
  have files := Ring.Once.filesMeek (J := K.ring) r F hands (Ring.Proof.roomBy room.kits)
  let more := Ring.filesOf x.kits (Ring.proversAt (J := K.ring) r) fun e => (K.ring.circle.tie e).bound.wide.only (hands.held e)
  let T := Ring.Once.sites (J := K.ring) r x.kits standIn.own; let s := Compiler.Joint.service T more x.kits.own
  have nodes i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) :=
    let ⟨_, _, k⟩ := Ring.Once.nodes (J := K.ring) r (x := x.kits) F (fun i => (room.kits.renews i).1) (Ring.Keyed.quietly (J := K.ring) (x := b) F quiet) i; ⟨_, _, _, _, _, le_rfl, k⟩
  have few : T.m ≤ 16 := room.kits.roots.few.1
  let tags j g := t (.inr (j, g)); let N j := (J.provider j).nextAt (judge j) (J.budget j) (tags j)
  let y j : (N j).Secrets := (Judge.Provider.tablesAt (tags j) (judge j).tables, x.judge j)
  have u j := (J.provider j).nextAt_eq (judge j) (J.budget j) (tags j); have good j := (J.provider j).nextAtGood (judge j) (tags j) (formed.1.2 j) (room.renews j)
  obtain ⟨met, turns⟩ := Ring.Once.made F r room.kits quiet stands
  let P := kitsAt t standIn
  have steps σ m l : (s.batch σ m l).QueryBound (3 * 2 ^ 53) := Ride.qb_mono _ ((turn_asks (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes σ).1 _ _) (by norm_num)
  obtain ⟨a, c, -⟩ := court_upTo (Mode := J.ring.taggedFace.Mode) (Files := J.ring.circle.interface.Published) (Note := Entry.Judge.Pairs) (K := Compiler.Joint.noStock) (node := N) (s := s) (P := P) fewer (ε := J.ring.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 155)
    (meetOther (S := T) met.some.2 nodes files.2 (by omega)) ⟨steps, turns⟩
    (fun q le run E => (Ring.Once.across r F hands room.kits quiet stands tied q le run E).trans (add_le_add le_rfl (by gcongr <;> first | (split <;> norm_num) | norm_num))) (x := y) (fun _ => rfl) ⟨room.few, Nat.zero_le _⟩
    good (fun j => ⟨Compiler.Joint.noGood j⟩) Compiler.Joint.noRoot
  have made : programAt t standIn = courtProgram (Mode := J.ring.taggedFace.Mode) (Files := J.ring.circle.interface.Published) Entry.Judge.Pairs Compiler.Joint.noStock P N :=
    congrArg (fun Y : ∀ w, Star.Program (J.face.moded (J.TaggedTurn w)) _ _ => (Star.Program.all fun i => Y (who i)).also fun _ => posts Compiler.Joint.noStock Compiler.Joint.noRoot) (funext fun | .first | .board => rfl | .other j => congrArg (showing (I := turnsAt (Unit × Tag)) Sum.inr) (u j).2.1.symm)
  have real : Ring.taggedBesides x.kits (Ring.proversAt (J := K.ring) r) more = s := Ring.Once.besides_eq (J := K.ring) r F ..
  have meek : Timid (I := J.ring.taggedFace) s := (congrArg Timid real).mp (Ring.Once.meek (J := K.ring) r (x := x.kits) F (fun i => (room.kits.renews i).1) few files.1 files.2).1
  let tells (w : Who J.judges) : VerifiableInference.Batch (J.TaggedTurn w) → _ := w.told (leakOfAll fun i => (T.node i).tells (x.kits.own i)) (none, none) fun j => (N j).tells (y j)
  have told : ∀ w b, toldAt x w b = PMF.pure (tells w b) := fun | .first, b => congrFun (Star.Node.leak_eq (T.node b.mode.1) _) ⟨b.mode.2, b.members⟩ | .board, _ => rfl | .other j, b => ((u j).2.2 b).symm
  have e : v = court _ Compiler.Joint.noStock (member Entry.Judge.Pairs s fun j => (N j).service (y j)) Compiler.Joint.noRoot := by
    have k := congrArg₂ (fun (s : Service J.ring.taggedFace) z => court _ Compiler.Joint.noStock (member (Other := fun _ => Unit × Tag) Entry.Judge.Pairs s z) Compiler.Joint.noRoot) real (funext fun j => (u j).1.symm : (fun j => (judge j).under (tags j) (J.budget j)) = _)
    exact Eq.trans (by computes) k
  rw [e, made]
  exact ⟨⟨timid_court meek (fun j => let ⟨_, _, _, _, ⟨g⟩, _⟩ := good j; .node (Spun.Band.shaped g) _) Compiler.Joint.noAlone _, c.choose_spec.1,
    court_few (fun σ => ⟨fun _ _ => Ride.qb_mono _ (steps σ _ _) (by norm_num), (turn_asks (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes σ).2⟩) fun j σ => let ⟨_, _, _, _, ⟨g⟩, _⟩ := good j; ((Star.Node.service_asks g (y j)).2 σ).imp_left fun u _ _ => Ride.qb_mono _ (u _ _) (by norm_num)⟩, c,
    Eq.mpr (congrArg (ZeroKnowledgeBy (I := J.taggedFace) _ _ · _ _) (funext fun b => told _ ⟨b.mode.2, b.members⟩)) (Star.remembered fun run => Star.Program.lazy _ _ run ▸ a.near run)⟩
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hides [Lifetime] (hands : Ring.Proof.Hands x.kits) (judge : Routines x) (tied : Ring.Tied x.kits) : let K := J.runBy other
    let v := onceOver x fun t => courtAt x t (Ring.taggedBesides x.kits (Ring.proversAt (J := K.ring) (t ∘ .inl)) (Ring.filesOf x.kits (Ring.proversAt (J := K.ring) (t ∘ .inl)) fun e => (K.ring.circle.tie e).bound.wide.only (hands.held e))) judge
    v.AsksAtMost (2 ^ 74 + 2 ^ 62) (2 ^ 55) 0 ∧ ZeroKnowledgeBy (I := J.onceInterface) (J.onceSimulator standIn) v (leak x :) J.limits
      (J.ring.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 155 + (J.judges * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143) := by
  intro K; have few := room.few; have n := room.kits.roots.few.1; have := Lifetime.most
  have k t := across formed room quiet stands t hands judge tied (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + ((J.judges + 2) * (2 ^ 57 + 2 ^ 53) + 0) + 2 ^ 48) (by omega)
  have stamps : stamping (J := K) = stamping (J := J) := funext fun made => congrArg (fun R => (Recast.all (I := J.face) (fun i => R (who i)) Beside.keyedPart).alongside _) (show stampingAt (J := K) made = stampingAt (J := J) made from funext fun | .first | .board | .other _ => rfl)
  have alike : K.addingOnce = J.addingOnce := by
    unfold addingOnce; congr 1; exact funext fun m => (congrFun (back (J := K) fun _ => Indexes.nothing) m).symm.trans ((congrArg (·.back m) (congrFun stamps _)).trans (congrFun (back (J := J) _) m))
  have marks : J.classes = K.classes := by unfold classes; simp only [show K.carrier = J.carrier from funext fun w => by cases w <;> rfl]; rfl
  have seam := Indexes.hides (I := J.taggedFace) (good formed) (by simp only [indexes, Ring.indexes, List.length_append, List.length_map, List.product, List.length_flatMap, List.length_finRange, List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]; omega) (pack := id) (makes formed) (t := fun made => courtAt (J := K) x (J.indexes.tags made) (Ring.taggedBesides (J := K.ring) x.kits (Ring.proversAt (J := K.ring) (J.indexes.tags made ∘ .inl)) (Ring.filesOf (J := K.ring) x.kits (Ring.proversAt (J := K.ring) (J.indexes.tags made ∘ .inl)) fun e => (K.ring.circle.tie e).bound.wide.only (hands.held e))) judge) (fun _ => rfl)
    (fun t => (k t).1.1) (fun t => (k t).1.2) (limits := (Keyed.tags x (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + ((J.judges + 2) * (2 ^ 57 + 2 ^ 53) + 0)) :)) (by show 2 ^ 74 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega) fun t => (k t).2.2
  have same : ∀ made w k (b : VerifiableInference.Batch (J.Turn w)), toldAt x w ⟨(stampingAt (J := J) made w).mode k b.mode, b.members⟩ = tellsAt x w b := fun
    | _, .first, _, ⟨⟨_, none⟩, _⟩ | _, .first, _, ⟨⟨_, some _⟩, _⟩ | _, .board, _, _ | _, .other _, _, ⟨none, _⟩ | _, .other _, _, ⟨some _, _⟩ => rfl
  have added := Recast.hidesBehind (R := stamping (J := J)) (same := back) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun y => ((made y).tag, (made y).sealed))) (limits := (Keyed.tags x (2 ^ 64) :)) (admits := ((Keyed.plain x).admits :))
    (told := (leakOfAll fun i => tellsAt x (who i) :)) (stamps ▸ keepsStamped (J := K) formed _) (fun made k b => same made _ (k.1 _) ⟨b.mode.2, b.members⟩) (adds formed n) seam
  have asks := Recast.asks (I := J.taggedFace.also J.Made) (R := J.addingOnce) (Recast.Asks.behind (R := stamping) (same := back) (adds formed n)) (Service.AsksAtMost.after (I := J.taggedFace) (first formed ⟨n, few⟩) fun made => (k (J.indexes.tags made)).2.1)
  dsimp only; rw [leak_eq x, onceSimulator, marks, onceOver, alike]
  exact ⟨Rooms.Proof.routed_asks (I := K.onceInterfaceAsRun) (Guarded.asks_change asks _) (by omega) (by norm_num),
    Routing.hides (I := K.onceInterfaceAsRun) (route := route x) (back := fun m => ⟨m.1, K.standsFor _ m.2⟩) (limits := { Keyed.plain x with admits m l := (Keyed.plain x).admits m (l.map ((labels x).tag m)) }) (admits := K.limits.admits) (keeps x)
      (Grading.zeroKnowledge (I := K.onceInterfaceAsRun) (labels x) (limits := Keyed.plain x) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)⟩
set_option maxHeartbeats 1000000 in
theorem ruledBy [Lifetime] (rules : Rules x) : (HoldsInEveryRun (I := J.onceInterface) rules.onceUnruled J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view) ∧ rules.onceUnruled.AsksAtMost (2 ^ 74 + 2 ^ 62) (2 ^ 55) 0 ∧
    ZeroKnowledgeBy (I := J.onceInterface) (J.onceSimulator standIn) rules.onceUnruled (leak x :) J.limits (J.ring.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 155 + (J.judges * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143) := by
  obtain ⟨k, hands, e⟩ := Ring.Once.filed rules.1
  let T := Ring.Proof.adopting rules.1; let K := J.runBy other
  let U : K.Tables := (T, fun j => ⟨_, (other.judges j).2.1, rfl, rfl⟩); have t := taking (x := x) U
  rw [Rules.onceUnruled]; simp only [(e _ _).1, fun z => (e z (rules.1.filesAt z)).2]; rw [t.1]
  have a := found (x := x.taking U) formed hands rules.2 room.renews k; have b := hides (other := { other with kits := { other.kits with tables := T } }) (x := x.taking U) formed room quiet stands hands rules.2 k
  exact ⟨fun run h view seen finds hash e => t.2 _ _ (a run h view (cast (by computes) seen) finds hash e), cast (by computes) b⟩
omit room quiet stands formed
theorem ruled [Lifetime] : (J.ring.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 155 + (J.judges * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
  rw [error]; over_turns
theorem memberAt (t) (standIn : J.ring.circle.Secrets) : ∀ w, ∃ g : Later.Good (innerAt t standIn w) (taggedPasses J w), Later.Apart g
  | .first => ⟨.begun (Ring.Once.goodAt _ standIn _), fun l σ τ r => ⟨r.1.2.2, fun _ => ⟨⟨r.1.1, r.1.2.1, rfl⟩, r.2⟩,
      fun y n => congrArg (List.findSome? · _) (funext fun e => (r.2.2 e).1.at' (List.forall_mem_map.2 fun m a b => n m a (Later.only_in b)))⟩⟩
  | .board => ⟨.begun Later.board_good, fun _ _ _ r => by cases r; exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩⟩
  | .other j => ⟨.begun (Later.program_good _ (Afterwards.both (nodeAt t j) fun r m =>
      have k := Afterwards.spun ((J.judge j).kernelAt fun g => t (.inr (j, g))) (J.provider j).planned (((J.provider j).tables.named _).tagged _) ((), someTag) (J.provider j).trees (le_max_left ..); ⟨k r m, fun _ => k _ m⟩)), fun _ _ _ r => ⟨r.1, fun _ => ⟨rfl, r.2⟩, fun _ => r.2.1.at'⟩⟩
set_option maxHeartbeats 1000000 in
def later (formed : J.FormedOnce) (standIn : J.ring.circle.Secrets) : Later.Good (J.onceOpening standIn) fun _ m c => (m, c.map (·.1), Afterwards.passes J (who m.1) m.2 () (c.map (·.2))) :=
  have g t : Later.Good (wholeAt t standIn) fun m => taggedPasses J (who m.1) m.2 := .begun (.all (fun i => (memberAt t standIn (who i)).choose) fun i => (memberAt t standIn (who i)).choose_spec)
  have same : ∀ made w k m, taggedPasses J w ((stampingAt made w).mode k m) = Afterwards.passes J w m := fun
    | _, .first, _, ⟨_, none⟩ | _, .first, _, ⟨_, some _⟩ | _, .board, _, _ | _, .other _, _, none | _, .other _, _, some _ => rfl
  Afterwards.named_good (I := J.onceInterfaceAsRun) ((Later.Good.ahead (I := J.taggedFace) (join := fun m => taggedPasses J (who m.1) m.2) fun _ => (g _).kept).recast (R := J.addingOnce) (Final.Once.Proof.blindBehind (R := stamping) (blind formed))
    (join' := fun m => Afterwards.passes J (who m.1) m.2) fun k m => same k.1 _ (k.2.1 _) m.2).labelled
end Court.Once
namespace Court
variable {J : Court} (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) {other other' : J.Other} {x : (J.runBy other).Secrets} {x' : (J.runBy other').Secrets}
include formed room quiet stands
/-- **4 and 5 under all keys and rules of one's own**, fixed or drawn, by one simulator for all providers on these plans; also where clients show their files later. Leak and error are those without keys. -/
theorem onceRulesServe [Lifetime] :
    let there (batch : VerifiableInference.Batch J.interface.Mode) : VerifiableInference.Batch ((J.runBy other).Turn (who batch.mode.1)) := ⟨batch.mode.2, batch.members⟩
    let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.limits (OnceServed x :) ∧ ZeroKnowledgeBy (J.onceSimulator standIn) service (leak x :) J.limits error ∧
      ZeroKnowledgeLater (J.onceOpening standIn).simulator service (fun batch => ⟨batch.mode.1, (pickedAt x _ (there batch) :)⟩) (fun batch => verdictsAt x _ (there batch)) (fun batch => ownAt x _ (there batch)) J.limits (error + 1 / 2 ^ 192)
    (∀ rules : Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules := Once.ruledBy (x := x) formed room quiet stands rules
  have told (b : VerifiableInference.Batch J.interface.Mode) (a : J.limits.admits b.mode (b.members.map Prod.fst)) := (Afterwards.toldCourt x _ ⟨b.mode.2, b.members⟩ a).imp_right fun e => Eq.trans (a := leak x (Later.everyone b)) (congrArg (PMF.map _) e) (PMF.pure_map ..)
  have g : Later.Good (J.onceOpening standIn) fun _ m c => (m, c.map (·.1), Afterwards.passes (J.runBy other) (who m.1) m.2 () (c.map (·.2))) :=
    (show Afterwards.passes J = Afterwards.passes (J.runBy other) from funext fun w => by cases w <;> rfl) ▸ Once.later formed standIn
  refine ⟨fun rules => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules).1 (fun _ _ _ => id) run h view seen h rfl, ?_⟩, fun _ rules keys => ⟨keyed_holds (I := J.onceInterface) keys (fun _ _ _ => id) fun c => (k (rules c)).1, ?_⟩⟩ <;>
    refine (fun u => ⟨u, Later.later g u told ⟨le_rfl, le_rfl⟩⟩) ?_
  · exact fun run => ((k rules).2.2.underRule endRule_rare run).imp_left (·.trans Once.ruled)
  exact undrawn (keyed_hides (I := J.onceInterface) keys (fun c => (k (rules c)).2) Once.ruled (Lifetime.price_le (a := 2 ^ 64 + (2 ^ 74 + 2 ^ 62)) (b := 2 ^ 55) (by omega) (by omega)))
end Court
end KL.Final
