-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TwinQuiet.lean: stand-in secrets for kits under twins: one vector of weights at which all first programs have tables, beside any safeguards that kits share. -/
import KL.FinalOwnRingRoutine
import KL.FinalJointRead
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Ends HashCore.F128 FlashProve VerifiableInference
open scoped Classical
/-- All kits read the weights alike, and their statements fix no part. -/
structure OneReading {n} (setup : Fin n → Setup) : Prop where
  read : ∀ i j, reading (setup i).schedules (setup i).layout false = reading (setup j).schedules (setup j).layout false
  free : ∀ i branch, (setup i).Unfixed branch
theorem OneReading.spread {n} {setup : Fin n → Setup} (one : OneReading setup) (j) (w : (setup j).Weights) : ∃ all : ∀ i, (setup i).Weights, ∀ i, (all i).1 = w.1 :=
  Classical.axiomOfChoice (r := fun i (v : (setup i).Weights) => v.1 = w.1) fun i => have k := Proof.format_read (one.read j i)
    ⟨Proof.loose (setup i) ⟨w.1, k.2 ▸ w.plain.2.1, (congrFun k.1 w.1).mp w.plain.2.2⟩ (one.free i _), rfl⟩
theorem Proof.hushed {T T' : Papers} {laid laid'} (read : reading T laid false = reading T' laid' false) (w : Rows) (some : ∃ x, laid'.lineup.hushed x) (q : laid.lineup.hushed (laid.at .weight w w)) : laid'.lineup.hushed (laid'.at .weight w w) := by
  obtain ⟨⟨-, -, -, -, o, b⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at o b u
  rw [Layout.at, tensors_only o, Layout.branch, b trivial] at q
  obtain ⟨_, y⟩ := some; replace u := drawing_framed u
  revert q y u; cases laid.lineup <;> cases laid'.lineup <;> intro q y u <;> first | exact False.elim q | exact False.elim y | skip
  injection u with e; subst e; exact q
/-- **One vector of weights has attention off in the first rooms of all kits.** -/
theorem OneReading.quiet {n} {site : Fin (n + 1) → Site} (one : OneReading fun i => (site i).rooms.setup 0) : ∃ w : ∀ i, (site i).rooms.Weights, (∀ i j, (w i).1 = (w j).1) ∧ ∀ i s, (site i).member.Quiet (w i, s) := by
  by_cases c : ∃ j r, (site j).provider.first r; swap
  · obtain ⟨all, e⟩ := one.spread 0 (site 0).provider.tables.model.blank
    exact ⟨all, fun i j => (e i).trans (e j).symm, fun i _ r k => absurd ⟨i, r, k⟩ c⟩
  have zero i r (k : (site i).provider.first r) : ∃ w : (site i).rooms.Weights, let Y := ((site i).rooms.files 0).layout; Y.lineup.hushed (Y.at .weight w.1 w.1) := by
    obtain ⟨w, q⟩ := Rooms.Proof.quiet (site i).provider.toStaff
    refine ⟨w, ?_⟩; replace q := q r k; unfold Lineup.hushed at q ⊢
    rwa [Rooms.Proof.near _ r 0, ((site i).rooms.alike r).layout] at q
  obtain ⟨j, r, k⟩ := c; obtain ⟨w, q⟩ := zero j r k; obtain ⟨all, e⟩ := one.spread j w
  refine ⟨all, fun i j => (e i).trans (e j).symm, fun i _ s k => ?_⟩
  have := Proof.hushed (one.read j i) w.1 (let ⟨_, y⟩ := zero i s k; ⟨_, y⟩) q
  unfold Lineup.hushed at this ⊢
  rwa [Rooms.Proof.near _ s 0, ((site i).rooms.alike s).layout, show (all i).1 = w.1 from e i]
namespace Rooms.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff)
theorem staffIndex : ∃ W, (rooms.setup 0).kernel.Meets (staff.planned 0) W ∧ (rooms.setup 0).kernel.AnyIndex (staff.planned 0) (staff.plans 0).fills W := by
  obtain ⟨total, each⟩ := sizes staff.accepted
  have ok := (of_decide_eq_true (each 0).2).2; have yes := rooms.accepted 0; obtain ⟨m⟩ := (Final.Proof.facts (rooms.setup 0)).2.1
  have y : (rooms.setup 0).kernel.Secrets := (staff.tables.model.blank, staff.tables.blank)
  unfold Staff.planned; generalize staff.plans 0 = X, staff.first 0 = f at *; clear each
  simp only [setup] at y m ⊢; generalize kinds _ = b, rooms.further 0 = x at *; obtain _ | _ := x; swap
  · replace ok := (congrArg (· = true) (if_neg total)).mp ok; cases b
    exacts [(Says.Further.anyIndex yes ok y).imp fun _ k => ⟨k.1, k.2.2.2⟩, (Says.Further.anyIndex_shared yes ok y m).imp fun _ k => ⟨k.1, k.2.2.2⟩]
  replace ok := (if_neg total).mp (of_decide_eq_true ok); cases b
  exacts [(Cards.Thin.signs _ _ _ _ _ _ yes ok).1.imp fun _ k => ⟨k.1, k.2.2.2⟩, (Cards.Thin.Packed.signs _ _ _ _ _ _ yes ok).1.imp fun _ k => ⟨k.1, k.2.2.2⟩]
/-- What the staff's tables commit meets the fill of room 0. -/
theorem keeps (x) (s) : (rooms.setup 0).kernel.Keeps s (staff.tables.load s x).2.1 (((staff.plans 0).fills.getD 0 {}).held (rooms.setup 0).kernel.toPair) := by
  obtain ⟨one, hon, fill⟩ := parts ((sizes staff.accepted).2 0).2; obtain ⟨m⟩ := (Final.Proof.facts (rooms.setup 0)).2.1
  have zero : staff.tables.model.branch x.1 = 0 := Nat.lt_one_iff.1 ((staff.meets.1 _).1.trans_eq ((List.length_map _).trans one))
  have lt : 0 < (rooms.files 0).schedules.part.rules.length := ((of_decide_eq_true (honest_plain (S := (rooms.setup 0).kernel) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  have held := Spun.keeps_of_met (S := (rooms.setup 0).kernel) (vouched 0).passes (vouched 0).granted fill (zero.trans_lt lt) (staff.meets.2.2 s x m [] (.inr rfl))
  rwa [show (staff.tables.at s x).model.branch (staff.tables.load s x).1 = 0 from zero] at held
/-- Any index that meets that fill under one safeguard is committed by some tables, at all weights. -/
theorem loads (safeguard : rooms.Safeguard) (index : List Compiler.Bytes → Rows) (fills : ∀ s, (rooms.setup 0).kernel.Fills ((staff.plans 0).fills.getD 0 {}) s safeguard (index s)) :
    ∃ V, (rooms.setup 0).kernel.Meets (staff.planned 0) V ∧ ∀ w s, (V.load s (w, safeguard)).2.1 = (rooms.setup 0).kernel.full safeguard.1 (index s) := by
  obtain ⟨W, meets, own, any⟩ := staffIndex staff
  have zero y : W.model.branch y = 0 := Nat.lt_one_iff.1 ((meets.1 y).1.trans_eq ((List.length_map _).trans (parts ((sizes staff.accepted).2 0).2).1))
  obtain ⟨V, a, b, -⟩ := any (fun s y => if y.2 = safeguard then index s else W.index s y) fun s y => by
    dsimp only; split; swap; · exact own s y
    rw [zero, ‹y.2 = _›]; exact fills s
  exact ⟨V, a, fun w s => congrArg ((rooms.setup 0).kernel.full safeguard.1) ((congrFun₂ b s (w, safeguard)).trans (if_pos rfl))⟩
end Rooms.Proof
namespace Ring
variable {last : ℕ} {J : Ring}
/-- Twins alone, which pair the same places on each root. -/
def Twins (J : Ring) : Prop := ∀ e, J.ties.guard e = false ∧ (J.ties.tie e).root.pairs = (J.ties.tie (J.ties.maker (J.ties.rootOf e))).root.pairs
/-- Each batch is proved where it is asked. -/
def AsAsked (J : Ring) : Prop := ∀ i weights safeguard asked requests, (J.site i).provider.pick weights safeguard asked requests = asked
/-- What these tables commit beside the weights is the same in kits on one safeguard's master. -/
def Shared (tables : ∀ i, (J.site i).rooms.Staff) (x : ∀ i, (J.site i).member.Secrets) : Prop := ∀ i, (tables i).plans = (J.site i).provider.plans ∧ let other := (J.owner (J.master i true)).1
  ∀ string, ((tables i).tables.load string (x i)).2.1 = ((tables other).tables.load string (x other)).2.1
/-- Safeguards that are shared stay so under any one vector of weights, which has rows for the roots. -/
theorem reweighed (twins : J.Twins) (asked : J.AsAsked) {staff x} (shared : J.Shared staff x) (w : ∀ i, (J.site i).rooms.Weights) (one : ∀ i j, (w i).1 = (w j).1) :
    ∃ tables, ∃ y : (J.taking tables).circle.Secrets, Tied y ∧ ∀ i, y.own i = (w i, (x i).2) := by
  choose V meets loads using fun i => Rooms.Proof.loads (staff i) (x i).2 (fun s => (staff i).tables.index s (x i)) (Rooms.Proof.keeps (staff i) (x i))
  let T i : (J.site i).member.Tables := ⟨(V i, 0), by have := meets i; unfold Rooms.Staff.planned at this; rwa [(shared i).1] at this, fun _ _ _ _ _ => .inl (asked ..)⟩
  obtain ⟨y, e⟩ := (J.taking T).circle.commonRows (fun i => (w i, (x i).2)) (fun e _ => ⟨(twins e).2, one ..⟩) fun e g => nomatch (twins e).1.symm.trans g
  refine ⟨T, y, fun i => ?_, congrFun e⟩
  rw [e]; exact ⟨one .., fun s => (loads i ..).trans (((shared i).2 s).trans (loads ..).symm)⟩
theorem sharedBy {other : J.Other} {x : (J.runBy other).circle.Secrets} (rules : Rules x) : J.Shared (fun i => Rooms.Proof.adopting (rules.routine i)) x.own := fun i =>
  have e j s : ((Rooms.Proof.adopting (rules.routine j)).tables.load s (x.own j)).2.1 = ((rules.routine j).tables.load s (x.own j)).2.1 := by
    rw [show (Rooms.Proof.adopting (rules.routine j)).tables.load s (x.own j) = (rules.routine j).tables.load s (x.own j) from (Spun.adopt_load ..).trans (by erw [if_pos rfl])]
  ⟨rfl, fun s => (e i s).trans (((rules.tied i).2 s).trans (e _ s).symm)⟩
/-- **A stand-in with attention off**, named before all who serve: it is tied as soon as anyone serves these kits. -/
theorem quietStandIn (twins : J.Twins) (asked : J.AsAsked) (quiet : ∃ w : ∀ i, (J.site i).rooms.Weights, (∀ i j, (w i).1 = (w j).1) ∧ ∀ i s, (J.site i).member.Quiet (w i, s)) :
    ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, standIn.Quiet ∧ ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets), Rules x → Tied standIn := by
  obtain ⟨w, one, quiet⟩ := quiet
  by_cases some : ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Rules x)
  · obtain ⟨_, x, ⟨rules⟩⟩ := some; obtain ⟨T, y, tied, e⟩ := reweighed twins asked (sharedBy rules) w one
    exact ⟨T, y, fun i => e i ▸ quiet i _, fun _ _ _ => tied⟩
  obtain ⟨y, e⟩ := J.circle.commonRows (fun i => (w i, (J.site i).provider.tables.blank)) (fun e _ => ⟨(twins e).2, one ..⟩) fun e g => nomatch (twins e).1.symm.trans g
  exact ⟨J.tables, y, fun i => (congrFun e i).symm ▸ quiet i _, fun o x r => absurd ⟨o, x, ⟨r⟩⟩ some⟩
/-- Someone serves these kits. -/
def Held (J : Ring) : Prop := ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Rules x)
/-- Whoever serves can stand in, at tables that act as the routines. -/
def standing (asked : J.AsAsked) {other : J.Other} {x : (J.runBy other).circle.Secrets} (rules : Rules x) : Σ' tables, {standIn : (J.taking tables).circle.Secrets // Tied standIn} :=
  let S i := Rooms.Proof.adopting (rules.routine i)
  ⟨fun i => ⟨((S i).tables, (S i).fill), (S i).meets, fun _ _ _ _ _ => .inl (asked ..)⟩, ⟨x.own, x.rows, x.tied⟩, fun i => ⟨(rules.tied i).1, (sharedBy rules i).2⟩⟩
/-- Shared safeguards and any one vector of weights are served. -/
theorem servedAt (twins : J.Twins) (asked : J.AsAsked) {staff x} (shared : J.Shared staff x) (w : ∀ i, (J.site i).rooms.Weights) (one : ∀ i j, (w i).1 = (w j).1) :
    ∃ (other : J.Other) (y : (J.runBy other).circle.Secrets), Nonempty (Rules y) ∧ ∀ i, y.own i = (w i, (x i).2) :=
  let ⟨T, y, k, e⟩ := reweighed twins asked shared w one
  ⟨⟨fun i => ⟨(J.site i).provider, rfl, rfl⟩, T, fun e => ⟨_, (J.ties.tie e).equal⟩⟩, y, ⟨(tables_areRules k).choose⟩, e⟩
end Ring
end KL.Final
