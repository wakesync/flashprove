-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnKits.lean: statement 5 for kits, by one simulator for all providers and tables on the same plans. -/
import KL.FinalOwnSite
import KL.FinalBegun
import KL.FinalShownMore
import KL.GlueFleetNamed
import KL.GlueDrawn
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable (J : Beside)
/-- For each kit any provider on the same plans and first rooms. -/
abbrev Others : Type := ∀ kit, (J.site kit).Other
/-- The same kits, budgets and masters under these providers. -/
abbrev runBy (others : J.Others) : Beside := { J with site kit := (J.site kit).runBy (others kit) }
/-- The simulator's own tables and secrets. -/
structure StandIn where
  tables : J.Tables
  secrets : J.Secrets
  quiet : Quiet secrets
  tied : Tied tables secrets
variable {J}
namespace Proof
variable {tables : J.Tables} {x : J.Secrets}
theorem leak_eq (tables : J.Tables) : leak x = routedLeak (I := J.interfaceAsRun) (route x) ((scores x).leak (leakOfAll fun i => (provers tables i).leak (x i))) := funext fun b => by
  rw [leak, Member.leak_eq _ (tables _)]; exact PMF.map_comp ..
theorem lifted [Lifetime] {sim ε} (k : ZeroKnowledgeBy (I := J.interfaceAsRun) sim (Compiler.Whole.beside (provers tables) J.masters (written tables) x) (leakOfAll fun i => (provers tables i).leak (x i)) (inner tables x) ε) :
    ZeroKnowledgeBy (routedSimulator (ServiceSimulator.grading (I := J.interfaceAsRun) sim Member.classes)) (unruled tables x) (leak x) J.limits ε := by
  let graded : Limits J.interface.Mode := { inner tables x with admits m l := (inner tables x).admits m (l.map ((scores x).tag m)) }
  rw [leak_eq tables, service_isBeside]
  exact Routing.hides (I := J.interfaceAsRun) (back := fun m => ⟨m.1, (J.member _).standsFor m.2⟩) (limits := graded) (admits := J.limits.admits) keeps
    (Grading.zeroKnowledge (I := J.interfaceAsRun) (scores x) (limits := inner tables x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) k)
set_option maxHeartbeats 800000 in
theorem asks (room : J.HasRoom) (tables : J.Tables) (x) : (unruled tables x).AsksAtMost (2 ^ 70) (2 ^ 54) 0 := by
  let P i := (J.site i).provider.taking (tables i); let S := (fleet tables).sites fun i : Fin (J.last + 1) => (P i).blank
  have good i := let ⟨r, q, u⟩ := Rooms.Proof.steady (P i).toStaff; (r.1.nodeGood (C := (P i).troupe.best) (trees := 2 ^ 26) (budget := (J.site i).budget) (asks := 2 ^ 54) (first := (P i).somePlaces) (blank := (P i).blank) (V := fun _ => False) (admits := fun _ _ => False) r.2 q
    (by rintro y m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact (Rooms.Proof.idle (P i).toStaff m).met) (by norm_num) (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some (Rooms.Proof.work (P i)) (by norm_num) u ⟨le_rfl, le_rfl⟩ (room.renews i).1.1)
  have few : J.last + 1 ≤ 2 ^ 16 := le_trans (le_of_eq_of_le (by simp) (Finset.card_nsmul_le_sum Finset.univ _ 1 fun _ _ => Nat.succ_pos _)) room.few
  have asks := S.service_asks (x := x) (a := 2 ^ 54) fun i => ⟨_, _, _, _, _, good i⟩
  rw [show unruled tables x = routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun) (S.service x) (scores x)) by rw [unruled, ← masters tables fun i : Fin (J.last + 1) => (P i).blank]; rfl]
  exact Rooms.Proof.routed_asks (I := J.interfaceAsRun) (Guarded.asks_change asks _) ((Nat.mul_le_mul_right _ few).trans (by norm_num)) le_rfl
set_option maxHeartbeats 800000 in
theorem beside_eq (tables : J.Tables) (x) : @Eq (Service J.interfaceAsRun) (Compiler.Whole.beside (provers tables) J.masters (written tables) x) (((fleet tables).sites x).service x) ∧
    ∀ bytes, besideUnder tables bytes x = ((fleetUnder tables bytes).sites x).service x :=
  ⟨by rw [← masters tables x]; rfl, fun bytes => by rw [besideUnder, ← mastersUnder tables bytes x]; rfl⟩
variable {others : J.Others}
theorem roomBy (room : J.HasRoom) (others) : (J.runBy others).HasRoom := ⟨room.1, room.2, room.3, room.4⟩
attribute [local irreducible] After.Tabled ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem across [Lifetime] (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) :
    ZeroKnowledgeBy (I := J.interfaceAsRun) ((fleet s.tables).sites s.secrets).simulator (Compiler.Whole.beside (provers tables) (J.runBy others).masters (written tables) x) (leakOfAll fun i => (provers tables i).leak (x i)) (inner (J := J.runBy others) tables x) (J.copies * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) ∧
    ∀ bytes : J.Seal, After.Tabled (I := J.interfaceAsRun) ((fleetUnder s.tables bytes).sites s.secrets).simulatorFrom (besideUnder (J := J.runBy others) tables bytes x) (leakOfAll fun i => (provers tables i).leak (x i)) (inner (J := J.runBy others) tables x) (J.copies * Lifetime.turns / 2 ^ 157) := by
  let P i := (J.site i).provider.taking (s.tables i); let Q i := ((J.runBy others).site i).provider.taking (tables i); let F := fleet s.tables
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  have e : fleet tables = F.taking (fun i => (Q i).tables) (fun i => (Q i).troupe.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).somePlaces := rfl
  have r : (F.taking (fun i => (Q i).tables) (fun i => (Q i).troupe.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).somePlaces).Ready := e ▸ ready tables
  have t : (F.taking (fun i => (Q i).tables) (fun i => (Q i).troupe.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).somePlaces).Tied x := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
  have a : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size := fun | i, false => (le_max_left ..).trans (size i) | i, true => (le_max_right ..).trans (size i)
  have b j := (room.tails j).trans_eq (congrArg Stamp.reach (stamp _ (s.tables _) _)).symm
  have c i m l : ((Q i).troupe.Fits (x i) m l → (Q i).troupe.best.Met (x i) m l) ∧ (P i).troupe.best.Met (s.secrets i) m [] := ⟨(·.met), (Rooms.Proof.fitted (P i).toStaff m _ [] (s.quiet i _) (idle _)).met⟩
  have d i r c : effort (((P i).troupe.best.room r).online c) ≤ 2 ^ 53 := le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r)
  have f : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns := fun | i, false => room.spares i false | i, true => room.spares i true
  rw [(beside_eq tables x).1]
  refine ⟨(Fleet.across (ready s.tables) r x t (tied s.tied) a b c d (fun i => (room.renews i).imp_left (·.2.2)) f room.few).1, fun bytes => ?_⟩
  rw [(beside_eq tables x).2]
  exact Fleet.acrossNamed (ready s.tables) r (framed s.tables bytes) x t (tied s.tied) a b c d (fun i => (room.renews i).imp_left (·.2.2)) f room.few
theorem hidesAcross [Lifetime] (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) :
    ZeroKnowledgeBy (I := J.interface) (simulator s.tables s.secrets) (unruled (J := J.runBy others) tables x) (leak (J := J.runBy others) x) J.limits (J.copies * Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 249) := lifted (J := J.runBy others) (across room s k).1
end Proof
variable (room : J.HasRoom) (standIn : J.StandIn) {others others' : J.Others} {x x' : J.Secrets}
include room
/-- **5 for kits, by one simulator for all providers on these plans.** It has tables and secrets of its own, and reads no table, end token or rule for places and picks of those who serve; the leak tells each batch's room and places. With drawn tables it draws none. -/
theorem zeroKnowledge_oneSimulator [Lifetime] : let Hides service := ZeroKnowledgeBy (I := J.interface) (simulator standIn.tables standIn.secrets) service (leak (J := J.runBy others) x) J.limits
    (∀ tables : (J.runBy others).Tables, Tied tables x → Hides (service (J := J.runBy others) tables x) J.error) ∧
    ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables) keys, (∀ c, Tied (tables c) x) → Hides (drawn (J := J.runBy others) tables x keys) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  ⟨fun _ tied run => ((Proof.hidesAcross room standIn tied).underRule endRule_rare run).imp_left (·.trans Proof.ruled), fun _ _ keys tied => undrawn (keyed_hides (I := J.interface) keys
    (fun c => ⟨Proof.asks (Proof.roomBy room others) _ x, Proof.hidesAcross room standIn (tied c)⟩) Proof.ruled (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 70) (b := 2 ^ 54) (by omega) (by omega)))⟩
/-- **The same for kits begun at any turn.** -/
theorem zeroKnowledgeBegun_oneSimulator [Lifetime] : let Hides service := ZeroKnowledgeBy (I := J.interfaceBegun) (simulatorBegun standIn.tables standIn.secrets) service (leakBegun (leak (J := J.runBy others) x)) (J.limits.begun _)
    (∀ tables : (J.runBy others).Tables, Tied tables x → Hides (serviceBegun (J := J.runBy others) tables x) J.error) ∧
    ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables) keys, (∀ c, Tied (tables c) x) → Hides (drawnBegun (J := J.runBy others) tables x keys) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k tables tied := Beginning.hides (I := Ride.Linked Unit ℕ) (Proof.hidesAcross (others := others) (x := x) (tables := tables) room standIn tied)
  ⟨fun _ tied run => ((k _ tied).underRule endRule_rare run).imp_left (·.trans Proof.ruled), fun _ _ keys tied => undrawn (keyed_hides (I := J.interfaceBegun) keys
    (fun c => ⟨Proof.asksBegun (Proof.roomBy room others), k _ (tied c)⟩) Proof.ruled (Lifetime.price_le (a := 2 ^ 64 + 0) (b := (2 ^ 54 + 2 ^ 54)) (by omega) (by omega)))⟩
end KL.Final.Beside
