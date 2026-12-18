-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HallOnceAcross.lean: such a hall at any tables and rules lies near one program. -/
import KL.HallOnce
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
namespace Hall.Once
open _root_.KL.Final.Joined
variable {G : Floor} {J : Hall G} (t : Fin J.n → Stamps) [formed : J.Formed] {other : J.Other} {x : (J.runBy other).Secrets} {standIn : J.Secrets}
set_option maxHeartbeats 1600000 in
theorem across [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x (Proof.moved other standIn)
    Star.Below (I := J.tseated) (bareSeats (J := J.runBy other) t x (Proof.moved other standIn) :).world (Star.Program.world (I := J.tseated) (seatsProgram t standIn) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ 2 ^ 64 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let C i := (J.seat i).stampedTroupe (other.tables i) (t i); let admits i := (J.seat i).FitsTagged (other.tables i) (x.own i)
  let B := (nfleet J t).duo (fun i => (C i).W) (fun i => (C i).tables) (fun i => (C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.members
  obtain ⟨-, m, -⟩ := alone t standIn room quiet
  have f i := facts J t i (J.tables i) (standIn.own i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures t room
  let E (b : Bool) e : Ridden p128 Unit (((nfleet J t).C (J.memberOf e)).S.Both ((nfleet J t).C _).H × Salts) := bif b then (K.joined e).fixed (x.tied e) ((K.tie e).draws ·.1) else (J.joined e).fixed (standIn.tied e) ((J.tie e).draws ·.1)
  have front e : (E false e).front = J.guard e := (freeFacts (J.joined e)).1
  have opens e : (E false e).H.opens = (J.joined e).places := (freeFacts (J.joined e)).2.2.2.2.2.1
  have cut e : (K.joined e).cut = (J.joined e).cut := congrArg (fun y : type_of% (J.joined e).told => [y.1.tail - 1, y.1.rows - 1]) (other.like e).eq.1.2.1
  let A (P : ∀ i, (J.seat i).Room → PairPlans) : Fleet p128 := { (nfleet J t) with C i := { (nfleet J t).C i with W := (C i).W, plans := P i, tables := (C i).tables, verdict := (C i).verdict } }
  have key P (e : (fun i => ((nfleet J t).C i).plans) = P) c (e' : (fun e => (J.joined e).cut) = c) (a : (A P).Ready) (b : (A P).Tied x.own) (d : ∀ i m l, admits i m l → ((A P).C i).Met (x.own i) m l) : let T := (A P).narrowed standIn.own x.own admits
      Star.Below (I := J.tseated) (Compiler.Joint.service T (strapFiles (R := fun i => ((nfleet J t).C i).S.Both ((nfleet J t).C i).H × Salts) J.memberOf J.rootOf J.maker c (E true) ((A P).sides standIn.own x.own)) x.own).world
      (Star.Program.world (I := J.tseated) (seatsProgram t standIn) (leakOfAll fun i => (T.node i).tells (x.own i))) (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ 2 ^ 64 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
    subst e e'
    have k := Fleet.Bands.ringed (B := B) (y := fun _ => true) (admits := admits) (nfleet J t).first standIn.own (Fleet.duo_ready (F := (nfleet J t)) (first := (nfleet J t).first) (ready (J := J) t) a) b (tied t k') size
      tails
      (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [d i m l a, (f i).2.1 (quiet i) m]) work
      (fun i => ⟨(f i).2.2.2.1.1, (room.few.2.2 i).1⟩) only wide (fun _ => rfl) ⟨⟨room.few.1.1, room.few.2.1⟩, m, room.few.1.2⟩
      J.memberOf J.rootOf J.maker (fun e => (J.joined e).cut) some (E := E) (fun e => (other.like e).eq.2.2.2 (standIn.tied e) (x.tied e))
      (fun e => ⟨(J.joined e).both.certs, (J.joined e).both.tails, by
        rw [front]
        refine fun | true => ?_ | false => strap (J.joined e) (J.joined _) (J.same e).2 (standIn.tied e) (standIn.tied _) (congrArg standIn.rows (J.makes _).symm) _ _ fun _ _ _ _ => (J.tie e).sharesStamped (t (J.memberOf e))
        rw [← cut, ← show (K.joined e).both = (J.joined e).both from (other.like e).eq.1.2.2.2.2]
        exact strap (K.joined e) (K.joined _) (K.same e).2 (x.tied e) (x.tied _) (congrArg x.rows (J.makes _).symm) _ _ fun _ _ _ _ => (K.tie e).sharesStamped (t (J.memberOf e))⟩)
      (fun e => ⟨⟨(freeFacts (J.joined e)).2.1, (freeFacts (J.joined e)).2.2.1⟩, fun u => ⟨fun c => (shapes _ _ (J.same e).2 ((J.joined e).blank, (J.tie e).draws u.2.1) c).trans (congrArg (Star.Bond.order _ _ · c) (Seat.Tie.copyStamped (t _))), apart t (standIn := standIn) room e⟩⟩)
      (fun j => by simp only [opens]; exact (room.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le (bar := 2 ^ 64)
    exact cast (by computes) k
  exact key (fun i => (C i).plans) (funext fun _ => rfl) _ (funext cut).symm (ready (J := K) t) (tied (J := K) t k) fun i => (facts J t i (other.tables i) (x.own i) (room.renews i)).1
set_option maxHeartbeats 800000 in
theorem belowAcross [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) {q} (fewer : q ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) : let b := Proof.moved other standIn
    Star.Below (I := J.tcourt) (bare (J := J.runBy other) t x b :).world (Star.Program.world (I := J.tcourt) (program t standIn) (tells (J := J.runBy other) t x b :)) (inner (J := J.runBy other) t x b q :) (J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167) := by
  intro b
  obtain ⟨⟨_, ⟨good⟩⟩, nodes', files'⟩ := raw t room quiet k' k'
  obtain ⟨nodes, -, files⟩ := alone (J := J.runBy other) t x (standIn := b) (Proof.roomBy room) quiet
  let T := sites (J := J.runBy other) t x b; let U := sites t standIn standIn
  replace nodes i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((T.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes i; ⟨_, _, _, _, _, le_rfl, k⟩
  replace nodes' i : ∃ V g b z o, z.slots ≤ 2 ^ 24 ∧ Nonempty (((U.node i).narrow V g).Good b z o (2 ^ 53 + 2 ^ 48)) := let ⟨_, _, k⟩ := nodes' i; ⟨_, _, _, _, _, le_rfl, k⟩
  have few : U.m ≤ 16 ∧ U.n ≤ 2 ^ 16 := ⟨room.few.1.1, room.few.2.1⟩; have few' : T.m ≤ 16 := room.few.1.1
  have made : Nonempty (Σ s, Star.Meet (I := J.tseated) s (seatsProgram t standIn) (2 ^ 69) (2 ^ 26) (4 * 2 ^ 24 * Lifetime.turns) Lifetime.turns) ∧ ∀ σ m r a, ((seatsProgram t standIn).batch σ m r a).QueryBound (3 * 2 ^ 53) := by
    rw [← program_eq t standIn]
    exact ⟨⟨_, meet (x := standIn.own) good nodes' (fun r => ⟨files' standIn r, files' standIn r⟩) _ (by clear * - few; simp only [Kits.turn, U] at few ⊢; omega) _⟩,
      fun σ _ _ _ => Ride.qb_mono _ (((program_asks (files' standIn) good _).2 σ).1 _ _ _) (by norm_num [Kits.turn])⟩
  have := (court_upTo fewer (Mode := J.tseated.Mode) (Files := J.tseated.Published) (Note := Entry.Judge.Pairs) (K := Compiler.Joint.noStock) (node := noNode) (s := (bareSeats (J := J.runBy other) t x b :)) (P := seatsProgram t standIn) (ε := J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157) (told := leakOfAll fun i => (T.node i).tells (x.own i)) (admits := fun m => (T.node m.1).takes m.2) (p := 2 ^ 64)
    (meetOther (S := T) made.1.some.2 nodes files (by omega)) ⟨fun σ _ _ => Ride.qb_mono _ ((turn_asks (sizes := ⟨0, 0, 0, _, 0, 0⟩) nodes σ).1 _ _) (by norm_num), made.2⟩
    (fun q le run E => (across t room quiet k' k q le run E).trans (add_le_add le_rfl (by gcongr <;> first | (split <;> norm_num) | norm_num))) (x := fun j => j.elim0) (fun j => j.elim0) ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun j => j.elim0)
    (fun j => ⟨Compiler.Joint.noGood j⟩) Compiler.Joint.noRoot).1
  rwa [Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add (Lifetime.turns / 2 ^ 167 : ℝ≥0∞)] at this
end Hall.Once
end KL.Final
