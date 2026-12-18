-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootRing.lean: kits under roots hide after every short table of answers. The simulator makes the one-time indexes on the table, as the indexer does. After KL/RingOnce and KL/KeyedOnceRootRing. -/
import KL.PickedRootCount
import KL.PickedAt
import KL.KeyedOnceRootRing
import KL.KeyedOnceKitsMix
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
noncomputable section
namespace FlashProve.Compiler.Joint
open VerifiableInference Star Given
open scoped ENNReal Classical
variable {Report : Type} {l : QueryLog}
/-- A program's simulator, begun on a table. -/
abbrev from' {I : Interface} [Inhabited I.Package] {A B} (P : Program I A B) (table : VerifiableInference.Table) : ServiceSimulator I A B := (P.simulatorFrom table).extend (same I).remembering
theorem remembersAt {n X} {node : Fin n → Node Report} {x : ∀ i, (node i).Secrets} {s : Service ((nodes node).also X)} {P : Program _ _ _} {limits ε} (near : @Star.At.Below ⟨l⟩ _ s.world (P.world (leakOfAll fun i => (node i).tells (x i))) limits ε) :
    Hidden l (from' P (l.lookup ·)) s (leakOfAll fun i => (node i).leak (x i)) limits ε := fun run => by
  let _ : Star.At.Given := ⟨l⟩
  rw [show (leakOfAll fun i => (node i).leak (x i)) = fun b => PMF.pure (leakOfAll (fun i => (node i).tells (x i)) b) from funext fun b => congrFun (Node.leak_eq ..) _]
  exact ⟨Star.At.chance_eq (α := ServiceView _) _ ▸ Star.At.remembered (fun run => Star.At.Program.lazy _ _ run ▸ near.near run) run, remembering_consistent _ _ _ _ run⟩
end FlashProve.Compiler.Joint
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Joint
open scoped Classical
theorem shutFrom {Report : Type} {Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (first) (more : _ → RandomizedOracleAlgorithm X) (k) {most} (small : ∀ e m, ((S.life e).Q m).slots ≤ most) (L leak n all) (room : n * most ≤ all) :
    Nonempty (Shut (cutWorld (firstSlots k) ((from' (program S first more) L).world leak n)) ((from' (programSome S first more k) L).world (trimmedLeak (Option.map (·.take k)) leak) n) (lawOf (drawBytes 32)) Hit n all) := by
  let g := Trim.before (Joint.turns S X) ((Trim.all (I := Ride.Linked Unit Report) (fun e => life (S.life e) k (S.life e).any (small e)) S.toKits.program.start).also (Joint.copies (more ∘ Joint.draws S first)).start)
  refine ⟨g.worldFrom ?_ L leak n _ room⟩
  refine Ends.bind (P := fun s => ∀ e, (s.2.2.1 e).2.2.2.2 = []) ((Ends.any _).bind fun _ _ => (Ends.any _).bind fun _ _ => .done fun _ => rfl) fun s u => ?_
  refine (Ends.any _).bind fun y _ => .done ⟨⟨rfl, rfl, fun e => ⟨rfl, fun _ _ => rfl, ?_⟩⟩, ?_⟩
  · exact congrArg (_, _, ·) (by rw [u e]; rfl)
  · show ∑ e, Node.shut (s.2.2.1 e).2.2 = 0
    exact Finset.sum_eq_zero fun e _ => congrArg (List.countP _) (u e)
end FlashProve.Compiler.OwnSlot
namespace KL.Final.Ring.Once
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open _root_.KL.Final.Joined Ring.Proof
variable {J : Ring} (t : J.Tags) (formed : J.Formed) {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
include formed
set_option maxHeartbeats 1600000 in
theorem acrossAt [Star.At.Given] [Lifetime] (hands : Hands x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) (q) (le : q + Star.At.size ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x standIn.own
    Star.At.Below (I := J.taggedFace) (Compiler.Joint.service T (filesOf x (proversAt (J := J.runBy other) t) fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e)) x.own).world
      (Star.Program.world (I := J.taggedFace) (programAt t standIn (ownFiles t standIn)) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q + Star.At.size ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 160 + 4 * Star.At.law Star.At.stuck) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let C := J.circle; let F := fleetAt t; let G := fleetAt (J := K) t
  let B := F.duo (fun i => (G.C i).W) (fun i => (G.C i).tables) (fun i => (G.C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.roots.members
  obtain ⟨-, -, m, -⟩ := alone standIn room quiet
  have idle i (m : J.Tagged i) := (Final.Keyed.Proof.fits (formed i) (J.staff i) (standIn.own i) m.1 m.2.1 m.2.2 []).2 (Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (Keyed.nothing _))
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  let E (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst
  have front e : (E false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (E false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  have key := Fleet.Bands.ringedAt (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) G.first standIn.own
    (Fleet.duo_ready (F := F) (first := G.first) (ready t formed) (ready (J := K) t formed)) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k)) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k')) size
    (fun j => by simp only [F, (e _).1, Fleet.stamp_named]; exact (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp _ (J.tables _) _)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr (idle i m).met])
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.roots.few.1, room.few⟩, m, room.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := E) (fun e => (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ | false => strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c,
      fun y b => ⟨apart t room.roots.apart e y ((freeFacts (J.ties.tie e)).2.2.2.2.1 ▸ b), (Ring.Proof.apart (standIn := standIn) room.roots e y b).2⟩⟩⟩)
    (fun j => by simp only [opens]; exact (room.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  exact cast (by computes) key
end KL.Final.Ring.Once
namespace KL.Keyed.Ring
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Given Final.Ring
open scoped ENNReal Classical
variable {J : Final.Ring} {l : QueryLog}
/-- The simulator makes the one-time indexes on the given answers and on new ones, and then runs a program under their tags. -/
def behindFrom (program : J.Tags → Star.Program J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ))) (l : QueryLog) : ServiceSimulator J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  .behind (J.making.asExperimentStep.withValues (l.lookup ·)) fun made L => Compiler.Joint.from' (program (tagsOf made)) (Given.joined l L)
/-- **The service's simulator**, at tables, secrets and rows of its own. It opens the first slot alone. -/
def innerFrom (standIn : J.circle.Secrets) := behindFrom fun t => Compiler.Joint.programSome ((fleetAt t).sites standIn.own) ((fleetAt t).firsts standIn.own) (ownFiles t standIn) 1
variable [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Final.Ring.Tied standIn) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem tagsHide (k : Final.Ring.Tied x) (hands : Final.Ring.Proof.Hands x) (t : J.Tags) {q} (le : q + l.length ≤ Lifetime.turns * 2 ^ 50) : let K := J.runBy other
    Hidden (I := J.taggedFace) l (Compiler.Joint.from' (programAt t standIn (ownFiles t standIn)) (l.lookup ·)) (taggedBesides (J := K) x (proversAt (J := K) t) (filesOf (J := K) x (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e)))
      (leakOfAll fun i => leakWithLinks ((K.staff i).tagged.best.tells (x.own i))) (Final.Ring.Keyed.tags (J := K) x q) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro K
  let _ : Star.At.Given := ⟨l⟩
  have near := Final.Ring.Once.acrossAt t (Final.Ring.Once.formed' formed) hands room quiet stands k q (le.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos (show q + Star.At.size ≤ _ from le), ← stuck_law] at near
  have z := Compiler.Joint.remembersAt (node := (Final.Ring.Once.sites (J := K) t x standIn.own).node) near
  rw [Final.Ring.Once.besides_eq (J := K) t (Final.Ring.Once.formed' (J := K) formed) standIn.own]
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
/-- **Hidden with all slots**, for any service that first makes the indexes and then serves by these rules under their tags. -/
theorem wholeHides (rules : Final.Ring.Rules x) {t : Service J.taggedFace} {q} (le : q + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50)
    (real : Mix.Real (I := J.taggedFace) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Hidden (I := J.taggedFace) l (behindFrom (fun t => programAt t standIn (ownFiles t standIn)) l) t (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i)))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l) := by
  intro C
  obtain ⟨k, hands, e⟩ := Final.Ring.Once.filed rules
  let o : J.Other := { other with tables := Final.Ring.Proof.adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2] at real
  have n := room.roots.few.1
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1 i)).1
  have z := Given.behind (I := J.taggedFace) (X := J.Made) (l := l) (t := t) (s := fun made => let u := tagsOf (J := J) made; taggedBesides (J := J.runBy o) y (proversAt (J := J.runBy o) u) (filesOf (J := J.runBy o) y (proversAt (J := J.runBy o) u) fun e => ((J.runBy o).circle.tie e).bound.wide.only (hands.held e))) (S := fun made T => Compiler.Joint.from' (programAt (J := J) (tagsOf made) standIn (ownFiles (J := J) (tagsOf made) standIn)) T) first (cast (by computes) real) (Mix.ideal_behind _)
    fun made l' u => tagsHide formed room quiet stands (other := o) (x := y) k hands (tagsOf (J := J) made) (l := l') (q := q) (by omega)
  exact cast (by computes) z
set_option maxHeartbeats 1600000 in
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
/-- **Hidden**, under the rule and with the first slot alone. -/
theorem onceHidesAt (rules : Final.Ring.Rules x) {t : Service J.taggedFace} {q} (le : q + l.length + 2 ^ 46 ≤ Lifetime.turns * 2 ^ 50)
    (real : Mix.Real (I := J.taggedFace) J.making.asExperimentStep t fun made => let u := tagsOf (J := J.runBy other) made; taggedBesides (J := J.runBy other) x (rules.proversAt (J := J.runBy other) u) (rules.filesAt (J := J.runBy other) u)) :
    let C i := (Final.Rooms.Proof.adopting (rules.routine i)).tagged
    Hidden (I := J.taggedFace) l (innerFrom standIn l) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun i => leakWithLinks ((C i).best.tells (x.own i))))
      (.all (fun i move requests => move.elim (requests = []) ((C i).Fits (x.own i) · requests)) Lifetime.turns q (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 160 + 4 * stuckAt l + stuckAt l + q * ((Lifetime.turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) :=
  trimmed OwnSlot.hit_rare _ (Mix.ideal_behind _) (Mix.ideal_behind _) (wholeHides formed room quiet stands rules le real).underRule
    (fun made L n few => (OwnSlot.shutFrom _ _ _ 1 (onceSlots (tagsOf made) standIn.own) _ _ n _ (Nat.mul_le_mul_right _ few)).some) fun _ _ => remembering_consistent _ _ _ _
end KL.Keyed.Ring
