-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootShownOnce.lean: statements 4 and 5 for kits under published roots, under all keys. After KL/FinalRootShown and KL/FinalRingOnce. -/
import KL.FinalRootShown
import KL.FinalRingOnce
noncomputable section
namespace KL.Final.Ring
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
variable {J : Ring} {x : J.circle.Secrets}
/-- As filesUnder, on the first copies of these provers. -/
def filesBelow (x : J.circle.Secrets) (provers : ∀ i, J.TaggedParts i) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) (P : J.Published) : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files :=
  strapsOn (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf (fun e => (J.ties.tie e).cut) (fun e => (E e).via Prod.fst) (fun i => ((provers i).node (J.site i).budget).sides (x.own i)) fun j => (P j).root
/-- The programs that give the roots' draws ask for no ID. -/
def Published.Nameless (P : J.Published) : Prop := ∀ j h, Star.Avoids h (¬HasUse [7] ·) (P j).draw
namespace Rules
variable (rules : Rules x) (P : J.Published)
def filesBelow (t : J.Tags) := Ring.filesBelow x (rules.proversAt t) (fun e => (J.circle.tie e).bound.wide.only ⟨_, rules.hand e⟩) P
def onceUnruledUnder : Service J.onceInterface := onceOver x fun t => taggedBesides x (rules.proversAt t) (rules.filesBelow P t)
/-- **The service**: Rules.onceService, with the published roots. -/
def onceServiceUnder : Service J.onceInterface := (rules.onceUnruledUnder P).underRule endRule
end Rules
variable (P : J.Published)
def onceDrawnUnder {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan J.onceInterface.Call)) : Service J.onceInterface :=
  Service.underRule endRule <| fromKeys keys <| drawnService fun c => (rules c).onceUnruledUnder P
def aheadAt (t : J.Tags) (own : ∀ i, (J.site i).member.Secrets) := Compiler.Joint.laying ((fleetAt t).sites own) (Compiler.Joint.faking (aheadStar P) (2 ^ 25) fun j => (P j).root)
def underAt (t : J.Tags) (standIn : J.circle.Secrets) := programAt t standIn (filesBelow standIn (proversAt t) (fun e => (J.circle.tie e).bound.wide.only (held standIn e)) P)
/-- **The simulators** of KL/FinalRootShown, which run the indexers and add the openings on their own answers. -/
def onceSimulatorUnder (standIn : J.circle.Secrets) := simulatorOnce (underAt P · standIn)
def onceSimulatorAhead (own : ∀ i, (J.site i).member.Secrets) := simulatorOnce (aheadAt P · own)
variable {P}
namespace Once
open _root_.KL.Final.Joined Ring.Proof
set_option maxHeartbeats 800000 in
theorem filedUnder (rules : Rules x) (P : J.Published) : let K := J.taking (adopting rules); let y : K.circle.Secrets := x.taking _; ∃ hands : Hands y, ∀ t,
    rules.filesBelow P t = filesBelow y (proversAt (J := K) t) (fun e => (K.circle.tie e).bound.wide.only (hands.held e)) P := by
  let T := adopting rules
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  have k Q E : filesBelow x Q E P = filesBelow x (fun i => pinned (Q i) (x.own i)) E P := rfl
  exact ⟨⟨held, rules.rows⟩, fun t => (k ..).trans ((congrArg₂ (filesBelow x · · P) (adopted t rules) (funext fun e => Bound.only_eq ..)).trans (k ..).symm)⟩
set_option maxHeartbeats 800000 in
theorem passUnder (t : J.Tags) (hands : Hands x) (P : J.Published) (rows : x.rows = P.rows) (h) : ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state =>
    filesBelow x (proversAt t) (fun e => (J.circle.tie e).bound.wide.only (hands.held e)) P fun i => (state.1 i).2.2.1).Begins h fun _ y => ∀ hash, endRule.on hash = h → Held t h y := by
  rintro a m hash rfl e
  let z : ((wheel J).star (proversAt t) (J.circle.tie · |>.bound.wide) hands.held).Secrets := { (wheel J).hands (proversAt t) (J.circle.tie · |>.bound.wide) hands.held x.own hands.held with y j := (P j).hand }
  obtain ⟨f, u, v⟩ := Star.begins_on z (fun j => (P j).drawing) J.ties.guard (fun _ => rfl) (endRule.on hash)
    (Q := fun e y => let i := J.ties.memberOf e; ((J.circle.tie e).bound.wideAt fun g => (Guarded.stack (J.site i).member.base.kernel g).bound ++ t (i, g)).Passes (endRule.on hash) y) (fun e r m d o u v => by
      let i := J.ties.memberOf e; let M := (J.site i).member; let F := M.footing (J.tables i); have k := first (x := x) t i (endRule.on hash) r m
      have p := Bound.passesBy (J.circle.tie e).bound (J.circle.tie (J.ties.maker (J.ties.rootOf e))).bound (J.ties.same e) (fun g => (Guarded.stack M.base.kernel g).bound ++ t (i, g)) M.base.kernel.describe F.passes F.meets.totals (x := hands.held e) (F.meets.totals.owes _)
        (x' := (P _).hand) ((hands.rows e).trans (congrFun rows _)) hash (hands.held _) (hands.held e, fun _ _ => 0, fun _ _ => 0) (A := (proversAt t i).node (J.site i).budget) (z := x.own i) (r' := r) r d o ⟨k.1, u, v⟩ rfl rfl k.2.1
      exact cast (by computes) p) a m e
  obtain ⟨_, u', v'⟩ := Star.begins_on z (fun j => (P j).drawing) (fun _ => false) (fun _ => rfl) (endRule.on hash) (Q := fun _ y => y.2.1.weights.head? = some 0) (fun e r m _ _ _ _ => (first (x := x) t _ _ r m).2.2) a m e
  cases u.symm.trans u'; exact ⟨f, u, v', v⟩
set_option maxHeartbeats 800000 in
theorem belowMeek (formed : J.Formed) (t : J.Tags) (held : ∀ e, (J.circle.tie e).bound.Hands) (room : J.HasOpenRoom) (nameless : P.Nameless) : let more := filesBelow x (proversAt t) (fun e => (J.circle.tie e).bound.wide.only (held e)) P
    (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more r)) ∧ ∀ r, (more r).QueryBound (2 ^ 60) := by
  have node := nodes t (x := x) formed (fun i => (room.renews i).1) fun i => Rooms.Proof.idle (J.staff i)
  have most := room.some; have m := fewRoots room
  have both {α h} : ∀ {a : RandomizedOracleAlgorithm α}, Star.Avoids h (¬HasUse [2, 3, 8, 12] ·) a → Star.Avoids h (¬HasUse [7] ·) a → Star.Avoids h (¬HasUse [2, 3, 7] ·) a := fun {a} => by
    induction a with
    | done => exact fun _ _ => trivial
    | query _ _ ih => exact fun u v => ⟨fun ⟨k, m, e⟩ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl; exacts [u.1 ⟨_, by decide, e⟩, u.1 ⟨_, by decide, e⟩, v.1 ⟨_, by decide, e⟩], ih _ u.2 v.2⟩
    | sample _ _ ih => exact fun u v i => ih i (u i) (v i)
  refine ⟨fun h ok u r => (Star.Avoids.each fun i => .step (u.sides (N := (sites t x fun i => (J.staff i).blank).node i) (let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g) _ _)).bind fun _ _ => (Star.Avoids.each fun j => ?_).bind fun _ _ =>
    (Star.Avoids.each fun e => (Star.Avoids.quiet (Star.own_quiet _)).bind fun _ _ => .step (u.bond ((Ridden.formed (J.circle.tie e).bound.each).2 (held e, fun _ _ => 0, fun _ _ => 0)) (held e, _, _) _ _ _)).map _, fun r => ?_⟩
  · let K := ((J.maker j).wide.only (P j).hand).stock (); have k : Compiler.Joint.Alone K := (Ridden.formed (D := (J.maker j).wide.only (P j).hand) fun _ => (J.maker j).each (P j).hand).1 ()
    exact ((both ((P j).drawing.aside h) (nameless j h)).more u.rest).bind fun d _ => (Star.Avoids.step (d := K.release () d)
      (have v := u.release (part := K.part.salted) [] ((K.committer () d.1).salted d.2) k.2.1 k.2.2.1 fun a b c => (k.2.2.2 () d.1 a b c).salted _; v.1.bind ((Star.only_side (v.2 1)).bind (Ride.only_pure _)))).map _
  refine QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.ties.m * (2 ^ 43 + (2 ^ 53 + 2 ^ 48 + 2)) + J.ties.k * (0 + (2 * (2 ^ 53 + 2 ^ 48) + 7))) ≤ _ by omega)
    (ManyProofsKit.qb_bind (Star.qb_each fun i => FewAlg.queryBound ((node i).choose_spec.choose_spec.some.turn.2 _ _).1.2) fun _ => ManyProofsKit.qb_bind (Star.qb_each fun j =>
      Star.Stock.from_few (Ridden.stockGood (D := (J.maker j).wide.only (P j).hand) (fun _ => (J.maker j).each (P j).hand) ()) _ (P j).drawing) fun _ => qb_done (Star.qb_each fun e => ManyProofsKit.qb_bind (Star.own_quiet _) fun _ => ?_) _)
  let t := (J.circle.tie e).bound
  exact FewAlg.queryBound (Ridden.few_made t.each (t.facts.2.2.2.1.trans (Nat.le_add_right ..)) (held e, fun _ _ => 0, fun _ _ => 0) (held e, _, _) _ _ _)
variable (formed : J.Formed) {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
include formed
set_option maxHeartbeats 1600000 in
theorem acrossUnder [Lifetime] (t : J.Tags) (hands : Hands x) (room : J.HasOpenRoom) (idle : Idle standIn.own) (k' : Tied standIn) (k : Tied x) (rows : x.rows = P.rows) (rows' : standIn.rows = P.rows) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x fun i => ((J.runBy other).staff i).blank
    Star.Below (I := J.taggedFace) (Compiler.Joint.service T (filesBelow x (proversAt (J := J.runBy other) t) (fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e)) P) x.own).world (Star.Program.world (I := J.taggedFace) (underAt P t standIn) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let Q i := (J.site i).provider.taking (J.tables i); let C := J.circle; let F := fleetAt t; let G := fleetAt (J := K) t
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  let B := F.duo (fun i => (G.C i).W) (fun i => (G.C i).tables) (fun i => (G.C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.members
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  let E (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := ((C.tie e).bound.wide.only (bif b then hands.held e else held standIn e)).via Prod.fst
  have front e : (E false e).front = C.guard e := (C.tie e).bound.facts.1
  have opens e : (E false e).H.opens = (C.tie e).places := (C.tie e).bound.facts.2.2.2.2.2.1
  have key := Fleet.Bands.ringed_on (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) G.first (fun i => (K.staff i).blank)
    (Fleet.duo_ready (F := F) (first := G.first) (ready t formed) (ready (J := K) t formed)) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k)) (Fleet.Tied.named (F := J.taggedFleet) (Keyed.tied k')) size (fun j => by simp only [F, (e _).1, Fleet.stamp_named]; exact (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp _ (J.tables _) _)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr ((Final.Keyed.Proof.fits (formed i) (J.staff i) ..).2 (idle i _)).met]) (fun i r c => (e i).2.2 r c ▸ show effort (((Q i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (Q i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.some.1, room.few⟩, fewRoots room, room.some.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := E) (fun e => ⟨((C.tie e).bound.wide.pull (bif · then hands.held e else held standIn e)).via Prod.fst, fun _ => rfl⟩)
    (G := fun j => (J.maker j).wide.only (P j).hand) (fun j => ⟨_, _, _, fun _ => (J.maker j).each (P j).hand⟩) (fun j => (P j).drawing)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun
        | true => ⟨((C.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (C.tie e).bound.carried (J.maker _) (C.same e).2 _ _ ((hands.rows e).trans (congrFun rows _)) d⟩
        | false => ⟨((C.tie e).bound.each (held standIn e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (C.tie e).bound.carried (J.maker _) (C.same e).2 _ _ ((held_rows standIn e).trans (congrFun rows' _)) d⟩⟩)
    (fun e => ⟨⟨(C.tie e).bound.facts.2.1, (C.tie e).bound.facts.2.2.1⟩, fun u => ⟨fun c => (C.tie e).bound.shapes (J.maker _) (C.same e).2 (P _).hand (held standIn e, u.2.1) c, fun y b => have b := (C.tie e).bound.facts.2.2.2.2.1 ▸ b; ⟨apart t room.apart e y b, (apartUnder standIn.own room e y b).2⟩⟩⟩)
    (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  exact cast (by computes) key
set_option maxHeartbeats 1600000 in
theorem acrossAhead [Lifetime] {own} (t : J.Tags) (hands : Hands x) (room : J.HasOpenRoom) (idle : Idle own) (k' : Together own) (k : Tied x) (rows : x.rows = P.rows) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) : let T := sites (J := J.runBy other) t x fun i => ((J.runBy other).staff i).blank
    Star.Below (I := J.taggedFace) (Compiler.Joint.service T (filesBelow x (proversAt (J := J.runBy other) t) (fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e)) P) x.own).world (Star.Program.world (I := J.taggedFace) (aheadAt P t own) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let Q i := (J.site i).provider.taking (J.tables i); let C := J.circle; let F := fleetAt t; let G := fleetAt (J := K) t
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  let B := F.duo (fun i => (G.C i).W) (fun i => (G.C i).tables) (fun i => (G.C i).verdict) x.own own
  choose places shows wide some fit using room.members
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  have front e : (C.tie e).bound.wide.front = C.guard e := (C.tie e).bound.facts.1
  have opens e : (C.tie e).bound.wide.H.opens = (C.tie e).places := (C.tie e).bound.facts.2.2.2.2.2.1
  have key := Fleet.Bands.ringed_laid (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) G.first (fun i => (K.staff i).blank)
    (Fleet.duo_ready (F := F) (first := G.first) (ready t formed) (ready (J := K) t formed)) (Fleet.Tied.named (F := K.taggedFleet) (Keyed.tied (J := K) k)) (fun i => fun | false, _ => (k' i).1 | true, s => (k' i).2 s) size (fun j => by simp only [F, (e _).1, Fleet.stamp_named]; exact (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp _ (J.tables _) _)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr ((Final.Keyed.Proof.fits (formed i) (J.staff i) ..).2 (idle i _)).met]) (fun i r c => (e i).2.2 r c ▸ show effort (((Q i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (Q i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.some.1, room.few⟩, fewRoots room, room.some.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (D := fun e => (C.tie e).bound.wide) hands.held (fun e => (⟨_, (C.tie e).hand (C.tie e).blank.2⟩, fun _ _ => 0, fun _ _ => 0)) (aheadStar P).node
    (G := fun j => (J.maker j).wide.only (P j).hand) (fun j => ⟨_, _, _, fun _ => (J.maker j).each (P j).hand⟩) (fun j => (P j).drawing)
    (fun e => ⟨_, _, (C.tie e).bound.each, (C.tie e).bound.each _, fun d _ => (C.tie e).bound.carried (J.maker _) (C.same e).2 _ _ ((hands.rows e).trans (congrFun rows _)) d⟩) (fun e => by rw [front]; rfl)
    (fun e => ⟨⟨(C.tie e).bound.facts.2.1, (C.tie e).bound.facts.2.2.1⟩, fun c => (C.tie e).bound.shapes (J.maker _) (C.same e).2 (P _).hand _ c, fun y b => have b := (C.tie e).bound.facts.2.2.2.2.1 ▸ b; ⟨apart t room.apart e y b, (apartUnder own room e y b).2⟩⟩)
    (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  exact cast (by computes) key
omit formed in
set_option maxHeartbeats 800000 in
theorem servesUnder [Lifetime] (formed : J.FormedOnce) (room : J.HasOpenRoom) (rows : x.rows = P.rows) (nameless : P.Nameless) {Y : J.Tags → Star.Program J.taggedFace _ _}
    (near : ∀ tables t, let K := J.runBy { other with tables }; let y : K.circle.Secrets := x.taking tables; ∀ hands : Hands y, Tied y → ∀ q ≤ Lifetime.turns * 2 ^ 56, let T := sites (J := K) t y fun i => (K.staff i).blank
      Star.Below (I := J.taggedFace) (Compiler.Joint.service T (filesBelow y (proversAt (J := K) t) (fun e => (K.circle.tie e).bound.wide.only (hands.held e)) P) y.own).world (Star.Program.world (I := J.taggedFace) (Y t) (leakOfAll fun i => (T.node i).tells (y.own i)))
        (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ Lifetime.turns * 2 ^ 50 then 156 else 154) + Lifetime.turns / 2 ^ 157)) :
    let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.circle.limits (OnceServed x :) ∧ ZeroKnowledgeBy (simulatorOnce Y) service (Circle.leak x :) J.circle.limits error
    (∀ rules : Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k (rules : Rules x) : (HoldsInEveryRun (I := J.onceInterface) (rules.onceUnruledUnder P) J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view) ∧ (rules.onceUnruledUnder P).AsksAtMost (2 ^ 62) (2 ^ 54) 0 ∧
      ZeroKnowledgeBy (I := J.onceInterface) (simulatorOnce Y) (rules.onceUnruledUnder P) (Circle.leak x :) J.circle.limits (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
    obtain ⟨k, _, e'⟩ := filed rules; obtain ⟨hands, e⟩ := filedUnder rules P
    let o : J.Other := { other with tables := adopting rules }
    have n := room.some.1; have := Lifetime.least
    have near t := near _ t hands k J.onceQueries (by unfold onceQueries; omega)
    rw [if_pos (by unfold onceQueries; omega)] at near
    rw [Rules.onceUnruledUnder]; simp only [(e' _ _).1, e]
    have all := And.intro (served (J := J.runBy o) formed k (passUnder · hands P rows)) (hidden (J := J.runBy o) (x := x.taking o.tables) formed (fun i => (room.renews i).1) n (fun t => belowMeek (J := J.runBy o) (formed' formed) t hands.held { room with } nameless) near)
    exact cast (by computes) all
  exact ⟨fun rules => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules).1 (fun _ _ _ => id) run h view seen h rfl, fun run => ((k rules).2.2.underRule endRule_rare run).imp_left (·.trans ruled)⟩,
    fun _ rules keys => ⟨keyed_holds (I := J.onceInterface) keys (fun _ _ _ => id) fun c => (k (rules c)).1, undrawn (keyed_hides (I := J.onceInterface) (e := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) keys (fun c => (k (rules c)).2) ruled
      (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 62) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
end Once
variable (formed : J.FormedOnce) (room : J.HasOpenRoom) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} (rows : x.rows = P.rows) (nameless : P.Nameless)
include formed room rows nameless
/-- **4 and 5 under published roots and all keys**. -/
theorem published_servesOnce [Lifetime] {standIn : J.circle.Secrets} (idle : Idle standIn.own) (stands : Tied standIn) (given : standIn.rows = P.rows) :
    let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.circle.limits (OnceServed x :) ∧ ZeroKnowledgeBy (onceSimulatorUnder P standIn) service (Circle.leak x :) J.circle.limits error
    (∀ rules : Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  Once.servesUnder formed room rows nameless (Y := (underAt P · standIn)) fun tables t hands k => Once.acrossUnder (other := { other with tables }) (x := x.taking tables) (Once.formed' formed) t hands room idle stands k rows given
variable {own : ∀ i, (J.site i).member.Secrets} (idle : Idle own) (stands : Together own)
include idle stands
/-- **The same at any published weights**. -/
theorem published_servesOnceAtAnyWeights [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.circle.limits (OnceServed x :) ∧ ZeroKnowledgeBy (onceSimulatorAhead P own) service (Circle.leak x :) J.circle.limits error
    (∀ rules : Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  Once.servesUnder formed room rows nameless (Y := (aheadAt P · own)) fun tables t hands k => Once.acrossAhead (other := { other with tables }) (x := x.taking tables) (Once.formed' formed) t hands room idle stands k rows
end KL.Final.Ring
