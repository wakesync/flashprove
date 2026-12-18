-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgainLater.lean: statements 4 and 5 under all keys where a turn ties a kit's present copy once more, the first or a renewed one, at any time. Built only: no program checks RoomLater, which is shown met at 0 tries alone. Room is counted for all tries on all copies, as if each were made. Only statement 5 speaks of the files that a further tie shows. After KL/FinalAgain. -/
import KL.FinalAgain
import KL.AgainLater
noncomputable section
namespace KL.Final.Ring.Again
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
variable {J : Ring} (G : J.Again)
/-- Copies and their further tries. -/
def allTies : ℕ := ∑ i, (G.tries i + 1) * ((J.site i).budget.links + 1)
/-- As HasRoom, where each copy of a kit, the renewed ones too, is tied so many times more. -/
structure RoomLater : Prop where
  ring : J.HasRoom
  few : G.allTies ≤ 2 ^ 16
  tails : ∀ j, let half := J.halfOf j; ∑ i, ∑ guard with G.tree (J.master i guard) = j, (G.tries i + 1) * (J.site i).points guard ≤ half.code.skip ∧ 2 * (Finset.univ.filter (G.tree · = j)).card + half.code.skip ≤ half.tail
  pads : ∀ i, G.tries i = 0 ∨ let C := J.fleet.C i; ∀ D ∈ [C, C.atLink (J.fleet.L i) (J.fleet.K i)], ∀ guard, (D.S.toPair.side guard).Tries (D.S.plansOf D.H guard).viewOnce (G.tries i)
abbrev laterFace (J : Ring) : Interface := J.taggedFace.retied (Fin J.n)
/-- Tails and salts of masters and copy are kept, all else is new. -/
def kept {p a b c d} (x y : (Tape p a b × Tape p c d) × Salts) : (Tape p a b × Tape p c d) × Salts := ((graft x.1.1 y.1.1, graft x.1.2 y.1.2), Compiler.Again.grafted x.2 y.2)
/-- The kits on the trees, with roots and twins. **A turn that names a kit** makes its first proofs or its last link once more and shows them, up to G.tries times for each copy. -/
def taggedLater (x : J.circle.Secrets) (provers : ∀ i, J.TaggedParts i) (keep : ∀ i, (provers i).later.Fresh → (provers i).later.Fresh → (provers i).later.Fresh)
    (roots : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) : Service (laterFace J) :=
  (Proof.taggedWith G x provers roots).retying (fun σ i => (σ.1 i).1.count .link)
    (fun σ i => (Compiler.Joint.tieAgain ((provers i).node (J.site i).budget) (x.own i) kept (keep i) (σ.1 i).2.1 (σ.1 i).2.2.1).bind fun files => .done (some (.inr files))) G.tries none
/-- As Ring.stamping. First proofs that are made again get the openings of the one-time indexes too. -/
def stampingLater (made : J.Made) : Recast (laterFace J) (J.circle.interface.Mode ⊕ Fin J.n) J.circle.interface.Published J.keyedInterfaceAsRun.BatchFile := let R := Ring.stamping made
  { Known := R.Known × (Fin J.n → Commitment), start c p := do pure (← R.start c p, fun i => (p.1 i).1)
    shows p k := R.shows p k.1, mode k := Sum.map (R.mode k.1) id, back := Sum.map R.back id, back_mode k := fun | .inl m => congrArg _ (R.back_mode k.1 m) | .inr _ => rfl
    part := R.part
    file k := fun
      | .inl m, file => R.file k.1 m file
      | .inr i, some (.inr [files]) => do pure (some (.inr [newly (← (J.site i).rooms.outer.paste (made i) (k.2 i, files.safeguardCommitment) (files.weights, files.safeguardWeights)) files]), id)
      | .inr _, _ => pure (none, id) }
abbrev laterAsRun (J : Ring) : Interface := J.onceInterfaceAsRun.retied (Fin J.n)
abbrev laterInterface (J : Ring) : Interface := naming (laterAsRun J)
def addingLater (J : Ring) : Recast ((laterFace J).also J.Made) (laterAsRun J).Mode (laterAsRun J).Published J.keyedInterfaceAsRun.BatchFile :=
  Recast.behind stampingLater (Sum.map (fun m => ⟨m.1, m.2.map fun z => ((J.site m.1).rooms.named z).1⟩) id) Beside.keyedPart (fun _ => rfl) fun made published => (published, fun i => stampsOf (made i))
variable (x : J.circle.Secrets)
def routeLater (asked : (laterAsRun J).Mode) (requests : List ClientRequest) : (laterAsRun J).Mode := asked.map (Circle.route x · requests) id
def labelsLater : Labels (laterAsRun J).Mode (Option ℕ) := { Member.classes with label := Sum.elim (Ring.Proof.labels x).label fun _ _ => none }
def overLater (tagged : J.Tags → Service (laterFace J)) : Service (laterInterface J) :=
  routed (I := laterAsRun J) (routeLater x) (Service.grading (I := laterAsRun J) ((Service.after J.making.asExperimentStep fun made => tagged (tagsOf made)).recast (addingLater J) :) (labelsLater x))
variable {x} in
def unruledLater (rules : Rules x) : Service (laterInterface J) := overLater x fun t => G.taggedLater x (rules.proversAt t) (fun _ => kept) (rules.filesAt t)
variable {x} in
def drawnLater {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan (laterInterface J).Call)) : Service (laterInterface J) := Service.underRule endRule <| fromKeys keys <| drawnService fun c => G.unruledLater (rules c)
/-- **The simulator** makes all tries ahead, at these stand-in secrets, and shows each when it is asked. -/
def simulatorLater : ServiceSimulator (laterInterface J) ((laterAsRun J).Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := laterAsRun J) (ServiceSimulator.grading (I := laterAsRun J) ((addingLater J).simulator (J.indexes.simulator (I := laterFace J) Function.curry fun t =>
    (((fleetAt t).onTrees G.tree).laterProgram G.tries x.own (ownFiles t x)).simulator.extend (Star.same _).remembering)) Member.classes)
/-- A further tie tells nothing. -/
def leakLater (batch : VerifiableInference.Batch (laterAsRun J).Mode) : PMF (((laterAsRun J).Mode × List (Option ℕ) × Option (List Bool × List ℕ)) × Option (List ℕ)) :=
  batch.mode.elim (fun m => (Circle.leak x ⟨m, batch.members⟩).map (Prod.map (Prod.map .inl id) id)) fun i => PMF.pure ((.inr i, batch.corrupted.map fun _ => none, none), none)
/-- Without the further ties all is served as in OnceServed. -/
def ServedLater (hash : Hash) (view : ServiceView (laterInterface J)) : Prop := let own := (KL.asRun view).untied
  ServedUnder x hash { own with published := own.published.1 } own.published.2 ∧ ∀ shown ∈ view.batches, shown.2.1.1.map (fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) id = shown.1
def errorLater [Lifetime] : ℝ≥0∞ := (G.allTies + 1) * Lifetime.turns / 2 ^ 156
namespace Later
open _root_.KL.Final.Joined Ring.Proof Ring.Keyed Ring.Once Again.Proof
variable {x}
theorem pinned_eq (P keep more) : G.taggedLater x P keep more = G.taggedLater x (fun i => pinned (P i) (x.own i)) keep more := rfl
theorem adopted_eq (rules : Rules x) (t more) : G.taggedLater x (rules.proversAt t) (fun _ => kept) more = taggedLater (J := J.taking (adopting rules)) ⟨G.tree, G.tries, G.same, G.frames⟩ (x.taking _) (proversAt t) (fun _ => kept) more := by
  have k {P P' : ∀ i, J.TaggedParts i} (e : P = P') (a a') (same : HEq a a') : G.taggedLater x P a more = G.taggedLater x P' a' more := by subst e; cases same; rfl
  exact (pinned_eq G ..).trans ((k (adopted t rules) _ _ HEq.rfl).trans (pinned_eq (J := J.taking (adopting rules)) ⟨G.tree, G.tries, G.same, G.frames⟩ (x := x.taking _) ..).symm)
section
theorem tieMeek {N : Star.Node ℕ} (shaped : Compiler.Joint.Shaped N) {z a} (node : ∃ b o, Nonempty (N.Good b z o a)) (x re re' now ρ) :
    (∀ h ok, Shy h ok → Star.Avoids h ok (Compiler.Joint.tieAgain N x re re' now ρ)) ∧ (Compiler.Joint.tieAgain N x re re' now ρ).QueryBound a := by
  obtain ⟨_, _, ⟨g⟩⟩ := node
  obtain _ | c := now
  · exact ⟨fun h ok u => (u.outset shaped ..).map _, qb_done (Nat.zero_add a ▸ ManyProofsKit.qb_bind g.form.draws.1 fun _ => qb_done (FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (g.turn.2 x _).1.1 (fun _ _ => Counted.done trivial) le_rfl)) _) _⟩
  exact ⟨fun h ok u => (Star.Avoids.quiet shaped.1.2.1).bind fun f _ => (Star.Avoids.step (d := (N.honest.afterLink N.later _ _).release _ _ ρ) ((u.both ((shaped.2 ..).2 _ _).1).1.bind (Ride.only_pure _))).map _,
    Nat.zero_add a ▸ ManyProofsKit.qb_bind g.draw fun _ => qb_done (FewAlg.queryBound (g.turnLater ..).1) _⟩
variable (t : J.Tags) (formed : J.Formed)
variable {G} in
theorem tailsLater (room : G.RoomLater) (j) : let F := fleetAt t; ∑ i, ∑ c with G.tree (F.base i c) = j, ((G.tries i + 1) * (F.C i).points false c + (F.budget i).links * ((G.tries i + 1) * (F.C i).points true c)) ≤ (F.stampOf j).skip ∧
    2 * (Finset.univ.filter (G.tree · = j)).card + (F.stampOf j).skip ≤ (F.stampOf j).tail := by
  dsimp only; rw [stamp]
  refine (room.tails j).imp_left (le_of_eq_of_le (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_))
  simp only [(Fleet.same_named (F := J.taggedFleet) (y := namesAt t) _).1]; unfold Site.points; rw [Nat.mul_left_comm, ← Nat.mul_add]; rfl
include formed
set_option maxHeartbeats 800000 in
theorem later_eq (blank more) : G.taggedLater x (proversAt t) (fun _ => kept) more = Compiler.Joint.retying (sitesOn G t x blank) x.own (fun _ => kept) (fun _ => kept) G.tries more := by
  unfold taggedLater taggedWith; rw [← Once.masters t formed blank]; computes
set_option maxHeartbeats 800000 in
theorem meekly (renews : J.circle.Renews) (few : J.n ≤ 16) {more} (shy : ∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more r)) (files : ∀ r, (more r).QueryBound (2 ^ 62)) : let s := G.taggedLater x (proversAt t) (fun _ => kept) more
    Timid s ∧ s.AsksAtMost (2 ^ 63) (2 ^ 53 + 2 ^ 48) 0 ∧ s.start.QueryBound (2 ^ 63) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound (2 ^ 55)) ∧ ∀ i y, (s.part σ i y).QueryBound 0 := by
  let T := sitesOn G t x fun i => (J.staff i).blank
  have node := Once.nodes t (x := x) formed renews fun i => Rooms.Proof.idle (J.staff i)
  have k := meek G t (x := x) formed renews few shy files
  have tie i := tieMeek (N := T.node i) (let ⟨_, _, ⟨g⟩⟩ := node i; Troupe.shaped g) (node i) (x.own i) kept kept
  dsimp only at k ⊢; rw [with_eq G t formed fun i => (J.staff i).blank] at k; rw [later_eq G t formed fun i => (J.staff i).blank]
  exact ⟨Retie.timid k.1 fun h ok u σ i => ((tie i _ _).1 h ok u).map _, Retie.asks k.2.1 fun σ i => qb_done (tie i _ _).2 _, Retie.steps_ask k.2.2.1 k.2.2.2 fun σ i => qb_done (Ride.qb_mono _ (tie i _ _).2 (by norm_num)) _⟩
variable {G} {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 1600000 in
theorem near [Lifetime] (hands : Hands x) (room : G.RoomLater) (quiet : standIn.Quiet) (k' : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) (k : Ring.Tied x ∧ (G.runBy other).Tied (rowsHeld x)) (q) (le : q ≤ Lifetime.turns * 2 ^ 50) : let T := sitesOn (G.runBy other) t x standIn.own
    Star.Below (I := laterFace J) (Compiler.Joint.retying T x.own (fun _ => kept) (fun _ => kept) G.tries (filesOf x (proversAt (J := J.runBy other) t) fun e => ((J.runBy other).circle.tie e).bound.wide.only (hands.held e))).world
      (Star.Program.world (I := laterFace J) (((fleetAt t).onTrees G.tree).laterProgram G.tries standIn.own (ownFiles t standIn)) (Compiler.Joint.laterTold T x.own))
      ((Limits.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)).retied _) (G.allTies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let F := fleetAt t; let E := fleetAt (J := K) t
  let B := F.duo (fun i => (E.C i).W) (fun i => (E.C i).tables) (fun i => (E.C i).verdict) x.own standIn.own
  have idle i (m : J.Tagged i) := (Final.Keyed.Proof.fits (formed i) (J.staff i) (standIn.own i) m.1 m.2.1 m.2.2 []).2 (Rooms.Proof.fitted (J.staff i) _ _ [] (quiet i _) (Keyed.nothing _))
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((F.C i).S.plansOf (F.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  have e i := Fleet.same_named (F := J.taggedFleet) (y := namesAt t) i
  have ties : ∑ i, (G.tries i + 1 + (J.site i).budget.links * (G.tries i + 1)) = G.allTies := Finset.sum_congr rfl fun _ _ => by ring
  choose places shows wide some fit using room.ring.roots.members
  obtain ⟨-, -, m, -⟩ := alone standIn room.ring quiet
  let C := J.circle
  let A (b : Bool) e : Ridden p128 Unit ((F.C (C.memberOf e)).S.Both (F.C _).H × Salts) := bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst
  have front e : (A false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (A false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  have key := Fleet.Bands.ringedLater G.tries (B := B) (y := fun _ => true) (admits := fun i => (K.staff i).tagged.Fits (x.own i)) E.first standIn.own
    (Fleet.duo_ready (F := F) (first := E.first) (Once.ready t formed) (Once.ready (J := K) t formed)) (trees G t) (cast (by computes) (Fleet.Tied.named (F := K.taggedFleet) (y := namesAt (J := K) t) (Keyed.tied (J := K) k.1))) (cast (by computes) (Fleet.Tied.named (F := J.taggedFleet) (y := namesAt t) (Keyed.tied k'.1))) (cast (by computes) (on (G.runBy other) t k.2)) (cast (by computes) (on G t k'.2)) size
    (cast (by computes) (tailsLater t room))
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [(congrFun₃ (Troupe.same_named (C := (K.staff i).tagged.best) (namesAt t i)).1 ..).mpr a.met, (congrFun₃ (Troupe.same_named (C := (J.staff i).tagged.best) (namesAt t i)).1 ..).mpr (idle i m).met])
    (fun i r c => (e i).2.2 r c ▸ show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.ring.renews i).1.2.2, (room.ring.renews i).2⟩) (fun | i, false => room.ring.spares i false | i, true => room.ring.spares i true) (fun i => ⟨(room.pads i).imp_right fun u => fun | false => cast (by computes) (u _ (.head _) false) | true => cast (by computes) (u _ (.head _) true),
      (room.pads i).imp_right fun u => fun | false => cast (by computes) (u _ (.tail _ (.head _)) false) | true => cast (by computes) (u _ (.tail _ (.head _)) true)⟩) wide (fun _ => rfl) ⟨⟨room.ring.roots.few.1, ties.trans_le room.few⟩, m, room.ring.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := A) (fun e => (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ | false => strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c,
      fun y b => ⟨Once.apart t room.ring.roots.apart e y ((freeFacts (J.ties.tie e)).2.2.2.2.1 ▸ b), (Ring.Proof.apart (standIn := standIn) room.ring.roots e y b).2⟩⟩⟩)
    (fun j => by simp only [opens]; exact (room.ring.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
  rw [← ties]
  exact cast (by computes) key
end
variable (formed : J.FormedOnce)
include formed
omit G formed in
theorem addsUpTo (made : J.Made) {a b c} (once : (Ring.stamping made).Asks a b) (cheap : ∀ i cs files, (((J.site i).rooms.outer.stamp (made i)).paste cs files).asExperimentStep.QueryBound c) (le : c ≤ b) : (stampingLater made).Asks a b := by
  have then' {α β : Type} {a : DeterministicOracleAlgorithm α} {n} (g : α → β) (u : a.asExperimentStep.QueryBound n) : (a >>= fun y => pure (g y)).asExperimentStep.QueryBound n := Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ u
  refine ⟨fun c p => then' _ (once.1 c p), ?_⟩
  rintro k (m | i) f; · exact once.2 k.1 m f
  obtain _ | _ | _ | ⟨_, _ | _⟩ := f
  on_goal 4 => exact then' _ (Ride.qb_mono _ (cheap ..) le)
  all_goals exact trivial
omit G in
theorem adds (made : J.Made) : (stampingLater made).Asks (J.n * (2 ^ 53 + 2 ^ 49)) (5 * 2 ^ 47 + 4) := addsUpTo made (Once.adds formed made) (fun i => (Rooms.cheap (formed.1 i)).2 (made i)) (by norm_num)
omit G in
theorem keepsLater [Lifetime] (q made k) : ∀ m l, ((Keyed.plain x).retied _).admits m l → ((Keyed.tags x q).retied _).admits ((stampingLater made).mode k m) l
  | .inl m, l, y => keepsStamped formed q made k.1 m l y
  | .inr _, _, y => y
omit G formed in
theorem routes [Lifetime] : ∀ m l, (J.circle.limits.retied _).admits m l → let m' := routeLater x m l
    ((Keyed.plain x).retied _).admits m' (l.map ((labelsLater x).tag m')) ∧ m'.map (fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) id = m
  | .inl m, l, y => (keeps x x m l y).imp_right (congrArg Sum.inl)
  | .inr _, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
omit G in
set_option maxHeartbeats 1600000 in
theorem served [Lifetime] {tagged : J.Tags → Service J.taggedFace} {copy : ∀ t, (tagged t).State → Fin J.n → ℕ} {tie : ∀ t, (tagged t).State → Fin J.n → RandomizedOracleAlgorithm J.taggedFace.BatchFile} {most} (found : ∀ t, HoldsInEveryRun (tagged t) (Keyed.tags x (2 ^ 64)) (Once.Shows x t)) :
    HoldsInEveryRun (I := laterInterface J) (overLater x fun t => (tagged t).retying (copy t) (tie t) most none) (J.circle.limits.retied _) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → ServedLater x hash view := by
  have start (made : J.Made) h c p : (((stampingLater made).start c p).evaluate h).1 = ((Ring.stamping made).start c p).evaluate h := by simp only [stampingLater, evaluate_bind, evaluate_pure]
  have added := Recast.holdsBehind (R := stampingLater) (back := Sum.map (fun m => ⟨m.1, m.2.map fun z => ((J.site m.1).rooms.named z).1⟩) id) (same := fun _ => rfl) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (first := J.making.asExperimentStep)
    (limits := (Keyed.tags x (2 ^ 64)).retied _) (admits := ((Keyed.plain x).retied _).admits) (keepsLater formed _) (fun _ => rfl) (G := fun y h m => ∀ u ∈ m.getLeft?, TagsAt (tagsOf y) h u)
    (fun y h c p => fun | .inl m, _, rfl => Eq.mp (congrArg (fun k => TagsAt (tagsOf y) h ((Ring.stamping y).mode k m)) (start y h c p).symm) (tagsAt y h c _ m)) fun y => Retie.holds (copy := copy _) (tie := tie _) (most := most) (no := none) (found (tagsOf y))
  have := Routing.holds (I := laterAsRun J) (route := routeLater x) (admits := (J.circle.limits.retied _).admits) (back := Sum.map (fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) id) routes
    (HoldsInEveryRun.onRequests (I := laterAsRun J) (change := (labelsLater x).tag) added fun _ _ => id)
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨y, m, u, ⟨shows, tags⟩, v⟩
  subst e
  have tag : (labelsLater x).tag = Sum.elim (labels x).tag fun i => (labelsLater x).tag (.inr i) := funext fun | .inl _ | .inr _ => rfl
  have down := (Retie.untied_requests (I := J.onceInterfaceAsRun) ..).symm.trans (congrArg (ServiceView.untied (I := J.onceInterfaceAsRun)) (tag ▸ v))
  have cross := Retie.untied_view (h := endRule.on hash) (R' := stampingLater y) (R := Ring.stamping y) u (by rw [← start]; rfl) (fun _ _ => by rw [← start]; rfl) (fun _ => rfl) rfl
  dsimp only; rw [show (KL.asRun view).untied.published.2 = fun i => stampsOf (y i) from congrArg (·.published.2) v]
  refine servedOf formed ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)) finds shows (fun z w => ?_) ((congrArg (fun a : ServiceView J.onceInterfaceAsRun => ({ a with published := a.published.1 } : ServiceView J.keyedInterfaceAsRun)) down).trans cross)
  obtain ⟨⟨_ | _, _⟩, a, ⟨⟩⟩ := List.mem_filterMap.1 w; exact tags _ a _ rfl
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hidden [Lifetime] (renews : J.circle.Renews) (few : J.n ≤ 16) {blank ε} {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files}
    (mild : ∀ t, (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more t r)) ∧ ∀ r, (more t r).QueryBound (2 ^ 60)) {Y : J.Tags → Star.Program (laterFace J) _ _}
    (near : ∀ t, let T := sitesOn G t x blank; Star.Below (I := laterFace J) (Compiler.Joint.retying T x.own (fun _ => kept) (fun _ => kept) G.tries (more t)).world
      (Star.Program.world (I := laterFace J) (Y t) (Compiler.Joint.laterTold T x.own)) ((Limits.all (fun i => (T.node i).takes) Lifetime.turns J.onceQueries (2 ^ 64)).retied _) ε) : let s := overLater x fun t => G.taggedLater x (proversAt t) (fun _ => kept) (more t)
    s.AsksAtMost (2 ^ 64) (2 ^ 54) 0 ∧ ZeroKnowledgeBy (I := laterInterface J) (routedSimulator (I := laterAsRun J) (ServiceSimulator.grading (I := laterAsRun J)
      ((addingLater J).simulator (J.indexes.simulator (I := laterFace J) Function.curry fun t => (Y t).simulator.extend (Star.same _).remembering)) Member.classes)) s (leakLater x) (J.circle.limits.retied _) (ε + 1 / 2 ^ 143) := by
  let plain := (Keyed.plain x).retied (Fin J.n); let graded : Limits (laterAsRun J).Mode := { plain with admits m l := plain.admits m (l.map ((labelsLater x).tag m)) }
  have meek t := meekly G t (x := x) (formed' formed) renews few (mild t).1 fun r => Ride.qb_mono _ ((mild t).2 r) (by norm_num)
  have := Lifetime.most
  let inner := retiedLeak (I := J.taggedFace) (K := Fin J.n) (leakOfAll fun i => ((Keyed.sites x blank).node i).leak (x.own i)) fun _ => (none, none)
  let outer := retiedLeak (I := J.keyedInterfaceAsRun) (K := Fin J.n) (leakOfAll fun i => ((Ring.Proof.sites x x).node i).leak (x.own i)) fun _ => (none, none)
  have seam := Indexes.hides (good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) makes (T := fun t => G.taggedLater x (proversAt t) (fun _ => kept) (more t)) (t := fun made => G.taggedLater x (proversAt (tagsOf made)) (fun _ => kept) (more (tagsOf made))) (fun _ => rfl)
    (fun t => (meek t).1) (fun t => (meek t).2.2) (limits := (Keyed.tags x (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + J.n * (2 ^ 53 + 2 ^ 49))).retied _) (by show 2 ^ 63 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega)
    (sim := fun t => (Y t).simulator.extend (Star.same _).remembering) (leak := inner) (ε := ε) fun t => by
      rw [later_eq G t (formed' formed) blank, show inner = fun b => PMF.pure (Compiler.Joint.laterTold (sitesOn G t x blank) x.own b) from funext fun | ⟨.inl m, l⟩ => congrFun (Star.Node.leak_eq ((sitesOn G t x blank).node m.1) (x.own _)) ⟨m.2, l⟩ | ⟨.inr _, _⟩ => rfl]
      exact Star.remembered fun run => Star.Program.lazy _ _ run ▸ (near t).near run
  have added := Recast.hidesBehind (R := stampingLater) (back := Sum.map (fun m => ⟨m.1, m.2.map fun z => ((J.site m.1).rooms.named z).1⟩) id) (same := fun _ => rfl) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i)))
    (limits := (Keyed.tags x (2 ^ 64)).retied _) (admits := plain.admits) (told := outer) (keepsLater formed _) (fun | _, _, ⟨.inl ⟨_, none⟩, _⟩ | _, _, ⟨.inl ⟨_, some _⟩, _⟩ | _, _, ⟨.inr _, _⟩ => rfl) (adds formed) seam
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1 i)).1
  have asks := Recast.asks (I := (laterFace J).also J.Made) (R := addingLater J) (Recast.Asks.behind (R := stampingLater) (same := fun _ => rfl) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (adds formed)) (Service.AsksAtMost.after (I := laterFace J) first fun made => (meek (tagsOf made)).2.1)
  refine ⟨Rooms.Proof.routed_asks (I := laterAsRun J) (Guarded.asks_change asks _) (by omega) (by norm_num), ?_⟩
  rw [show leakLater x = routedLeak (I := laterAsRun J) (routeLater x) ((labelsLater x).leak outer) from funext fun
    | ⟨.inl m, l⟩ => (congrArg (PMF.map _) (congrFun (leak_eq x x) ⟨m, l⟩)).trans (PMF.map_comp ..)
    | ⟨.inr _, _⟩ => Eq.symm ((PMF.map_comp ..).trans (PMF.pure_map ..))]
  exact Routing.hides (I := laterAsRun J) (back := Sum.map (fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) id) (limits := graded) (admits := (J.circle.limits.retied _).admits) routes
    (Grading.zeroKnowledge (I := laterAsRun J) (labelsLater x) (limits := plain) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
variable {G} {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 800000 in
theorem ruledBy [Lifetime] (rules : Rules x) (g : G.Tied rules.held) (room : G.RoomLater) (quiet : standIn.Quiet) (k' : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) : let s := (G.runBy other).unruledLater rules
    (HoldsInEveryRun (I := laterInterface J) s (J.circle.limits.retied _) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → ServedLater x hash view) ∧ s.AsksAtMost (2 ^ 64) (2 ^ 54) 0 ∧
    ZeroKnowledgeBy (I := laterInterface J) (G.simulatorLater standIn) s (leakLater x :) (J.circle.limits.retied _) (G.allTies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  obtain ⟨k, hands, e⟩ := Once.filed rules
  let o : J.Other := { other with tables := adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  have few := room.ring.roots.few.1; have := Lifetime.least
  have same : rowsHeld y = rules.held := funext₃ fun i c s => by cases c; exacts [rfl, congrArg (·.2.1) (show (adopting rules i).1.1.load s (x.own i) = (rules.routine i).tables.load s (x.own i) from (Spun.adopt_load ..).trans (by erw [if_pos rfl]))]
  have near t := Later.near t (formed' formed) (other := o) (x := y) hands room quiet k' ⟨k, Eq.mpr (congrArg (G.runBy o).Tied same) g⟩ J.onceQueries (by unfold onceQueries; omega)
  dsimp only; rw [unruledLater]; simp only [adopted_eq, fun t => (e t (rules.filesAt t)).2]
  have all := And.intro (Later.served (J := J.runBy o) (x := y) formed (copy := fun _ σ i => (σ.1 i).1.count .link) (most := G.tries)
      (tie := fun t σ i => (Compiler.Joint.tieAgain ((proversAt (J := J.runBy o) t i).node (J.site i).budget) (y.own i) kept kept (σ.1 i).2.1 (σ.1 i).2.2.1).bind fun files => .done (some (.inr files))) fun t => foundWith (G.runBy o) t (formed' formed) k _ (pass t hands))
    (Later.hidden (G.runBy o) formed (fun i => (room.ring.renews i).1) few (fun t => filesMeek (J := J.runBy o) t (formed' formed) hands (roomBy (other := o) room.ring)) near)
  exact cast (by computes) all
omit formed in
theorem ruled [Lifetime] : (G.allTies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ G.errorLater := by
  rw [errorLater]; over_turns
end Later
variable {G} (formed : J.FormedOnce) (room : G.RoomLater) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn ∧ G.Tied (rowsHeld standIn)) {other : J.Other} {x : (J.runBy other).circle.Secrets}
include formed room quiet stands
/-- **4 and 5 with further ties at any turn**: one view sees all seals, roots, twins, batches, renewals, bit checks, and all tries on first and on renewed copies. -/
theorem servesLater [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := laterInterface J) service (J.circle.limits.retied _) (ServedLater x :) ∧ ZeroKnowledgeBy (G.simulatorLater standIn) service (leakLater x :) (J.circle.limits.retied _) error
    (∀ rules : Rules x, G.Tied rules.held → Serves (((G.runBy other).unruledLater rules).underRule endRule) G.errorLater) ∧
    ∀ count (rules : Fin (count + 1) → Rules x) keys, (∀ c, G.Tied (rules c).held) → Serves ((G.runBy other).drawnLater rules keys :) (G.errorLater + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules g := Later.ruledBy formed (x := x) rules g room quiet stands
  exact ⟨fun rules g => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules g).1 (fun _ _ _ => id) run h view seen h rfl, fun run => ((k rules g).2.2.underRule endRule_rare run).imp_left (·.trans Later.ruled)⟩,
    fun _ rules keys g => ⟨keyed_holds (I := laterInterface J) keys (fun _ _ _ => id) fun c => (k (rules c) (g c)).1, undrawn (keyed_hides (I := laterInterface J) (e := G.allTies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) keys
      (fun c => (k (rules c) (g c)).2) Later.ruled (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 64) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
end KL.Final.Ring.Again
