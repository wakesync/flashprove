-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingOnce.lean: statements 4 and 5 for kits under roots, under keys for batches and for the one-time files. Roots and twins have no index. After KL/FinalRingKeyed. -/
import KL.RingOnce
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
/-- One-time programs whose indexes have one frame have one index. -/
def PublicFiles.OneIndex (files other : PublicFiles) : Prop := ∀ guard guard', files.kernel.hasIndex guard → other.kernel.hasIndex guard' → files.onceFrame guard = other.onceFrame guard' →
  (Guarded.stack files.kernel guard).OneIndex (Guarded.stack other.kernel guard')
/-- As Takes, where the member's one-time file is read under the key of this stamp. -/
def Member.TakesOnce (M : Member) {T guard} (t : Joined (M.footing T) guard) (hash : Hash) (stamp : Tag × Bytes) (y : Commitment × ProofFiles × Bytes) : Prop := let ids := order guard (y.1, y.2.1.safeguardCommitment)
  ∀ other, M.Has other → (guard → t.root.on M.base.schedules guard = t.root.on other.schedules guard) → (t.root.ahead other.schedules other.layout guard ()).isSome →
    (comparesOnce other (some t.root) guard ids.1 ids.2 ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stamp)).evaluate hash = true
/-- Each bond or twin passes, on the files of its root and the first files and stamp of its member. -/
def Circle.BondsPassOnce (J : Circle) (hash : Hash) (published : J.interface.Published) (stamps : Fin J.n → Bool → Tag × Bytes) : Prop := ∀ e, let own := published.1 (J.memberOf e); ∃ files, own.2 = [files] ∧
  (J.member _).TakesOnce (J.tie e) hash (stamps (J.memberOf e) (J.guard e)) (Star.filed (J.guard e) own.1 files (published.2.1 (J.rootOf e)) (published.2.2 e))
theorem Bound.passesBy {setup setup' : Setup} {base base' g g'} (t : Bound setup base g) (t' : Bound setup' base' g') (same : g = g' ∧ t.told = t'.told) (first describe) (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair)
    {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2) {x' : t'.Hands} (rows : x.2.rows = x'.2.rows)
    (hash blank some) {A : Star.Node ℕ} {z r'} (r : _ × Salts) (d : _ × Salts) (o : _ × Salts) (full : r.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (name : A.first.Name = ℕ) (string : A.first.randomString = setup.kernel.index.pieces) :
    let h := endRule.on hash; let B := t.wide.bond some; let N := setup.kernel.rebound first describe; let S := setup.kernel.named N; let s := (drawString S.index.pieces).evaluate h
    let c := (S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 r.1
    let both := (Ride.released A.honest z r').evaluate h; let a := (A.sides z r').evaluate h; let b := ((t'.wide.stock blank).release x' d).evaluate h
    both ≍ ((S.stack _ c false s r.2).evaluate h, (S.stack _ c true s (upper r.2)).evaluate h) →
    (t.wideAt first).Passes h (Star.filed g both.1.commitment (Ride.shownBy both) b.1 ((B.make (x, r.1, Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  obtain ⟨rfl, told⟩ := same
  exact t.passesAt first describe passes total own t' (congrArg (·.1) told) (congrArg (·.2) told) rows hash blank some r d o full name string
namespace Ring
variable (J : Ring)
/-- All rooms have the form that keys ask, and a frame names one index. -/
def FormedOnce : Prop := (∀ i, (J.site i).rooms.FormedOnce) ∧ ∀ i j, PublicFiles.OneIndex ((J.site i).rooms.setup 0) ((J.site j).rooms.setup 0)
abbrev Made : Type := Fin J.n → Stamps
/-- **The first step**: each kit makes the indexes of its one-time programs. -/
def making : DeterministicOracleAlgorithm J.Made := .each fun i => (J.site i).rooms.outer.make
def indexes : Indexes p128 (Fin J.n × Bool) := let S (y : Fin J.n × Bool) := (J.site y.1).rooms.setup 0; ⟨(List.finRange J.n).product [false, true], fun y => Guarded.stack (S y).kernel y.2, fun y => (S y).onceFrame y.2⟩
/-- The start also shows the tags and seals. -/
abbrev onceInterfaceAsRun : Interface := { J.keyedInterfaceAsRun with Published := J.circle.interface.Published × (Fin J.n → Bool → Tag × Bytes) }
abbrev onceInterface : Interface := naming J.onceInterfaceAsRun
variable {J}
def tagsOf (made : J.Made) : J.Tags := J.indexes.tags fun y => made y.1 y.2
abbrev stampingAt (made : J.Made) (i) := let R := (J.site i).rooms; let bytes := bytesAt (tagsOf made) i; (R.sealingUnder bytes).stamped (R.indexingUnder bytes) R.named ℕ (R.outer.stamp (made i))
def stamping (made : J.Made) : type_of% J.adding := (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (stampingAt made i).withLinks _) Beside.keyedPart).also _
theorem back (made : J.Made) : (stamping made).back = fun m => ⟨m.1, m.2.map fun z => ((J.site m.1).rooms.named z).1⟩ := rfl
variable (J) in
/-- Each kit adds the openings of its one-time indexes to its first files, makes the indexes of its rooms, and adds their openings and all seals to the files of its batches. -/
def addingOnce : Recast (J.taggedFace.also J.Made) J.circle.interface.Mode J.onceInterfaceAsRun.Published J.keyedInterfaceAsRun.BatchFile :=
  Recast.behind stamping _ Beside.keyedPart back fun made published => (published, fun i => stampsOf (made i))
variable (x : J.circle.Secrets)
/-- The first step, openings, scores and picks over services with tags. -/
def onceOver (tagged : J.Tags → Service J.taggedFace) : Service J.onceInterface :=
  routed (I := J.onceInterfaceAsRun) (Circle.route x) (Service.grading (I := J.onceInterfaceAsRun) ((Service.after J.making.asExperimentStep fun made => tagged (tagsOf made)).recast J.addingOnce :) (Proof.labels x))
/-- The same over a simulator's programs. It draws IDs and samples, and lays them. -/
def simulatorOnce (program : J.Tags → Star.Program J.taggedFace (Option (List Bool × List ℕ)) (Option (List ℕ))) : ServiceSimulator J.onceInterface (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := J.onceInterfaceAsRun) (ServiceSimulator.grading (I := J.onceInterfaceAsRun)
    (J.addingOnce.simulator (J.indexes.simulator (I := J.taggedFace) Function.curry fun t => (program t).simulator.extend (Star.same _).remembering)) Member.classes)
/-- **The simulator.** -/
def onceSimulator := simulatorOnce fun t => programAt t x (ownFiles t x)
/-- Each kit serves by the checks under all keys, under one ID for each master, and each bond or twin passes under these stamps. -/
def ServedUnder (hash : Hash) (view : ServiceView J.keyedInterfaceAsRun) (stamps : Fin J.n → Bool → Tag × Bytes) : Prop :=
  ((∀ i, (J.site i).provider.AsRunBy (J.site i).budget (x.own i).2 (x.own i).1 hash (J.site i).rooms.outer (Final.Provider.Opens (setup := (J.site i).rooms.setup 0) (x.own i).2 (x.own i).1 hash)
    (ServiceView.only (I := keyedTurns Unit) view.without i)) ∧ OneId view.published) ∧ J.circle.BondsPassOnce hash view.published stamps
/-- As KeyedServed. -/
def OnceServed (hash : Hash) (view : ServiceView J.onceInterface) : Prop :=
  ServedUnder x hash { KL.asRun view with published := view.published.1 } view.published.2 ∧ ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.site _).member.standsFor shown.2.1.1.2⟩ = shown.1
variable {x}
namespace Rules
variable (rules : Rules x)
def filesAt (t : J.Tags) := filesOf x (rules.proversAt t) fun e => (J.circle.tie e).bound.wide.only ⟨_, rules.hand e⟩
def onceUnruled : Service J.onceInterface := onceOver x fun t => taggedBesides x (rules.proversAt t) (rules.filesAt t)
/-- **The service under keys**, which first makes the indexes of the one-time programs. -/
def onceService : Service J.onceInterface := rules.onceUnruled.underRule endRule
end Rules
def onceDrawnBy {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan J.onceInterface.Call)) : Service J.onceInterface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (rules c).onceUnruled
namespace Once
open _root_.KL.Final.Joined Ring.Proof Ring.Keyed
/-- Twins and bonds pass where the words of the one-time indexes are held. -/
def Held (t : J.Tags) (h : Hash) (y : J.taggedFace.Published) : Prop := ∀ e, let i := J.ties.memberOf e; ∃ f, (y.1 i).2 = [f] ∧ f.weights.head? = some 0 ∧
  ((J.circle.tie e).bound.wideAt fun g => (Guarded.stack (J.site i).member.base.kernel g).bound ++ t (i, g)).Passes h (Star.filed (J.ties.guard e) (y.1 i).1 f (y.2.1 (J.ties.rootOf e)) (y.2.2 e))
set_option maxHeartbeats 800000 in
theorem filed (rules : Rules x) : let K := J.taking (adopting rules); let y : K.circle.Secrets := x.taking _; Tied y ∧ ∃ hands : Hands y, ∀ t more,
    taggedBesides x (rules.proversAt t) more = taggedBesides y (proversAt (J := K) t) more ∧ rules.filesAt t = filesOf y (proversAt (J := K) t) fun e => (K.circle.tie e).bound.wide.only (hands.held e) := by
  let T := adopting rules
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  refine ⟨(Keyed.filed rules).1, ⟨held, rules.rows⟩, fun t more => ⟨(pins (E := fun e => (J.circle.tie e).bound.wide.only ⟨_, rules.hand e⟩) ..).1.trans ((congrArg (taggedBesides x · more) (adopted t rules)).trans (pins (x := x) (E := fun e => (J.circle.tie e).bound.wide.only ⟨_, rules.hand e⟩) ..).1.symm), ?_⟩⟩
  exact (pins _ more _).2.trans ((congrArg₂ (filesOf x) (adopted t rules) (funext fun e => Bound.only_eq ..)).trans (pins (x := x) _ more _).2.symm)
set_option maxHeartbeats 800000 in
theorem first (t : J.Tags) (i h) : let A := (proversAt t i).node (J.site i).budget; let S := (J.site i).member.base.kernel; let N := S.rebound (fun g => (Guarded.stack S g).bound ++ t (i, g)) S.describe; let S' := S.named N
    let s := (drawString S'.index.pieces).evaluate h; let H := (J.site i).provider.planned 0
    ∀ r ∈ (A.honest.sample.run h).support, r.2.Full 32 ∧ let c := (S'.workers H ((J.tables i).1.1.named N) S'.bareKinds id id).committers (x.own i) r.1; let both := (Ride.released A.honest (x.own i) r).evaluate h
    both ≍ ((S'.stack _ c false s r.2).evaluate h, (S'.stack _ c true s (upper r.2)).evaluate h) ∧ both.1.weightsFile.head? = some 0 := by
  intro A S N S' s H r m
  let C := (J.staff i).tagged.best.named (namesAt t i); let T : Spun p128 := C.S; let c := (T.workers C.H C.W T.bareKinds id id).committers (x.own i) r.1
  have e : (Ride.released A.honest (x.own i) r).evaluate h = ((T.stack _ c false s r.2).evaluate h, (T.stack _ c true s (upper r.2)).evaluate h) := Ride.release_at (P := C.firstAt (J.staff i).someTagged) rfl _ h
  refine ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, heq_of_eq (e.trans (by computes)), (congrArg (·.1.weightsFile.head?) e).trans (Committed.release_mark (Name := ℕ) _ _ fun _ _ _ => rfl)⟩
set_option maxHeartbeats 800000 in
theorem pass (t : J.Tags) (hands : Hands x) (h) : ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state =>
    filesOf x (proversAt t) (fun e => (J.circle.tie e).bound.wide.only (hands.held e)) fun i => (state.1 i).2.2.1).Begins h fun _ y => ∀ hash, endRule.on hash = h → Held t h y := by
  rintro a m hash rfl e
  let z := (wheel J).hands (proversAt t) (J.circle.tie · |>.bound.wide) hands.held x.own hands.held
  obtain ⟨f, u, v⟩ := Star.begins_pass z J.ties.guard (fun _ => rfl) (fun _ _ => trivial) (endRule.on hash)
    (Q := fun e y => let i := J.ties.memberOf e; ((J.circle.tie e).bound.wideAt fun g => (Guarded.stack (J.site i).member.base.kernel g).bound ++ t (i, g)).Passes (endRule.on hash) y) (fun e r m d o u v => by
      let i := J.ties.memberOf e; let M := (J.site i).member; let F := M.footing (J.tables i); have k := first (x := x) t i (endRule.on hash) r m
      have p := Bound.passesBy (J.circle.tie e).bound (J.circle.tie (J.ties.maker (J.ties.rootOf e))).bound (J.ties.same e) (fun g => (Guarded.stack M.base.kernel g).bound ++ t (i, g)) M.base.kernel.describe F.passes F.meets.totals (x := hands.held e) (F.meets.totals.owes _)
        (x' := hands.held _) (hands.same e) hash (hands.held _) (hands.held e, fun _ _ => 0, fun _ _ => 0) (A := (proversAt t i).node (J.site i).budget) (z := x.own i) (r' := r) r d o ⟨k.1, u, v⟩ rfl rfl k.2.1
      exact cast (by computes) p) a m e
  obtain ⟨_, u', v'⟩ := Star.begins_pass z (fun _ => false) (fun _ => rfl) (fun _ _ => trivial) (endRule.on hash) (Q := fun _ y => y.2.1.weights.head? = some 0) (fun e r m _ _ _ _ => (first (x := x) t _ _ r m).2.2) a m e
  cases u.symm.trans u'; exact ⟨f, u, v', v⟩
variable (formed : J.FormedOnce)
include formed
theorem formed' : J.Formed := fun i => (formed.1 i).1
theorem good : J.indexes.Good := ⟨fun y => List.mem_product.2 ⟨List.mem_finRange _, by cases y.2 <;> simp⟩, fun y => ((formed.1 y.1).2 0).1.2.1.1 y.2, fun y z => formed.2 y.1 z.1 y.2 z.2⟩
omit formed in
theorem makes (h) : J.making.evaluate h = Function.curry (J.indexes.made h) := funext₂ fun i g => by
  rw [making, DeterministicOracleAlgorithm.evaluate_each]
  show (Guarded.makeOnce ..).evaluate h g = _
  cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl
theorem adds (made : J.Made) : (stamping made).Asks (J.n * (2 ^ 53 + 2 ^ 49)) (5 * 2 ^ 47 + 4) :=
  let k := Recast.Asks.all (I := Ride.Linked Unit ℕ) (part := Beside.keyedPart) fun i => (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll (bytesAt (tagsOf made) i) (formed.1 i).1) ((Rooms.cheap (formed.1 i)).2 (made i))).withLinks _; ⟨fun c p => k.1 c p.1, k.2⟩
theorem keepsStamped [Lifetime] (q made k) : ∀ m l, (Keyed.plain x).admits m l → (Keyed.tags x q).admits ((stamping made).mode k m) l
  | ⟨_, none⟩, _, y => y
  | ⟨i, some _⟩, _, y => (Final.Keyed.Proof.fits (formed.1 i).1 (J.staff i) ..).2 y
abbrev TagsAt (t : J.Tags) (h : Hash) (m : J.taggedFace.Mode) : Prop := ∀ u ∈ m.2, Sealing.Tagged ((J.site m.1).rooms.indexingUnder (bytesAt t m.1)) (J.site m.1).rooms.named h u
abbrev Shows (x : J.circle.Secrets) (t : J.Tags) (h : Hash) (view : ServiceView J.taggedFace) : Prop := ((∀ i, let S := J.staff i; let v := ServiceView.only (I := Ride.Linked Unit ℕ) view.without i
  (SearchesFind h → (S.tagged.best.named (namesAt t i)).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x.own i) (J.site i).budget h v) ∧ KL.Keyed.Lies v) ∧ OneId view.published) ∧ ∀ hash, endRule.on hash = h → Held t h view.published
omit formed in
theorem tagsAt (made : J.Made) (h c p m) : TagsAt (tagsOf made) h ((stamping made).mode (((stamping made).start c p).evaluate h) m) := by
  obtain ⟨i, _ | m⟩ := m <;> rintro _ ⟨⟩
  simp only [stamping, Recast.also, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
  exact Outer.tagged_mode ..
set_option maxHeartbeats 1600000 in
theorem servedOf {hash} {made : J.Made} (is : made = J.making.evaluate (endRule.on hash)) {u : ServiceView J.taggedFace} {view : ServiceView J.keyedInterfaceAsRun} (finds : SearchesFind (endRule.on hash)) (k : Shows x (tagsOf made) (endRule.on hash) u)
    (tags : ∀ y ∈ u.batches, TagsAt (tagsOf made) (endRule.on hash) y.1) (v : ServiceView.onRequests (I := J.keyedInterfaceAsRun) (labels x).tag view = ((stamping made).view (endRule.on hash) u :)) : ServedUnder x hash view fun i => stampsOf (made i) := by
  obtain ⟨⟨shows, ids⟩, bonds⟩ := k
  let P i := (J.site i).provider.taking (J.tables i); let bytes (made : J.Made) := bytesAt (tagsOf made)
  let w := (stamping made).view (endRule.on hash) u
  have own i : made i = (J.site i).rooms.outer.make.evaluate (endRule.on hash) := is ▸ congrFun (DeterministicOracleAlgorithm.evaluate_each ..) i
  have same : view.published = w.published := congrArg (·.published) v
  have first i : w.published.1 i = let c := (u.published.1 i).1; let f := (u.published.1 i).2.headD CodeToy.Argument.noFiles
      (c, (u.published.1 i).2.map (newly (((J.site i).rooms.outer.paste (made i) (c, f.safeguardCommitment) (f.weights, f.safeguardWeights)).evaluate (endRule.on hash)))) := by
    simp only [w, Recast.view, stamping, Recast.also, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
    exact congrArg (fun k => (_, List.map (newly (Prod.snd k)) _)) (Outer.started ..)
  refine ⟨⟨fun i => Rooms.Once.Proof.asRunOwn (made := made i) _ ((P i).asRunBy (fun _ _ => Rooms.Proof.opens_under (P i).toStaff _) ?_), ?_⟩, fun e => ?_⟩
  · have e : (ServiceView.only (I := keyedTurns Unit) view.without i).onRequests (Cards.Rooms.scores (P i).troupe (P i).firstClass (x.own i).1).tag =
        ((stampingAt made i).withLinks _).view (endRule.on hash) (u.without.only i) :=
      (ServiceView.only_onRequests (I := keyedTurns Unit) (labels x).tag _ i).trans ((congrArg (fun a : ServiceView J.keyedInterfaceAsRun => ServiceView.only (I := keyedTurns Unit) a.without i) v).trans
        (Recast.only_view (I := Ride.Linked Unit ℕ) (T := fun i => Option (J.Tagged i)) (R := fun i => (stampingAt made i).withLinks _) (part := Beside.keyedPart) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) _ u.without i))
    erw [e]
    let S := J.staff i; let N := namesAt (tagsOf made) i
    have k := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank N) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank N) (x := x.own i)
      (relation := S.troupe.relation (x.own i).1) (right := S.troupe.right (x.own i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder (bytes made i) S _ _) (Rooms.Keyed.Proof.honestAll (bytes made i) (formed.1 i).1 _) (fun _ => ⟨rfl, rfl, rfl⟩) (fun y m => by
        obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
        split at c <;> cases c
        obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n) ((shows i).1 finds)
    exact Outer.serves (Eq.mpr (congrArg (fun z => let R := (J.site i).rooms; R.outer.Bridges (R.sealingUnder (R.stamped R.own z)) (R.outer.stamp z) (endRule.on hash)) (own i)) (Rooms.bridged (formed.1 i) _)) ((shows i).1 finds).choose_spec.2.2.1 (shows i).2 k
  · obtain ⟨id, e⟩ := ids
    refine ⟨id, fun i => ?_⟩
    rw [same, first]
    refine ⟨(e i).1, Eq.trans (List.map_map.trans (List.map_congr_left fun f _ => ?_)) (e i).2⟩
    dsimp only [Function.comp]; unfold newly; split <;> rfl
  · obtain ⟨f, a, zero, b⟩ := bonds hash rfl e
    rw [same, first, a]
    refine ⟨_, rfl, fun other has alike => ?_⟩
    have k := (J.circle.tie e).bound.takesOnce ((formed.1 _).2 0).1 (hash := hash) (c := (u.published.1 (J.ties.memberOf e)).1) (files := f) (root := u.published.2.1 (J.ties.rootOf e)) (file := u.published.2.2 e)
    dsimp only at k; erw [← own] at k
    exact k b zero other (((J.circle.member _).first (J.tables _) (x.own _) hash).1.2.2.2 other has _ _ alike)
set_option maxHeartbeats 1600000 in
/-- **Served under all keys**, with any files at the start that pass. -/
theorem served [Lifetime] (k : Tied x) {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files}
    (start : ∀ t h, ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more t fun i => (state.1 i).2.2.1).Begins h fun _ y => ∀ hash, endRule.on hash = h → Held t h y) :
    HoldsInEveryRun (I := J.onceInterface) (onceOver x fun t => taggedBesides x (proversAt t) (more t)) J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  have added := Recast.holdsBehind (R := stamping) (same := back) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (first := J.making.asExperimentStep) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits) (keepsStamped formed _) (fun _ => rfl)
    (G := fun y => TagsAt (tagsOf y)) tagsAt fun y => found (tagsOf y) (formed' formed) k _ (start (tagsOf y))
  have := Routing.holds (I := J.onceInterfaceAsRun) (route := Circle.route x) (admits := J.circle.limits.admits) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (keeps x x)
    (HoldsInEveryRun.onRequests (I := J.onceInterfaceAsRun) (change := (labels x).tag) added fun _ _ => id)
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨y, m, u, ⟨shows, tags⟩, v⟩
  subst e
  rw [show view.published.2 = fun i => stampsOf (y i) from congrArg (·.published.2) v]
  exact servedOf formed ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)) finds shows tags (congrArg (fun a : ServiceView J.onceInterfaceAsRun => ({ a with published := a.published.1 } : ServiceView J.keyedInterfaceAsRun)) v)
/-- The hash queries that the adversary, the indexers and the openings ask together. -/
abbrev _root_.KL.Final.Ring.onceQueries (J : Ring) [Lifetime] : ℕ := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + J.n * (2 ^ 53 + 2 ^ 49) + 2 ^ 48
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
/-- **Hidden under all keys**, behind any programs that are near the services with tags. -/
theorem hidden [Lifetime] (renews : J.circle.Renews) (few : J.n ≤ 16) {blank ε} {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files} (meekly : ∀ t, (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more t r)) ∧ ∀ r, (more t r).QueryBound (2 ^ 60)) {Y : J.Tags → Star.Program J.taggedFace _ _}
    (near : ∀ t, let T := sites t x blank; Star.Below (I := J.taggedFace) (Compiler.Joint.service T (more t) x.own).world
      (Star.Program.world (I := J.taggedFace) (Y t) (leakOfAll fun i => (T.node i).tells (x.own i))) (.all (fun i => (T.node i).takes) Lifetime.turns J.onceQueries (2 ^ 64)) ε) : let s := onceOver x fun t => taggedBesides x (proversAt t) (more t)
    s.AsksAtMost (2 ^ 62) (2 ^ 54) 0 ∧ ZeroKnowledgeBy (I := J.onceInterface) (simulatorOnce Y) s (Circle.leak x) J.circle.limits (ε + 1 / 2 ^ 143) := by
  let graded : Limits J.circle.interface.Mode := { Keyed.plain x with admits m l := (Keyed.plain x).admits m (l.map ((labels x).tag m)) }
  have meek t := meek t (x := x) (formed' formed) renews few (meekly t).1 (meekly t).2
  have := Lifetime.most
  have seam := Indexes.hides (good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) makes (T := fun t => taggedBesides x (proversAt t) (more t)) (t := fun made => taggedBesides x (proversAt (tagsOf made)) (more (tagsOf made))) (fun _ => rfl)
    (fun t => (meek t).1) (fun t => (meek t).2.2) (limits := Keyed.tags x (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + J.n * (2 ^ 53 + 2 ^ 49))) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega)
    (sim := fun t => (Y t).simulator.extend (Star.same _).remembering) (leak := leakOfAll fun i => ((Keyed.sites x blank).node i).leak (x.own i)) (ε := ε) fun t => by rw [besides_eq t (formed' formed) blank]; exact Compiler.Joint.remembers (node := (sites t x blank).node) (near t)
  have added := Recast.hidesBehind (R := stamping) (same := back) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits)
    (told := leakOfAll fun i => ((Ring.Proof.sites x x).node i).leak (x.own i)) (keepsStamped formed _) (fun | _, _, ⟨⟨_, none⟩, _⟩ => rfl | _, _, ⟨⟨_, some _⟩, _⟩ => rfl) (adds formed) seam
  have first : J.making.asExperimentStep.QueryBound (J.n * 2 ^ 42) := DeterministicOracleAlgorithm.each_asks fun i => (Rooms.cheap (formed.1 i)).1
  have asks := Recast.asks (I := J.taggedFace.also J.Made) (R := J.addingOnce) (Recast.Asks.behind (R := stamping) (same := back) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (adds formed)) (Service.AsksAtMost.after (I := J.taggedFace) first fun made => (meek (tagsOf made)).2.1)
  refine ⟨Rooms.Proof.routed_asks (I := J.onceInterfaceAsRun) (Guarded.asks_change asks _) (by omega) (by norm_num), ?_⟩
  rw [leak_eq x x]
  exact Routing.hides (I := J.onceInterfaceAsRun) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (limits := graded) (admits := J.circle.limits.admits) (keeps x x)
    (Grading.zeroKnowledge (I := J.onceInterfaceAsRun) (labels x) (limits := Keyed.plain x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 800000 in
theorem ruledBy [Lifetime] (rules : Rules x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) :
    (HoldsInEveryRun (I := J.onceInterface) rules.onceUnruled J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view) ∧ rules.onceUnruled.AsksAtMost (2 ^ 62) (2 ^ 54) 0 ∧
    ZeroKnowledgeBy (I := J.onceInterface) (onceSimulator standIn) rules.onceUnruled (Circle.leak x :) J.circle.limits (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  obtain ⟨k, hands, e⟩ := filed rules
  let o : J.Other := { other with tables := adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  have n := room.roots.few.1; have := Lifetime.least
  have near t := across t (formed' formed) (other := o) (x := y) hands room quiet k' k J.onceQueries (by unfold onceQueries; omega)
  rw [if_pos (by unfold onceQueries; omega)] at near
  rw [Rules.onceUnruled]; simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2]
  have all := And.intro (served (J := J.runBy o) (x := y) formed k (pass · hands)) (hidden (J := J.runBy o) formed (fun i => (room.renews i).1) n (fun t => filesMeek (J := J.runBy o) t (formed' formed) hands (roomBy (other := o) room)) near)
  exact cast (by computes) all
omit formed in
theorem ruled [Lifetime] : (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
  rw [error]; over_turns
end Once
variable (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets}
include formed room quiet stands
/-- **Statements 4 and 5 under roots and all keys**, with rules of one's own, fixed or drawn, by one simulator for all providers on these plans. -/
theorem rulesServeOnce [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.onceInterface) service J.circle.limits (OnceServed x :) ∧ ZeroKnowledgeBy (onceSimulator standIn) service (Circle.leak x :) J.circle.limits error
    (∀ rules : Rules x, Serves rules.onceService J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules := Once.ruledBy formed (x := x) rules room quiet stands
  exact ⟨fun rules => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules).1 (fun _ _ _ => id) run h view seen h rfl, fun run => ((k rules).2.2.underRule endRule_rare run).imp_left (·.trans Once.ruled)⟩,
    fun _ rules keys => ⟨keyed_holds (I := J.onceInterface) keys (fun _ _ _ => id) fun c => (k (rules c)).1, undrawn (keyed_hides (I := J.onceInterface) (e := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) keys (fun c => (k (rules c)).2) Once.ruled
      (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 62) (b := 2 ^ 54) (by omega) (by omega)))⟩⟩
end Ring
end KL.Final
