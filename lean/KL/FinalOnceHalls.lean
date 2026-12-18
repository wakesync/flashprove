-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceHalls.lean: statements 4 and 5 for picked halls under all keys. After KL/FinalKeyedHalls. -/
import KL.FinalKeyedHalls
import KL.HallOnceAcross
import KL.AheadPicked
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
open Compiler.Joint
open Beside (keyedPart)
/-- A seat's one-time program for weights or safeguard, and the frame of its index. -/
def Seat.onceOf : Seat → Bool → System p128 × Bytes
  | .kit s, g => (Guarded.stack (s.rooms.setup 0).kernel g, (s.rooms.setup 0).onceFrame g)
  | .sealed s b, g => (Guarded.stack ((s.rooms.setup 0).kernel.named ((s.rooms.setup 0).names (b.at 0))) g, (s.rooms.sealed b 0).onceFrame g)
  | .judge j .., g => (Guarded.stack j.kernel g, j.onceFrame g)
namespace Hall
variable {G : Floor} (J : Hall G)
abbrev Program : Type := Fin J.n × Bool
def indexes : Indexes p128 J.Program := ⟨(List.finRange J.n).product [false, true], fun y => ((J.seat y.1).onceOf y.2).1, fun y => ((J.seat y.1).onceOf y.2).2⟩
/-- Seats have the form that keys ask, and a frame names one index. -/
def FormedOnce : Prop := (∀ i, (J.seat i).FormedOnce) ∧ ∀ y z, let N := J.indexes; N.has y → N.has z → N.frame y = N.frame z → (N.system y).OneIndex (N.system z)
abbrev Made : Type := J.Program → Indexed Tag
variable {J}
section
variable (made : J.Made)
def seatsStamping : type_of% J.seatsAdding := (Recast.all (I := Ride.Linked Unit ℕ) (fun i => (J.seat i).stamping fun g => made (i, g)) keyedPart).beside _
def stampingAt : ∀ w, type_of% (J.addingAt w)
  | .first => (seatsStamping made).showing (Sum.elim _root_.id fun _ => (fun _ => (default, []), fun _ => default, fun _ => [])) .inl
  | .board => J.addingAt .board
/-- What seats add: the openings of their one-time indexes at the start, and with each batch its tag, its openings and all seals. -/
def stamping : type_of% J.adding := (Recast.all (I := J.face) (fun i => stampingAt made (who i)) keyedPart).alongside pure
end
/-- The tags that these IDs and samples give to seats. -/
def seatTags (marks : List Ahead.Mark) (i : Fin J.n) : Stamps := fun g => ⟨if J.indexes.has (i, g) then (spread J.indexes.jobs marks (J.indexes.job (i, g))).elim Indexes.nothing.tag tagOf else Indexes.nothing.tag, [], default, default⟩
/-- As Begun, where each member's one-time file is read under the key of its stamp. -/
def BegunOnce (hash : Hash) (published : J.seated.Published) (stamps : J.Program → Tag × Bytes) : Prop := (∀ e, let own := published.1 (J.memberOf e); ∃ files, own.2 = [files] ∧
    Member.TakesOnce _ (J.joined e) hash (stamps (J.memberOf e, J.guard e)) (Star.filed (J.guard e) own.1 files (published.2.1 (J.rootOf e)) (published.2.2 e))) ∧
  ∃ id : Fin G.masters → Commitment, ∀ i, (published.1 i).1 = id (J.master i false) ∧ (published.1 i).2.map (·.safeguardCommitment) = [id (J.master i true)]
/-- As KeyedServed, by the checks under all keys. -/
def Ways.OnceServed (ways : J.Ways) (x : J.Secrets) (hash : Hash) (view : ServiceView J.keyedAsRun) (stamps : J.Program → Tag × Bytes) : Prop := (∃ own, ServiceView.only (I := J.keyedFace) view.without 0 = posted (I := J.keyedSeated) Sum.inl own ∧
  (∀ i, (ways i).OnceServed (x.own i) hash (ServiceView.only (I := keyedTurns Unit) own.without i)) ∧ BegunOnce hash own.published stamps)
end Hall
namespace Halls
variable {G : Floor} (J : Halls G)
def FormedOnce : Prop := ∀ ids, (J.hall ids).FormedOnce
abbrev Made : Type := ∀ ids, (J.hall ids).Made
/-- The start also shows the tags and seals of the picked hall. -/
abbrev onceAsRun : Interface := { J.keyedAsRun with Published := Σ ids, (J.hall ids).interface.Published × ((J.hall ids).Program → Tag × Bytes) }
abbrev onceInterface : Interface := naming J.onceAsRun
variable {J}
def stamping (made : J.Made) := J.addingBy fun ids => Hall.stamping (made ids)
theorem back (made : J.Made) : (stamping made).back = J.adding.back := funext fun m => congrArg (Sigma.mk m.1) (congrArg (Sigma.mk m.2.1) (congrFun ((show ∀ w, (Hall.stampingAt (made m.1) w).back = ((J.hall m.1).addingAt w).back from fun
  | .first => funext fun y => congrArg (Sigma.mk y.1) (congrFun (Seat.stampingBack ..) y.2) | .board => rfl) _) m.2.2))
variable (J) in
/-- The picked hall adds its seals, tags and openings. -/
def addingOnce : Recast (J.taggedFace.also J.Made) J.interface.Mode J.onceAsRun.Published (keyedTurns Unit).BatchFile :=
  Recast.behind stamping _ keyedPart back fun made published => ⟨published.1, published.2, fun y => ((made _ y).tag, (made _ y).sealed)⟩
variable (J) in
abbrev jobs (ids : J.Ids) := (J.hall ids).indexes.jobs.dedup
variable (J) in
abbrev made (_ : J.Ids) (r : List (Tree × Ahead.Mark)) : J.Made := fun ids => (J.hall ids).indexes.madeOf r
variable (x : J.Secrets)
/-- It draws the masters, picks the hall by their IDs, makes the hall's indexes, and starts it under their tags. -/
def indexedBy : Service (J.taggedFace.also J.Made) := Ahead.picked (fun ids m => Hall.Once.tagged (Hall.seatTags m) (x ids)) (fun ids m => Hall.Once.startFrom _ (x ids)) J.jobs J.made G.first (ids x) J.pick
def programAt (m : J.Ids → List Ahead.Mark) := chosenProgram (fun ids => Hall.Once.program (Hall.seatTags (m ids)) (x ids)) (picking _ G.first (ids x) J.pick fun ids => Hall.Once.programFrom _ (x ids))
/-- **The simulator** draws IDs and samples of indexes, does the same at these stand-in secrets, lays them, and adds seals and openings on its own answers. -/
def onceSimulator : ServiceSimulator J.onceInterface (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) := routedSimulator (I := J.onceAsRun) (ServiceSimulator.grading (I := J.onceAsRun) (J.addingOnce.simulator
  (Ahead.simulator (I := J.taggedFace) (J.jobs ∘ J.pick) (J.made ∘ J.pick) (fun y => Hall.shownId (J := J.hall y.1) y.2 ∘ J.named) 128 fun L => (programAt x fun ids => marks L 0 (J.jobs ids).length).simulator.extend (Star.same _).remembering)) J.classes)
namespace Crew
variable (crew : J.Crew)
def onceUnruled : Service J.onceInterface := routed (I := J.onceAsRun) crew.route (Service.grading (I := J.onceAsRun) (Service.recast J.addingOnce (indexedBy crew.secrets :) :) crew.marks)
/-- **The service under all keys.** -/
def onceService : Service J.onceInterface := crew.onceUnruled.underRule endRule
/-- As Crew.KeyedServed. -/
def OnceServed (hash : Hash) (view : ServiceView J.onceInterface) : Prop := let files := view.published.2.1; (view.published.1 = J.pick (Hall.shownId (J := (J.runBy crew.other).hall _) files ∘ J.named) ∧
  (crew.ways _).OnceServed (crew.secrets _) hash (ServiceView.among (I := keyedTurns Unit) _ files ({ KL.asRun view with published := ⟨_, files⟩ } : ServiceView J.keyedAsRun)) view.published.2.2) ∧ ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (crew.ways _).standsFor shown.2.1.1.2⟩ = shown.1
end Crew
/-- It first draws one of these. With keys all draws are hashed. -/
def onceDrawnBy {count} (crews : Fin (count + 1) → J.Crew) (keys : Option (KeyPlan J.onceInterface.Call)) : Service J.onceInterface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (crews c).onceUnruled
end Halls

/-! ## Proofs -/

theorem Seat.makes (s : Seat) (h : Hash) (g) : s.making.evaluate h g = if (s.onceOf g).1.once.near.isSome then ((s.onceOf g).1.indexerOnce (s.onceOf g).2).evaluate h else Indexes.nothing := by
  cases s <;> (show (Guarded.makeOnce ..).evaluate h g = _; cases g <;> simp only [Guarded.makeOnce, Guarded.makeOne, evaluate_bind, evaluate_pure, cond_true, cond_false, apply_ite (DeterministicOracleAlgorithm.evaluate h)] <;> rfl)
theorem Seat.formedAt {s : Seat} (formed : s.FormedOnce) (g) : (s.onceOf g).1.once.near.isSome → (s.onceOf g).1.FormedOnce := by
  cases s; exacts [(formed.2 0).1.2.1.1 g, (Spun.formedOnceNamed _ (formed.2 0).1.2.1).1 g, formed.2.1.1 g]
theorem Seat.sameTags (s : Seat) {made made' : Stamps} (e : ∀ g, (made g).tag = (made' g).tag) : s.stampedNames made = s.stampedNames made' := by
  have k (S : Guarded p128) : S.tagsOf made = S.tagsOf made' := funext fun g => by simp only [Guarded.tagsOf, e]
  cases s <;> simp only [stampedNames, Rooms.stamped, Judge.stamped, k]
theorem Seat.frameOwn (s : Seat) (T made c) : (bif c then (s.stampedNames made).guardFrame else (s.stampedNames made).frame) = ((s.tagged T).stamp c).frame := by cases s <;> cases c <;> rfl
theorem _root_.KL.Fleet.id_named {p} [Big p] {F : Fleet p} {y} (same : ∀ i c, (bif c then (y i).guardFrame else (y i).frame) = ((F.C i).stamp c).frame) (x μ j) : (F.named y).id x μ j = F.id x μ j := by
  have e i c : ((F.named y).C i).stamp c = (F.C i).stamp c := by rw [Fleet.stamp_named, same]
  exact congrArg (Stamp.id · _ _ _ _) (e ..)
namespace Hall.Once
variable {G : Floor} {J : Hall G} (x z : J.Secrets) (made : J.Made)
theorem stampingBy (other) : stamping (J := J.runBy other) = stamping (J := J) := funext fun made =>
  congrArg (fun R => (Recast.all (I := J.face) (fun i => R (who i)) keyedPart).alongside _) (show stampingAt (J := J.runBy other) made = stampingAt (J := J) made from funext fun | .first | .board => rfl)
theorem kept [Lifetime] (q k m l) (y : (Proof.inner x z).admits m l) : (Keyed.inner x z q).admits ((stamping made).mode k m) l :=
  have each : ∀ w k m l, Proof.takesAt x z w m l → Keyed.takesAt x z w ((stampingAt made w).mode k m) l := fun
    | .first, k, ⟨i, none⟩, l, y => (congrArg (((Keyed.sites x z).node i).takes · l) ((J.seat i).modeAt _ (k i) (J.seat i).first).choose_spec.2).mpr y
    | .first, k, ⟨i, some m⟩, l, y => (congrArg (((Keyed.sites x z).node i).takes · l) ((J.seat i).modeAt _ (k i) m).choose_spec.1).mpr y
    | .board, _, _, _, y => y
  each _ _ _ _ y
theorem blind (k) (b : VerifiableInference.Batch J.interface.Mode) : Keyed.tells x z ⟨(stamping made).mode k b.mode, b.members⟩ = Proof.tells x z b :=
  have one (s : Seat) (T : s.Tables) (x blank blank' V f V' f' made k) : ∀ b : VerifiableInference.Batch (Option s.Places),
    ((s.taggedAt T blank).narrow V f).tells x ⟨(s.stamping made).mode k b.mode, b.members⟩ = ((s.nodeAt T blank').narrow V' f').tells x b := by cases s <;> rintro ⟨_ | _, _⟩ <;> rfl
  have each : ∀ w k (b : VerifiableInference.Batch (J.Turn w)), Keyed.tellsAt x z w ⟨(stampingAt made w).mode k b.mode, b.members⟩ = Proof.tellsAt x z w b := fun
    | .first, k, b => one _ _ _ _ _ _ _ _ _ _ (k _) ⟨b.mode.2, b.members⟩ | .board, _, _ => rfl
  each _ _ ⟨b.mode.2, b.members⟩
def TagsAt (h : Hash) : ∀ w, J.TTurn w → Prop | .first, m => ∀ y ∈ m.2, (J.seat m.1).TagsAt (fun g => made (m.1, g)) h y | .board, _ => True
theorem tags (h c p m) : let y := (stamping made).mode (((stamping made).start c p).evaluate h) m; TagsAt made h _ y.2 := by
  have each : ∀ w c p m, TagsAt made h w ((stampingAt made w).mode (((stampingAt made w).start c p).evaluate h) m) := fun
    | .first, _, _, _ => by simp only [TagsAt, stampingAt, seatsStamping, Recast.beside, Recast.showing, Recast.all, DeterministicOracleAlgorithm.evaluate_each]; exact Seat.tagsAt _ _ _ _ _ _
    | .board, _, _, _ => trivial
  rw [stamping, Recast.alongside_start]; simp only [Recast.alongside, Recast.all, DeterministicOracleAlgorithm.evaluate_each]; exact each ..
theorem parts : ∀ w, (stampingAt made w).part = keyedPart | .first | .board => rfl
theorem sameIds (h c) {p : J.interface.Published} {own} (e : (p.1 0).2 = .inl own) : shownId (J := J) ((stamping made).shows p (((stamping made).start c p).evaluate h)) = shownId p := funext fun j => by
    have k y : (((stamping made).shows p y).1 0).2 = .inl ((seatsStamping made).shows own (y.1 0)) := show Sum.inl ((seatsStamping made).shows (Sum.elim _ _ (p.1 0).2) _) = _ by rw [e]; rfl
    simp only [shownId, k, e, Sum.elim_inl]; cases (J.owner j).2; exacts [rfl, congrArg (List.headD · default) (Seat.guardsAt ..)]
theorem sameLimits [Lifetime] (t q) : inner t x z q = Keyed.inner x z q := by computes
variable (formed : J.FormedOnce)
include formed
theorem formed' : J.Formed := ⟨fun i => Seat.formedOf (formed.1 i)⟩
theorem good : J.indexes.Good := ⟨fun y => by rcases y with ⟨_, _ | _⟩ <;> simp [indexes], fun y => Seat.formedAt (formed.1 y.1) y.2, formed.2⟩
theorem adds (few : J.n ≤ 16) : (stamping made).Asks (2 ^ 60) (5 * 2 ^ 47 + 4) :=
  have seats := Recast.Asks.all (I := Ride.Linked Unit ℕ) (part := keyedPart) fun i => (Seat.cheapAt (fun g => made (i, g)) (formed.1 i)).2.1
  have each : ∀ w, (stampingAt made w).Asks (2 ^ 58) (5 * 2 ^ 47 + 4) := fun
    | .first => ⟨fun c _ => ManyProofsKit.qb_mono (by omega) (seats.1 c _), seats.2⟩ | .board => ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  have k := (Recast.Asks.all (I := J.face) (part := keyedPart) fun i : Fin 2 => each (who i)).alongside (c := 0) (more := pure) fun _ => trivial
  ⟨fun c p => ManyProofsKit.qb_mono (by omega) (k.1 c p), k.2⟩
variable {x made}
set_option maxHeartbeats 1600000 in
theorem served (ways : J.Ways) {hash} {u : ServiceView J.tcourt} {v : ServiceView J.keyedAsRun} : let h := endRule.on hash; let r := (J.indexes.jobs.dedup.mapM Ahead.Job.run).evaluate h; let made := J.indexes.madeOf r
    Shown (seatTags (r.map (·.2))) x hash u → (∀ y ∈ u.batches, ∃ m, y.1 = (stamping made).mode (((stamping made).start u.commitment u.published).evaluate h) m) →
    ServiceView.onRequests (I := J.keyedAsRun) (ways.labels x).tag v = (stamping made).view h u → ways.OnceServed x hash v fun y => ((made y).tag, (made y).sealed) := by
  rintro h r made ⟨own, is, seats, held, ids⟩ named e
  have real : made = J.indexes.made h := (Indexes.made_eq (good formed) h).symm
  let z i : Stamps := fun g => made (i, g)
  have makes i : z i = (J.seat i).making.evaluate h := funext fun g => (congrFun real _).trans (Seat.makes ..).symm
  have alike i g : (seatTags (J := J) (r.map (·.2)) i g).tag = (z i g).tag := by
    simp only [seatTags, z, made, Indexes.madeOf, spread_map]; split; swap; · rfl
    cases spread _ r _ <;> rfl
  replace e := e.trans (Recast.view_alongside ..)
  let w := ServiceView.only (I := J.keyedFace) v.without 0; let R := seatsStamping made; let y := R.view h own
  have a : ServiceView.onRequests (I := J.keyedFace.moded (J.Turn .first)) (fun m => (ways.labels x).tag ⟨0, m⟩) w = posted (I := J.keyedSeated) Sum.inl y :=
    (ServiceView.only_onRequests (I := J.keyedFace) (ways.labels x).tag v.without 0).trans ((congrArg (fun y : ServiceView J.keyedAsRun => ServiceView.only (I := J.keyedFace) y.without 0) e).trans
      ((Recast.only_view (I := J.face) (R := fun i => stampingAt made (who i)) (fun _ => parts _ _) _ u.without 0).trans ((congrArg _ is).trans (Recast.view_showing R (fun _ => rfl) _ own))))
  have p : w.published = .inl y.published := congrArg (·.published) a
  let own' : ServiceView J.keyedSeated := { w with published := y.published }
  have b : ServiceView.onRequests (I := J.keyedSeated) (fun m => (ways m.1).tag (x.own _) m.2) own' = y := congrArg (fun q : ServiceView (J.keyedFace.moded (J.Turn .first)) => ({ q with published := y.published } : ServiceView J.keyedSeated)) a
  have first i : y.published.1 i = ((own.published.1 i).1, ((J.seat i).stamping (z i)).shows (own.published.1 i).2 ((((J.seat i).stamping (z i)).start (own.published.1 i).1 (own.published.1 i).2).evaluate h)) := by
    simp only [y, R, Recast.view, seatsStamping, Recast.beside, Recast.all, DeterministicOracleAlgorithm.evaluate_each]; rfl
  refine ⟨own', by show w = { w with published := _ }; rw [← p], fun i => (ways i).servedOnce (x.own i) (z i) (formed.1 i) (makes i) ((congrArg (fun N => let s := J.seat i; ((s.tagged (J.tables i)).named N).Shows (s.plans.links s.papers.pair) s.someTagged (s.blank (J.tables i)) (fun _ => True) (2 ^ 26) (x.own i) s.budget h (ServiceView.only (I := Ride.Linked Unit ℕ) own.without i)) (Seat.sameTags _ (alike i))).mp (seats i).1) (seats i).2 (fun y m => ?_)
    ((ServiceView.only_onRequests (I := keyedTurns Unit) (M := fun i => Option (J.seat i).Places) (fun m => (ways m.1).tag (x.own _) m.2) own'.without i).trans ((congrArg (fun y : ServiceView J.keyedSeated => ServiceView.only (I := keyedTurns Unit) y.without i) b).trans
      (Recast.only_view (I := Ride.Linked Unit ℕ) (R := fun i => (J.seat i).stamping (z i)) (fun _ => Seat.partsAt _ _) _ own.without i))), fun e => ?_, ?_⟩
  · obtain ⟨t, n, c⟩ := List.mem_filterMap.1 m
    obtain ⟨s, o, d⟩ := List.mem_filterMap.1 (show t ∈ (ServiceView.only (I := J.face) u.without 0).batches by rw [is]; exact n)
    have f : TagsAt made h _ s.1.2 := let ⟨r, f⟩ := named s o; f ▸ tags ..
    obtain ⟨⟨_, _⟩, _⟩ := s; split at d <;> cases d
    rename_i z; cases z
    split at c <;> cases c
    rename_i z; cases z; exact f
  · obtain ⟨f, a, zero, k⟩ := held e
    have go {s : Seat} {T g} (t : s.Tie T g) (formed : s.FormedOnce) {made made' : Stamps} (is : made = s.making.evaluate h) (alike : ∀ g, (made' g).tag = (made g).tag) {c root file} (k : t.HeldAt made' h (Star.filed g c f root file)) :
        ∃ files, (s.stamping made).shows [f] (((s.stamping made).start c [f]).evaluate h) = [files] ∧ Member.TakesOnce _ t.joined hash (stampsOf made g) (Star.filed g c files root file) := by
      obtain ⟨s, T, g, t⟩ := t; subst is
      have e (S : Guarded p128) : S.tagsOf made' = S.tagsOf (s.rooms.outer.make.evaluate h) := funext fun g => by simp only [Guarded.tagsOf, alike]; rfl
      refine ⟨_, congrArg (fun k => List.map (newly (Prod.snd k)) [f]) (Outer.started ..), fun other has same => ?_⟩
      simp only [Seat.Tie.HeldAt, e] at k
      exact t.bound.takesOnce (formed.2 0).1 k zero other ((s.member.first T (Seat.blank (.kit s) T) hash).1.2.2.2 other has _ _ same)
    show ∃ files, (y.published.1 _).2 = _ ∧ Member.TakesOnce _ _ _ _ (Star.filed _ (y.published.1 _).1 _ _ _)
    rw [first, a]; exact go (J.tie e) (formed.1 _) (makes _) (alike _) k
  · obtain ⟨id, e⟩ := ids
    refine ⟨id, fun i => ?_⟩
    show (y.published.1 i).1 = _ ∧ (y.published.1 i).2.map _ = _
    rw [first]; exact ⟨(e i).1, (Seat.guardsAt ..).trans (e i).2⟩
end Hall.Once
namespace Halls
variable {G : Floor} {J : Halls G}
namespace Once
open Hall.Once
open _root_.KL.Final.Halls.Proof (ids_eq Started ids_ask id_turned)
open Halls.Keyed (below keeps)
set_option maxHeartbeats 1000000 in
attribute [local irreducible] Stamp.id Star.Stock.id in
theorem shownAt {x : J.Secrets} (k : Tied x) {d h ω} {t Z u b y} (m : y ∈ ((Compiler.Joint.startFrom (Z := Z) Compiler.Joint.noStock u b Compiler.Joint.noRoot ω).run h).support)
    (named : ∀ a ∈ ((u ω.1).run h).support, ((J.hall d).nfleet t).Named (fun j => (((J.hall d).nfleet t).id (x d).own ω.1 j).evaluate h) (Prod.fst a.2.1)) [(J.hall d).Formed] : Hall.shownId (J := J.hall d) y.2.1 ∘ J.named = (ids x ω).evaluate h := funext fun i => by
  obtain ⟨⟨a, v, e, -⟩, -⟩ := mem_from m
  have r := (k d).2 i
  rw [ids_eq]; dsimp only [Function.comp]; generalize J.named i = j at r ⊢
  have n := named a v ((J.hall d).owner j).1; have o : ((J.hall d).nfleet t).base _ _ = j := ((J.hall d).owns j).1
  have own : ((J.hall d).nfleet t).id (x d).own ω.1 j = (J.hall d).tfleet.id (x d).own ω.1 j := Fleet.id_named (F := (J.hall d).tfleet) (fun i c => Seat.frameOwn ..) ..
  refine Eq.trans (b := (((J.hall d).nfleet t).id (x d).own ω.1 j).evaluate h) ?_ ((congrArg _ own).trans ((Halls.Proof.last ..).trans (congrArg (fun y => (Stamp.id y.2.1 y.1 y.2.2.1 y.2.2.2 (ω.1 j)).evaluate h) r)))
  simp only [Hall.shownId, e]; revert o; cases ((J.hall d).owner j).2 <;> intro o
  exacts [n.1.trans (by rw [o]), (congrArg (List.headD · default) n.2).trans (by rw [o]; rfl)]
theorem shyCommit {N A h ok} [DecidableEq N] (u : Shy h ok) {part : Committed N A} (plain : Star.Plain part) (other : Compiler.Joint.Other part) (pieces x r) : Ride.Only h ok (part.commit pieces x r) := by
  have point {d} := Star.chain' (h := h) (u.first _ (.tail _ (other _ (.tail _ (.head _)))) d)
  have above k : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Ride.Only h ok (rootAbove k l) := by
    induction k with
    | zero => exact fun _ _ => Ride.only_pure _
    | succ _ ih => exact fun l all => (u.levelAbove l all).bind (ih _ ((levelAbove_facts h l).2.1 all))
  have root {shape : TreeShape} {l} (e : shape.rule.saltLength ≠ 0) : Ride.Only h ok (shape.root l) := by
    refine (Ride.only_mapM fun place m => u.leaf _ _ _ _ fun w => absurd (by rw [w]; rfl) e).bind ?_
    split; exacts [(u.fours _ (by simp [length_leafHash])).bind (above _ _ (levelOfFours_facts h _).2.1), above _ _ (by simp [length_leafHash])]
  refine (u.string _).bind ((root plain.1).bind ((point.1.bind (u.value point.2 _)).bind ((root (by simp [Committed.sealShape, LeafRule.saltLength])).bind ?_)))
  rw [← TreeShape.build_root]; exact u.sealed part _
theorem stampingBy (other) : stamping (J := J) = stamping (J := J.runBy other) := funext fun made => congrArg J.addingBy (funext fun d => (congrFun (Hall.Once.stampingBy (other d)) (made d)).symm)
theorem addingBy (other) : J.addingOnce = (J.runBy other).addingOnce := by
  have k {R R' : J.Made → type_of% J.adding} {b b' s s'} (e : R = R') : Recast.behind R b keyedPart s (fun made p => (⟨p.1, p.2, fun y => ((made _ y).tag, (made _ y).sealed)⟩ : J.onceAsRun.Published)) = Recast.behind R' b' keyedPart s' fun made p => ⟨p.1, p.2, fun y => ((made _ y).tag, (made _ y).sealed)⟩ := by
    subst e; obtain rfl : b = b' := (s fun _ _ => Indexes.nothing).symm.trans (s' _); rfl
  exact k (stampingBy other)
set_option maxHeartbeats 1000000 in
theorem shows {x : J.Secrets} (k : Tied x) [∀ d, (J.hall d).Formed] (h d t ω y) (m : y ∈ ((Hall.Once.startFrom t (x d) ω).run h).support) : Hall.shownId (J := J.hall d) y.2.1 ∘ J.named = (ids x ω).evaluate h :=
  shownAt k (u := seatsFrom t (x d)) (Z := fun w => (member _ (seats t (x d)) (fun j => (noNode j).service j.elim0) w).State) m
    (Fleet.service_named (V := fun _ _ => True) (a := fun _ _ _ => True) (V' := fun _ _ => True) (a' := fun _ _ _ => True) (more := ((J.hall d).nstar t).files ((x d).nhands t)) (ready t) (fun i => ((J.hall d).seat i).blank ((J.hall d).tables i)) (tied t (k d).1) ω.1)
variable (formed : J.FormedOnce)
include formed
set_option maxHeartbeats 800000 in
theorem found [Lifetime] (renews : ∀ ids, (J.hall ids).Renews) (crew : J.Crew) : HoldsInEveryRun crew.onceUnruled J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → crew.OnceServed hash view := by
  let K := J.runBy crew.other; let x : K.Secrets := crew.secrets; have k : Tied x := crew.tied; have : ∀ d, (K.hall d).Formed := fun d => ⟨(formed' (formed d)).1⟩
  have all := Ahead.picked_holds (jobs := K.jobs) (made := K.made) (pick := K.pick) (read := fun d y => Hall.shownId (J := K.hall d) y ∘ K.named) (admits := fun d => (Hall.Keyed.inner (x d) (x d) (2 ^ 64)).admits)
    (s := fun d m => Hall.Once.tagged (Hall.seatTags m) (x d)) (a := fun d m => Hall.Once.startFrom _ (x d))
    (fun d m => sameLimits (x d) (x d) _ _ ▸ Hall.Once.found (J := K.hall d) _ (renews d) (k d).1) (fun d m h => (starts_eq _ (x d) h).1) fun h d m ω _ y v => shows k h d _ ω y v
  have added := Recast.holdsAt (I := K.taggedFace.also K.Made) (R := K.addingOnce) (s := indexedBy x) (limits := below x x (2 ^ 64)) (admits := (Keyed.plain x x).admits) (fun k m => kept (x m.1) (x _) _ (2 ^ 64) (k.2 _) m.2) all
  have := Routing.holds (I := J.onceAsRun) (route := crew.route) (admits := J.limits.admits) (back := fun m => ⟨m.1, (crew.ways _).standsFor m.2⟩) (keeps crew x)
    (HoldsInEveryRun.onRequests (I := J.onceAsRun) (change := crew.marks.tag) added fun _ _ => id)
  rw [Crew.onceUnruled, addingBy crew.other]
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨u, ⟨⟨⟨picked, shown⟩, made⟩, named⟩, v⟩
  subst e; replace shown := shown finds hash rfl
  obtain ⟨c, ⟨⟨d, p⟩, y⟩, b, a, q, r⟩ := u; obtain rfl : y = K.made d (((K.jobs d).mapM Ahead.Job.run).evaluate (endRule.on hash)) := made
  let y := K.made d (((K.jobs d).mapM Ahead.Job.run).evaluate (endRule.on hash)); let R d := Hall.stamping (y d); let u : ServiceView K.taggedFace := ⟨c, ⟨d, p⟩, b, a, q, r⟩
  replace v := v.trans (Recast.view_behind (R := stamping (J := K)) (same := back) (fun _ => rfl) _ _)
  let p' := (R d).shows p (((R d).start c p).evaluate (endRule.on hash))
  have one : view.published = ⟨d, p', fun i => ((y d i).tag, (y d i).sealed)⟩ := (congrArg (·.published) v).trans (congrArg (fun k => (⟨d, (R d).shows p k, fun i => ((y d i).tag, (y d i).sealed)⟩ : J.onceAsRun.Published)) (Recast.chosen_start (I := Ride.Linked Unit ℕ) (R := R) ..))
  have e : ServiceView.onRequests (I := K.keyedAsRun) crew.marks.tag { KL.asRun view with published := ⟨_, view.published.2.1⟩ } = (stamping y).view (endRule.on hash) u := congrArg (fun a : ServiceView J.onceAsRun => ({ a with published := ⟨_, a.published.2.1⟩ } : ServiceView K.keyedAsRun)) v
  rw [one] at e ⊢
  have served := Hall.Once.served (J := K.hall d) (formed d) (crew.ways d) shown (fun y m => by
      obtain ⟨s, o, f⟩ := List.mem_filterMap.1 m
      obtain ⟨t, g, rfl⟩ := Option.map_eq_some_iff.1 f
      obtain ⟨⟨_, r⟩, n⟩ := named s o
      replace n := (gate_eq g).symm.trans n; cases n
      exact ⟨r, (congrArg (fun k : K.addingOnce.Known => (Hall.stamping (k.1 d)).mode (k.2 d) r) (evaluate_bind ..)).trans (congrArg ((R d).mode · r) (Recast.chosen_start (I := Ride.Linked Unit ℕ) (R := R) ..))⟩)
    ((Recast.among_onRequests (I := keyedTurns Unit) (M := fun d => (K.hall d).interface.Mode) (P := fun d => (K.hall d).interface.Published) crew.marks.tag d p' _).trans ((congrArg (ServiceView.among (I := keyedTurns Unit) (M := fun d => (K.hall d).interface.Mode) (P := fun d => (K.hall d).interface.Published) d p') e).trans
      (Recast.among_view (I := Ride.Linked Unit ℕ) (R := R) (fun _ => rfl) _ u rfl)))
  obtain ⟨own, is, -⟩ := shown
  exact ⟨picked.trans (congrArg (fun f => K.pick (f ∘ K.named)) (sameIds (y d) _ c (congrArg (·.published) is)).symm), served⟩
variable (room : J.HasRoom) {standIn : J.Secrets} (quiet : ∀ ids, (standIn ids).Quiet) (k' : Tied standIn) {other : J.Other} {x : (J.runBy other).Secrets}
include room quiet k'
set_option maxHeartbeats 1600000 in
theorem near [Lifetime] (k : Tied x) {q} (fewer : q ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) (marks : J.Ids → List Ahead.Mark) : let z d := Hall.Proof.moved (other d) (standIn d); let K := J.runBy other
    ZeroKnowledgeBy (I := K.taggedFace) ((programAt standIn marks).simulator.extend (Star.same _).remembering)
      (chosen (fun d => Hall.Once.tagged (Hall.seatTags (marks d)) (x d)) (picking _ G.first (ids x) K.pick fun d => Hall.Once.startFrom _ (x d)))
      (fun y => PMF.pure (Hall.Keyed.tells (x y.mode.1) (z _) ⟨y.mode.2, y.members⟩)) (below x z q) (2 * (J.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167)) := by
  have : ∀ d, (J.hall d).Formed := fun d => formed' (formed d); have : ∀ d, ((J.runBy other).hall d).Formed := fun d => ⟨(formed' (formed d)).1⟩
  let K := J.runBy other; let z : K.Secrets := fun d => Hall.Proof.moved (other d) (standIn d)
  let t d := Hall.seatTags (J := J.hall d) (marks d)
  have stock := Compiler.Joint.noAlone
  have m d := movesReal (H := K.hall d) (t d) (x d) (standIn := z d) (Hall.Proof.roomBy (room.2 d).1) (quiet d); have b d := belowAcross (t d) (room.2 d).1 (quiet d) (k' d).1 (k d).1 fewer
  have m' d := movesMade (t d) (room.2 d).1 (quiet d) (k' d).1 (tells (J := K.hall d) (t d) (x d) (z d) :)
  have free : G.first.QueryBound 0 := firstDraw_quiet stock (Hall.Keyed.masters (J := K.hall K.usual) (x K.usual).own ▸ Kits.Sites.quiet)
  let s d := Hall.Once.bare (J := K.hall d) (t d) (x d) (z d); let a := picking (fun d => (s d).State) G.first (ids x) K.pick fun d => bareFrom (J := K.hall d) (t d) (x d) (z d)
  let told (y : VerifiableInference.Batch K.taggedFace.Mode) := tells (J := K.hall y.mode.1) (t _) (x y.mode.1) (z _) ⟨y.mode.2, y.members⟩
  have near : Star.Below (chosen s a).world (Star.Program.world (I := K.taggedFace) (programAt standIn marks) told) ⟨fun m => (Hall.Once.inner (J := K.hall m.1) (t _) (x m.1) (z _) q).admits m.2, Lifetime.turns, q, 2 ^ 64⟩ (2 * (K.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167)) := by
    refine picked_below (s := s) (P := fun d => (Hall.Once.program (t d) (standIn d) :)) (a := fun d => bareFrom (J := K.hall d) (t d) (x d) (z d)) (a' := fun d => (Hall.Once.programFrom (t d) (standIn d) :)) (told := fun d => tells (J := K.hall d) (t d) (x d) (z d)) (admits := fun d => (Hall.Once.inner (J := K.hall d) (t d) (x d) (z d) q).admits)
      (read := fun d y => Hall.shownId (J := K.hall d) y ∘ K.named) (files := fun _ σ => movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) id))) free (fun _ => (if_neg ·)) (fun d h => ?_) (fun σ h h' t => ⟨fun ω => ?_, fun d => ?_⟩) (fun h d ω _ => ⟨fun y v => ?_, fun y v => ⟨?_, ?_⟩⟩) fun d run E => ?_
    · exact ⟨court_from (s := bareSeats (J := K.hall d) (t d) (x d) (z d)) Compiler.Joint.noAlone _ ((service_from (Hall.Once.sites (J := K.hall d) (t d) (x d) (z d)) ..).trans (congrArg (RandomizedOracleAlgorithm.bind · _) (masters (J := K.hall d) (t d) (z d).own))) _, (starts_eq _ _ h).2⟩
    · have one {L : Halls G} (y : L.Secrets) : (ids y ω).evaluate h' = σ ∘ (ids y ω).evaluate h := by simp only [ids_eq, id_turned _ _ t]; rfl
      exact ⟨one x, one standIn⟩
    · exact (And.intro ((m d).1 σ h h' t) (m' d σ h h' t)).imp (.imp fun _ => .imp_right fun v ω _ => v ω) (.imp fun _ => .imp_right fun v ω _ => (v ω).1)
    · exact shownAt k v (Fleet.service_named (ready (J := K.hall d) (t d)) (z d).own (tied (J := K.hall d) (t d) (k d).1) ω.1)
    · refine Eq.trans (b := Hall.shownId (J := J.hall d) y.2.1 ∘ J.named) (funext fun i => by show Hall.shownId _ (J.named i) = Hall.shownId (J := J.hall d) _ (J.named i); rfl) ?_
      exact shownAt k' (Z := fun w => (memberProgram _ (seatsProgram (t d) (standIn d)) noNode w).State) v (Halls.Proof.named (ready (t d)) (tied (t d) (k' d).1) _ _ _ _)
    · exact congrFun (((m' d id h h ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩).choose_spec.2 ω).2 y v)
    exact (b d run E).trans (add_le_add le_rfl (by gcongr; exact (room.2 d).2))
  have e := congrArg (fun z : ∀ d, Started (K.hall d).tcourt G.Drawn => chosen (fun d => (z d).1) (picking _ G.first (ids x) K.pick fun d => (z d).2)) (funext fun d => both_eq (J := K.hall d) (t d) (x d) (z d))
  have k : ZeroKnowledgeBy (I := K.taggedFace) _ _ _ _ _ := Star.remembered fun run => Star.Program.lazy _ _ run ▸ near.near run
  rw [← show _ = chosen s a from e] at k
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
theorem meek (k : Tied x) : let K := J.runBy other
    Meek (fun d m => Hall.Once.tagged (Hall.seatTags m) (x d)) (fun d m => Hall.Once.startFrom _ (x d)) K.jobs G.first (ids x) 128 (41 * 2 ^ 35) (2 ^ 55) (2 ^ 73) (3 * 2 ^ 53) := by
  intro K; have : ∀ d, (K.hall d).Formed := fun d => ⟨(formed' (formed d)).1⟩
  let z : K.Secrets := fun d => Hall.Proof.moved (other d) (standIn d)
  have stock := Compiler.Joint.noAlone
  have e d m := both_eq (J := K.hall d) (Hall.seatTags m) (x d) (z d)
  refine ⟨fun d => Indexes.jobs_good (good (J := K.hall d) (formed d)) ?_, firstDraw_quiet stock (Hall.Keyed.masters (J := K.hall K.usual) (x K.usual).own ▸ Kits.Sites.quiet), fun ω => ⟨?_, fun h ok u => ?_⟩, fun d m => ?_, fun d m => ?_⟩
  · have := (room.2 d).1.few.1
    simp only [Hall.indexes, List.length_map, List.product, List.length_flatMap, List.length_finRange, List.length_cons, List.length_nil, List.map_const', List.sum_replicate_nat]; show (J.hall d).n * 2 ≤ _; omega
  · have : (J.runBy other).k ≤ 64 := room.1
    erw [ids, Ride.step_bind]; exact Ride.qb_mono _ (qb_done (ids_ask _ _ le_rfl _ _) _) (by rw [List.length_finRange]; omega)
  · refine (Ride.only_mapM fun i _ => ?_).bind (Ride.only_pure _)
    generalize K.named i = j
    · exact (u.string _).bind (let y := Hall.held (x K.usual) j; shyCommit u (part := (Kits.filled (y.2.1.part y.1)).salted) ⟨nofun, nofun, rfl, rfl⟩ (KL.other false y.1 ⟨rfl, rfl⟩) _ _ _)
  · have t := timid (Hall.seatTags m) (x d) (standIn := z d) (Hall.Proof.roomBy (room.2 d).1) (quiet d)
    exact (congrArg (fun y : Started (K.hall d).tcourt G.Drawn => Timid y.1 ∧ ∀ ω h ok, Shy h ok → Star.Avoids h ok (y.2 ω)) (e d m)).mpr ⟨t.1, fun ω h ok u => t.2 h ok u ω⟩
  · exact (congrArg (fun y : Started (K.hall d).tcourt G.Drawn => (∀ ω, (y.2 ω).QueryBound (2 ^ 73)) ∧ ∀ σ, (∀ u l, (y.1.batch σ u l).QueryBound (3 * 2 ^ 53)) ∧ ∀ i a, (y.1.part σ i a).QueryBound 0) (e d m)).mpr
      (movesReal _ (x d) (standIn := z d) (Hall.Proof.roomBy (room.2 d).1) (quiet d)).2
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hides [Lifetime] (crew : J.Crew) : crew.onceUnruled.AsksAtMost (2 ^ 74) (2 ^ 55) 0 ∧
    ZeroKnowledgeBy (onceSimulator standIn) crew.onceUnruled crew.leak J.limits (2 * (J.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143) := by
  let other := crew.other; let K := J.runBy other; let x : K.Secrets := crew.secrets; let z : K.Secrets := fun d => Hall.Proof.moved (other d) (standIn d)
  have : ∀ d, (K.hall d).Formed := fun d => ⟨(formed' (formed d)).1⟩; have most := Lifetime.most
  have mild := meek formed room quiet k' crew.tied
  have seam := (picked_hides (made := K.made) (pick := K.pick) (read := fun d y => Hall.shownId (J := K.hall d) y ∘ K.named) mild (by norm_num) (fun h d m ω _ y v => shows crew.tied h d _ ω y v) (limits := below x z (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 60))
    (sim := fun m => (programAt standIn m).simulator.extend (Star.same _).remembering) fun m run => by have k := near formed room quiet k' crew.tied (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 60 + (128 * (41 * 2 ^ 35 + 1) + 1)) (by omega) m; unfold ZeroKnowledgeBy at k; exact (k run).1).mono'
    (add_le_add le_rfl (Ahead.error_le (by norm_num) (by norm_num) (show 2 ^ 73 + (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 60 + Lifetime.turns * (3 * 2 ^ 53)) ≤ _ by omega)))
  have few made : (stamping (J := K) made).Asks (2 ^ 60) (5 * 2 ^ 47 + 4) := Recast.Asks.chosen (I := Ride.Linked Unit ℕ) fun d => adds (J := K.hall d) _ (formed d) (room.2 d).1.few.1.1
  have adds : K.addingOnce.Asks (2 ^ 60) (5 * 2 ^ 47 + 4) := Recast.Asks.behind (R := stamping) (same := back) few
  let told (y : VerifiableInference.Batch K.interface.Mode) := Hall.Proof.tells (x y.mode.1) (z _) ⟨y.mode.2, y.members⟩
  have added := Recast.hides (I := K.taggedFace.also K.Made) (R := K.addingOnce) (limits := below x z (2 ^ 64)) (admits := (Keyed.plain x z).admits) (fun k m => kept (x m.1) (z _) _ (2 ^ 64) (k.2 _) m.2) (told := fun y => PMF.pure (told y))
    (fun k y => congrArg _ (blind (x _) (z _) _ (k.2 _) ⟨y.mode.2, y.members⟩)) adds seam
  have same : J.classes = K.classes := by
    unfold classes; simp only [show ∀ d, (J.hall d).classes = (K.hall d).classes from fun d => Hall.Proof.classesBy]; rfl
  have reads : (fun y : J.taggedFace.Published => Hall.shownId (J := J.hall y.1) y.2 ∘ J.named) = fun y => Hall.shownId (J := K.hall y.1) y.2 ∘ K.named := funext₂ fun y i => by show Hall.shownId (J := J.hall y.1) _ (J.named i) = Hall.shownId _ (J.named i); cases J.named i <;> rfl
  rw [onceSimulator, same, reads, Crew.onceUnruled, addingBy other, show crew.leak = routedLeak (I := J.onceAsRun) crew.route (crew.marks.leak fun y => PMF.pure (told y)) from funext fun y => by
      rw [Crew.leak, Hall.Ways.leak_eq _ _ (z _)]; exact ((congrArg _ ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)).trans (Eq.symm ((congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)))]
  exact ⟨Rooms.Proof.routed_asks (I := J.onceAsRun) (Guarded.asks_change (Recast.asks (I := K.taggedFace.also K.Made) adds (picked_asks mild)) _) (by norm_num) (by norm_num),
    Routing.hides (I := J.onceAsRun) (route := crew.route) (back := fun m => ⟨m.1, (crew.ways _).standsFor m.2⟩) (limits := { Keyed.plain (J := K) x z with admits m l := (Keyed.plain (J := K) x z).admits m (l.map (crew.marks.tag m)) }) (admits := J.limits.admits)
      (keeps crew z) (Grading.zeroKnowledge (I := J.onceAsRun) crew.marks (limits := Keyed.plain (J := K) x z) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)⟩
omit formed room quiet k'
theorem ruled [Lifetime] : (2 * (J.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167) + 1 / 2 ^ 143 + 1 / 2 ^ 250 : ℝ≥0∞) ≤ J.error := by
  rw [error]; over_turns
end Once
variable (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.Secrets} (quiet : ∀ ids, (standIn ids).Quiet) (stands : Tied standIn)
include formed room quiet stands
/-- **4 and 5 for picked halls under all keys**, by one simulator for all crews, fixed or drawn. One view sees all that kits, judges, roots, twins, bonds and pairs show. -/
theorem crewsServeUnderAllKeys [Lifetime] : (∀ crew : J.Crew, HoldsInEveryRun crew.onceService J.limits crew.OnceServed ∧ ZeroKnowledgeBy (onceSimulator standIn) crew.onceService crew.leak J.limits J.error) ∧
    ∀ count (crews : Fin (count + 1) → J.Crew) keys, HoldsInEveryRun (onceDrawnBy crews keys) J.limits (fun hash view => ∃ c, (crews c).OnceServed hash view) ∧
      ∀ leak, (∀ c, (crews c).leak = leak) → ZeroKnowledgeBy (onceSimulator standIn) (onceDrawnBy crews keys) leak J.limits (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have found := Once.found formed fun d => (room.2 d).1.renews
  ⟨fun crew => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (found crew) (fun _ _ _ => id) run h view seen h rfl, fun run => ((Once.hides formed room quiet stands crew).2.underRule endRule_rare run).imp_left (·.trans Once.ruled)⟩,
    fun _ crews keys => ⟨keyed_holds (I := J.onceInterface) keys (fun _ _ _ => id) fun c run h view seen finds hash e => ⟨c, found (crews c) run h view seen finds hash e⟩, fun _ same =>
      undrawn (keyed_hides (I := J.onceInterface) keys (fun c => same c ▸ Once.hides formed room quiet stands (crews c)) Once.ruled (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 74) (b := 2 ^ 55) (by norm_num) (by norm_num)))⟩⟩
end Halls
end KL.Final
