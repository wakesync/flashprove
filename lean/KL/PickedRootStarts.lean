-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootStarts.lean: under any bytes and at any one-time indexes, the start of a tree's service is the provider's releases, its coins open, and its twins pass. After KL/KeyedOnceRootStarts, KeyedOnceRootServes and FinalRingOnce. -/
import KL.PickedRootTwin
noncomputable section
namespace KL.Picked
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
namespace Ring
open KL.Final.Ring KL.Final.Ring.Proof
variable {J : Final.Ring} {x : J.circle.Secrets} (t : Seal J)
set_option maxHeartbeats 800000 in
theorem begun (formed : J.Formed) (fine : Fine t) (k : Tied x) (more h) : ∀ a ∈ ((taggedBesides x (proversAt t) more).start.run h).support, OneId a.2.1 ∧
    a ∈ (((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more fun i => (state.1 i).2.2.1).start.run h).support := fun a m => by
  have begins μ (d : μ ∈ (J.draw.run h).support) y m := Fleet.begins (F := fleetAt t) (fun i => (J.staff i).blank) (ready t formed fine) (Fleet.Tied.named (F := J.taggedFleet) (Final.Ring.Keyed.tied k)) h μ (masters t formed fine _ ▸ d) y m
  obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
  have b := begins μ d y (Star.mem_each u₀)
  refine ⟨?_, into_bind (into_bind (Compiler.Kits.into_each b.1) ((PMF.mem_support_pure_iff ..).2 rfl)) v⟩
  obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; exact b.2
set_option maxHeartbeats 800000 in
theorem oneId (formed : J.Formed) (fine : Fine t) (rules : Rules x) (more h) : (taggedBesides x (rulesAt t rules) more).Begins h fun _ published => OneId published := by
  obtain ⟨k, hands, e⟩ := filed rules
  rw [(e t more).1]
  exact fun a m => (begun (J := J.taking (adopting rules)) t formed fine k more h a m).1
/-- Twins pass where the words of the one-time indexes are held. -/
def Held (h : Hash) (y : J.taggedFace.Published) : Prop := ∀ e, let i := J.ties.memberOf e; ∃ f, (y.1 i).2 = [f] ∧
  ((J.circle.tie e).bound.wide.beside (t.2 e) (t.1 i).oneTime (t.1 i).frame).Passes h (Star.filed false (y.1 i).1 f (y.2.1 (J.ties.rootOf e)) (y.2.2 e))
set_option maxHeartbeats 800000 in
theorem first (i h) : let A := (proversAt t i).node (J.site i).budget; let S := (J.site i).member.base.kernel; let N := (J.site i).member.base.names ((t.1 i).at 0); let S' := S.named N
    let s := (drawString S'.index.pieces).evaluate h; let H := (J.site i).provider.planned 0
    ∀ r ∈ (A.honest.sample.run h).support, r.2.Full 32 ∧ let c := (S'.workers H ((J.tables i).1.1.named N) S'.bareKinds id id).committers (x.own i) r.1; let both := (Ride.released A.honest (x.own i) r).evaluate h
    both ≍ ((S'.stack _ c false s r.2).evaluate h, (S'.stack _ c true s (upper r.2)).evaluate h) := by
  intro A S N S' s H r m
  let C := (J.staff i).tagged.best.named (namesAt t i); let T : Spun p128 := C.S; let c := (T.workers C.H C.W T.bareKinds id id).committers (x.own i) r.1
  have e : (Ride.released A.honest (x.own i) r).evaluate h = ((T.stack _ c false s r.2).evaluate h, (T.stack _ c true s (upper r.2)).evaluate h) := Ride.release_at (P := C.firstAt (J.staff i).someTagged) rfl _ h
  exact ⟨salts_full (x := CodeToy.uniform _) (fun _ => trivial) m, heq_of_eq (e.trans (by computes))⟩
theorem passesBy {setup setup' : Final.Setup} {base base' g g'} (t : Bound setup base g) (t' : Bound setup' base' g') (no : g = false) (same : g = g' ∧ t.told = t'.told) (bare : (t'.root.half g').part.near = none) (N : Names setup.Places) (r r' : RootSeal)
    (one : r'.frame = r.frame ∧ r'.oneTime = r.oneTime) (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2)
    {x' : t'.Hands} (rows : x.2.rows = x'.2.rows) (hash blank some) {A : Star.Node ℕ} {z q'} (q : _ × Salts) (d : _ × Salts) (o : _ × Salts) (full : q.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (name : A.first.Name = ℕ) (string : A.first.randomString = setup.kernel.index.pieces) :
    let h := endRule.on hash; let B := (t.wide.under r).bond some; let S := setup.kernel.named N; let s := (drawString S.index.pieces).evaluate h
    let c := (S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 q.1
    let both := (Ride.released A.honest z q').evaluate h; let a := (A.sides z q').evaluate h; let b := (((t'.wide.under r').stock blank).release x' d).evaluate h
    both ≍ ((S.stack _ c false s q.2).evaluate h, (S.stack _ c true s (upper q.2)).evaluate h) →
    (t.wide.beside r N.bound N.frame).Passes h (Star.filed false both.1.commitment (Ride.shownBy both) b.1 ((B.make (x, q.1, Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  subst no; obtain ⟨rfl, told⟩ := same; obtain ⟨_, _, batch⟩ := r'; obtain ⟨rfl, rfl⟩ := one
  exact Root.passesAt t N r passes total own t' told bare rows batch hash blank some q d o full name string
variable (formed : J.Formed) (fine : Fine t) (twins : ∀ e, J.ties.guard e = false) (one : ∀ e e', (t.2 e').frame = (t.2 e).frame ∧ (t.2 e').oneTime = (t.2 e).oneTime)
include fine twins one
set_option maxHeartbeats 800000 in
theorem pass (hands : Hands x) (hash) : ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state =>
    filesBy t x (proversAt t) hands.held fun i => (state.1 i).2.2.1).Begins (endRule.on hash) fun _ y => Held t (endRule.on hash) y := by
  rintro a m e
  let E e := (J.circle.tie e).bound.wide.under (t.2 e); let z := (Once.wheel J).hands (proversAt t) E hands.held x.own hands.held
  have same {X : Fin J.ties.k → Type} (P) (E : ∀ e, Ridden p128 (X e) _) (held) : filesOf x P (fun e => (E e).only (held e)) = ((Once.wheel J).star P E held).files ((Once.wheel J).hands _ _ _ x.own held) := rfl
  rw [show filesBy t x (proversAt t) hands.held = _ from same _ E _] at m
  exact Star.begins_pass z (fun _ => false) (fun _ => rfl) (fun _ _ => trivial) (endRule.on hash)
    (Q := fun e y => let i := J.ties.memberOf e; ((J.circle.tie e).bound.wide.beside (t.2 e) (t.1 i).oneTime (t.1 i).frame).Passes (endRule.on hash) y) (fun e r m d o u v => by
      let i := J.ties.memberOf e; let M := (J.site i).member; let F := M.footing (J.tables i); have k := first (x := x) t i (endRule.on hash) r m
      have p := passesBy (J.circle.tie e).bound (J.circle.tie (J.ties.maker (J.ties.rootOf e))).bound (twins e) (J.ties.same e) (fine.2.2 _) (M.base.names ((t.1 i).at 0)) (t.2 e) (t.2 _) (one e _) F.passes F.meets.totals (x := hands.held e) (F.meets.totals.owes _)
        (x' := hands.held _) (hands.same e) hash (hands.held _) (hands.held e, fun _ _ => 0, fun _ _ => 0) (A := (proversAt t i).node (J.site i).budget) (z := x.own i) (q' := r) r d o ⟨k.1, u, v⟩ rfl rfl k.2
      exact cast (by computes) p) a m e
include formed
set_option maxHeartbeats 800000 in
theorem held (rules : Rules x) (hash) : (served t rules).Begins (endRule.on hash) fun _ published => Held t (endRule.on hash) published := by
  obtain ⟨k, hands, e⟩ := filed rules
  rw [served, (e t _).1, (e t (filesAt t rules)).2]
  intro a m
  have := pass (J := J.taking (adopting rules)) t fine twins one hands _ a (begun (J := J.taking (adopting rules)) t formed fine k _ _ a m).2
  exact cast (by computes) this
end Ring
namespace Root
open KL.Keyed (fixed fixed_bind fixed_each each_then)
variable {T : Keyed.Tree} (bytes : Seal T) (rule : T.Rule) (made : T.ring.Made)
abbrev honest (w : T.beside.Weights) (s : Keyed.Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) := let staff := (T.site kit).provider.toStaff
  Cards.Rooms.sideUnder (rule.kits.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (names bytes made kit)
theorem prover (w s kit r) : let staff := (T.site kit).provider.toStaff; let C := staff.tagged.named (names bytes made kit)
    ((honest bytes rule made w s kit).committers staff.someTagged (w.1 kit, s.1 kit) r).model = Keyed.Once.modelProver C.S C.H { rule.kits.model w kit with } (w.1 kit) r := by
  intro staff C
  exact (congrArg (fun t : Witness ((T.beside.sets kit).setup 0).kernel.model => Keyed.Once.modelProver C.S C.H { t with } (w.1 kit) r) (rule.kits.weightsAlone w s kit) :)
open Classical in
set_option maxHeartbeats 800000 in
theorem named (w s r h kit) : let staff := (T.site kit).provider.toStaff
    ((((honest bytes rule made w s kit).release staff.someTagged (w.1 kit, s.1 kit) (r kit)).evaluate h).2.headD CodeToy.Argument.noFiles).names = (namesAt bytes rule made w r kit).evaluate h := by
  intro staff; let C := staff.tagged.named (names bytes made kit)
  have k := Keyed.Tree.Proof.named (U := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := honest bytes rule made w s kit) (x := (w.1 kit, s.1 kit)) (model := Keyed.Once.modelProver C.S C.H { rule.kits.model w kit with } (w.1 kit)) Nat.one_pos (prover bytes rule made w s kit) (r kit) h (by infer_instance)
  refine k.trans ?_
  simp only [namesAt, releaseAt, through_evaluate_bind]; rfl
open Classical in
set_option maxHeartbeats 800000 in
theorem sameSides (rows s i r h) : let a := (sideAt bytes rule made (rule.weights rows) i r).evaluate h
    let b := (((Ring.rulesAt (ringSeal bytes made) (rule.rules rows s) i).node (T.site i).budget).sides ((rule.secrets rows s).own i) r).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false := by
  let staff := (T.site i).provider.toStaff; let C := staff.tagged.named (names bytes made i); let w := rule.weights rows
  have k := Keyed.Tree.At.sides (U := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts) (first := staff.someTagged)
    (honest := honest bytes rule made w s i) (x := (w.1 i, s.1 i)) (model := Keyed.Once.modelProver C.S C.H { rule.kits.model w i with } (w.1 i) r) rfl (prover bytes rule made w s i r) h (by infer_instance)
  have k' := Keyed.Tree.At.sidesOf ((Ring.rulesAt (ringSeal bytes made) (rule.rules rows s) i).node (T.site i).budget) ((rule.secrets rows s).own i) r h
  have a := k.1.trans (Eq.trans (by computes) k'.1.symm)
  have b := k.2.trans (Eq.trans (by computes) k'.2.symm)
  exact cast (by computes) (And.intro a b)
omit rule made bytes in
theorem strapped {n m k : ℕ} {memberOf : Fin k → Fin n} {rootOf : Fin k → Fin m} {maker : Fin m → Fin k} {cut : Fin k → List ℕ} {R : Fin n → Type} {E : ∀ e, Ridden p128 Unit (R (memberOf e))} {side side' : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen} {r : ∀ i, R i}
    (twins : ∀ e, (E e).front = false) (h) (same : ∀ i, let a := (side i (r i)).evaluate h; let b := (side' i (r i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false) {α} (g : _ → α) :
    let a := (Keyed.Root.strapDrawn memberOf rootOf maker cut E side r).bind fun y => .done (g y, y.2); let own := strapFiles memberOf rootOf maker cut E side' r
    (a.run h).map (·.2) = own.run h ∧ fixed h own = (fixed h a).bind fun y => .done y.2 :=
  ⟨((congrArg (PMF.map _) (Ride.run_bind ..)).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)))).trans (Keyed.Root.strap_files twins h same),
    Eq.symm ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans ((Ride.assoc ..).trans (Keyed.Root.strap_fixed twins h same)))⟩
section
variable {side : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts → DeterministicOracleAlgorithm Star.Seen} {hand : ∀ e, (T.ring.circle.tie e).bound.Hands} {x : T.ring.circle.Secrets} (provers : ∀ i, T.ring.TaggedParts i) (held : ∀ e, (T.ring.circle.tie e).bound.Hands)
  (hands : ∀ e, (hand e).1.2.1 = (held e).1.2.1 ∧ (hand e).2.rows = (held e).2.rows ∧ (hand e).2.tables = (held e).2.tables) (drawn : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts) (h : Hash)
  (same : ∀ i, let a := (side i (drawn i)).evaluate h; let b := (((provers i).node (T.site i).budget).sides (x.own i) (drawn i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false)
include hands same
set_option maxHeartbeats 800000 in
theorem twins_files : let own := Final.Ring.filesOf x provers (fun e => ((T.ring.circle.tie e).bound.wide.under (bytes.at e)).only (held e)) drawn
    ((twinFiles bytes side hand drawn).run h).map (·.2) = own.run h ∧ fixed h own = (fixed h (twinFiles bytes side hand drawn)).bind fun y => .done y.2 := by
  have e : (fun e => (((T.ring.circle.tie e).bound.wide.under (bytes.at e)).only (hand e)).via (Prod.fst (β := Salts))) = fun e => (((T.ring.circle.tie e).bound.wide.under (bytes.at e)).only (held e)).via Prod.fst :=
    funext fun e => congrArg (Ridden.via · _) ((Ridden.only_under ..).trans ((congrArg (Ridden.under · (bytes.at e)) (Keyed.Root.only_twin _ (T.alone.1 e).1 _ _ (hands e))).trans (Ridden.only_under ..).symm))
  have k := strapped (rootOf := T.ties.rootOf) (maker := T.ties.maker) (cut := fun e => (T.ties.tie e).cut) (E := fun e => (((T.ring.circle.tie e).bound.wide.under (bytes.at e)).only (hand e)).via Prod.fst) (fun e => (T.ring.circle.tie e).bound.fits.1.trans (T.alone.1 e).1) h same
    fun made => (opens (T.ring.circle.tie T.maker).bound (Keyed.Root.rootIsTwin T.toGrove) (makerSeal bytes) (bytes.at T.maker) (hand _) (made.1 T.root :)).choose
  unfold twinFiles Final.Ring.filesOf; erw [← e]; exact k
end
set_option maxHeartbeats 800000 in
theorem bothFiles (rows s) (r : ∀ kit, T.ring.circle.wheel.Drawn kit × Salts) (h) : let own := Ring.filesAt (ringSeal bytes made) (rule.rules rows s) r; let made := twinFiles bytes (sideAt bytes rule made (rule.weights rows)) (fun e => ⟨_, rule.hand rows e⟩) r
    (made.run h).map (·.2) = own.run h ∧ fixed h own = (fixed h made).bind fun y => .done y.2 := by
  have moves {setup base g} {t : Bound setup base g} (no : g = false) {W w s} (hand : t.Hand (W, w, s)) (W' s') : hand.rows = (Keyed.Tree.moved no hand W' s').rows ∧ hand.tables = (Keyed.Tree.moved no hand W' s').tables := ⟨rfl, rfl⟩
  have k := twins_files bytes (side := sideAt bytes rule made (rule.weights rows)) (hand := fun e => ⟨_, rule.hand rows e⟩) (x := rule.secrets rows s) (Ring.rulesAt (ringSeal bytes made) (rule.rules rows s))
    (fun e => ⟨_, (rule.rules rows s).hand e⟩) (fun e => ⟨rfl, moves (T.alone.1 e).1 (rule.hand rows e) _ _⟩) r h fun i => cast (by computes) (sameSides bytes rule made rows s i (r i) h)
  exact cast (by computes) k
set_option maxHeartbeats 800000 in
theorem begun (w s h ν kit) : let staff := (T.site kit).provider.toStaff; let out r := ((honest bytes rule made w s kit).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
    (outsetAt bytes rule made w s kit ν).run h = (((Kits.serving bytes.kits rule.kits kit (made kit)).sample.bind fun own => .done (Grove.written (G := T.toGrove) kit ν own)).run h).map fun r => ((out r).1, (out r).2, [], none, r, []) := by
  intro staff out
  let own := Final.Beside.secrets s.1 w kit
  exact cast (by computes) (Keyed.Tree.At.outset ((((rule.kits.routines w s kit).tagged.best.named (names bytes made kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own (Grove.written (G := T.toGrove) kit ν) h)
set_option maxHeartbeats 800000 in
/-- **The start** is the releases, the names, root and twins. -/
theorem startsAt : Keyed.Kits.Root.Starts ((providers bytes rule).at made) (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) (moreAt bytes rule made) := fun rows s h => by
  let w := rule.weights rows
  have k ν := Star.each_map (h := h) (h' := h) (g := (outsetAt bytes rule made w s · ν)) _ (begun bytes rule made w s h ν)
  refine (congrArg (PMF.map _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (Ride.run_bind ..)))).trans (.trans ?_ (congrArg (PMF.bind · _) (Ride.run_bind ..)).symm)
  rw [PMF.bind_bind, PMF.map_bind, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ν => (congrArg (fun p => PMF.map _ (PMF.bind p _)) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (k ν)))).trans ?_)
  rw [PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  rw [Function.comp_apply]
  refine (congrArg (PMF.map _) (Keyed.Tree.Proof.after ..)).trans ?_
  refine (congrArg (PMF.map _) (Ride.run_bind ..)).trans ?_
  refine (congrArg (fun p => PMF.map _ (PMF.bind p _)) (Eq.trans (by computes) (bothFiles bytes rule made rows s r h).1.symm)).trans ?_
  refine (congrArg (PMF.map _) (PMF.bind_map ..)).trans ?_
  refine (PMF.map_bind ..).trans ?_
  refine congrArg (PMF.bind _) (funext fun y => (PMF.pure_map ..).trans (congrArg PMF.pure ?_))
  have a := funext fun kit => (Keyed.Beside.namedReleased rule.kits kit (names bytes made kit) w s (r kit) h).1
  have b := funext fun kit => (Keyed.Beside.namedReleased rule.kits kit (names bytes made kit) w s (r kit) h).2
  exact Prod.ext (cast (by computes) a) (Prod.ext (funext fun kit => named bytes rule made w s r h kit) (Prod.ext rfl (Prod.ext (cast (by computes) b) rfl)))
/-- **The coins** open the root and the safeguards' digests. -/
theorem opensAt : Keyed.Kits.Root.Opens ((providers bytes rule).at made) := fun rows s _ h => by
  refine ⟨fun _ m => ?_, fun _ => (Kits.coins bytes.kits rule.kits _ _ _ s _ _).2⟩
  obtain ⟨z, u, rfl⟩ := Ride.mem_map_run m
  have posted (K : Star.Stock) y d h : ((K.release y d).evaluate h).1.1 = ((K.part.salted.release [] ((K.committer y d.1).salted d.2)).evaluate h).commitment := by simp only [Star.Stock.release, evaluate_bind, evaluate_pure]
  exact (congrArg (·.1) (Keyed.Root.strap_root u T.root)).trans ((posted ..).trans ((opens (T.ring.circle.tie T.maker).bound (Keyed.Root.rootIsTwin T.toGrove) (makerSeal bytes) (bytes.at T.maker) ⟨_, rule.hand rows _⟩ (z.1 T.root :)).choose_spec h rows.1 (rule.rows rows _).symm))
set_option maxHeartbeats 800000 in
theorem begunFixed : Keyed.Kits.Root.Begun ((providers bytes rule).at made) (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) (moreAt bytes rule made) := fun rows s h => by
  let w := rule.weights rows
  let out kit r := ((honest bytes rule made w s kit).release (T.site kit).provider.toStaff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  refine ⟨fun r => (default, fun kit => out kit (r kit)), ?_, fun r kit => ⟨(Keyed.Beside.namedReleased rule.kits kit (names bytes made kit) w s (r kit) h).1.symm, (Keyed.Beside.namedReleased rule.kits kit (names bytes made kit) w s (r kit) h).2.symm, (named bytes rule made w s r h kit).symm⟩⟩
  have k ν kit : fixed h (outsetAt bytes rule made w s kit ν) = (fixed h ((Kits.serving bytes.kits rule.kits kit (made kit)).sample.bind fun own => .done (Grove.written (G := T.toGrove) kit ν own))).bind fun r => .done ((out kit r).1, (out kit r).2, [], none, r, []) := by
    let staff := (T.site kit).provider.toStaff; let own := Final.Beside.secrets s.1 w kit
    exact cast (by computes) (Keyed.Tree.At.outsetFixed ((((rule.kits.routines w s kit).tagged.best.named (names bytes made kit)).node staff.links staff.someTagged own (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget) own (Grove.written (G := T.toGrove) kit ν) h)
  refine (fixed_bind ..).trans ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans ((Ride.assoc ..).trans (.trans (congrArg _ (funext fun ν => ?_)) ((congrArg (RandomizedOracleAlgorithm.bind · _) (fixed_bind ..)).trans (Ride.assoc ..)).symm)))
  refine (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_bind ..).trans (congrArg (RandomizedOracleAlgorithm.bind · _) ((fixed_each ..).trans ((congrArg _ (funext (k ν))).trans (each_then ..)))))).trans ?_
  refine (Ride.assoc ..).trans ((Ride.assoc ..).trans (congrArg₂ _ (fixed_each ..).symm (funext fun r => ?_)))
  exact (fixed_bind ..).trans ((congrArg (RandomizedOracleAlgorithm.bind · _) (Eq.trans (by computes) (bothFiles bytes rule made rows s r h).2)).trans (Ride.assoc ..))
abbrev node (w : T.beside.Weights) (s : Keyed.Beside.Safeguards T.beside) (kit : Fin (T.last + 1)) : Star.Node ℕ := let staff := (T.site kit).provider.toStaff
  (((rule.kits.routines w s kit).tagged.best.named (names bytes made kit)).node staff.links staff.someTagged (Final.Beside.secrets s.1 w kit) (2 ^ 26) (T.site kit).budget).parts.node (T.site kit).budget
set_option maxHeartbeats 800000 in
theorem ownStart (w s kit) {h ν} (d : ν ∈ (T.ring.draw.run h).support) : let own := Final.Beside.secrets s.1 w kit; ∀ y : Commitment × List ProofFiles × ((node bytes rule made w s kit).service own).State,
    y ∈ ((Compiler.Kits.outset (node bytes rule made w s kit) own (Grove.written (G := T.toGrove) kit ν)).run h).support → y ∈ (((node bytes rule made w s kit).service own).start.run h).support := by
  intro own y m
  obtain ⟨r, u, v⟩ := Ride.mem_bind m
  have k := Troupe.written_drawn (C := (rule.kits.routines w s kit).tagged.best.named (names bytes made kit)) (trees := 2 ^ 26) h (ν ∘ T.master kit) r
    (Pair.passes_named _ _ (Final.Rooms.Proof.steady (T.site kit).provider.toStaff).1.1.one.base.1.passes) (by norm_num) (fun | false => Keyed.Tree.Proof.drawn (J := T.ring) d kit false | true => Keyed.Tree.Proof.drawn (J := T.ring) d kit true) u
  rw [← Final.Beside.outset_own]; exact into_bind (cast (by computes) k) v
set_option maxHeartbeats 800000 in
theorem begunAt (formed : T.ring.Formed) (fine : Ring.Fine (ringSeal bytes made)) (rows s h ν) (d : ν ∈ (T.ring.draw.run h).support) : let w := rule.weights rows; let own := Final.Beside.secrets s.1 w
    ∀ y : ∀ kit, Commitment × List ProofFiles × ((node bytes rule made w s kit).service (own kit)).State, (∀ kit, y kit ∈ ((Compiler.Kits.outset (node bytes rule made w s kit) (own kit) (Grove.written (G := T.toGrove) kit ν)).run h).support) →
      let guard kit := ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment
      ∀ kit, y kit ∈ (((node bytes rule made w s kit).service (own kit)).start.run h).support ∧ guard kit = guard (T.keeper (T.guardOf kit)) := by
  intro w own y m
  let files : T.ring.circle.Files := (fun _ => default, fun _ => [])
  let S : Service T.ring.taggedFace := (Compiler.Kits.together (I := Ride.Linked Unit ℕ) (M := fun i => Option (T.ring.Tagged i)) T.ring.draw (fun i => (node bytes rule made w s i).service (own i))
    fun i drawn => Compiler.Kits.outset (node bytes rule made w s i) (own i) (Grove.written (G := T.toGrove) i drawn)).also fun _ => .done files
  have all : S.Begins h fun _ published => Final.Ring.OneId (J := T.ring) published := cast (by computes) (Ring.oneId (J := T.ring) (ringSeal bytes made) formed fine (rule.rules rows s) (fun _ => .done files) h)
  obtain ⟨id, one⟩ := all _
    (into_bind (into_bind d (into_bind (Compiler.Kits.into_each m) ((PMF.mem_support_pure_iff ..).2 rfl))) (into_bind ((PMF.mem_support_pure_iff ..).2 rfl) ((PMF.mem_support_pure_iff ..).2 rfl)))
  have guard kit : ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment = id (T.master kit true) := by
    have := (one kit).2; dsimp only at this
    generalize (y kit).2.1 = l at this ⊢
    cases l; · cases this
    exact (List.cons.inj this).1
  have same kit : T.master (T.keeper (T.guardOf kit)) true = T.master kit true := by
    have := T.owns (T.master kit true); rwa [T.owned, (T.alike kit true).1] at this
  exact fun kit => ⟨ownStart bytes rule made _ s kit d _ (m kit), (guard kit).trans (.trans (congrArg id (same kit).symm) (guard _).symm)⟩
theorem begins (formed : T.ring.Formed) (fine : Ring.Fine (ringSeal bytes made)) : Keyed.Kits.Root.Begins ((providers bytes rule).at made) (T.site · |>.budget) T.ring.draw (outsetAt bytes rule made) := fun rows s h ν d => cast (by computes) (begunAt bytes rule made formed fine rows s h ν d)
end Root
end KL.Picked
