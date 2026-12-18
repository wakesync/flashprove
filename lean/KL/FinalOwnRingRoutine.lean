-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOwnRingRoutine.lean: statements 4 and 5 for kits under roots, where kits, twins and bonds fill their tables by rules of their own. -/
import KL.FinalOwnRing
import KL.FinalOwnCircle
import KL.FinalOwnRoomsRoutine
import KL.GlueBoundServe
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
abbrev pinned {M X R} (P : Star.Parts M X R ℕ) (x : X) : Star.Parts M X R ℕ := let h := P.honest; let l := P.later
  { P with honest := { h with committers m _ := h.committers m x, strategy m _ := h.strategy m x, blank := x }, later := { l with provers m _ := l.provers m x, strategy m _ := l.strategy m x }, told _ _ := default }
theorem Troupe.pinned_adopt {p I} [Big p] (C : Troupe p I) (x blank blank' : C.Secrets) (L) (first : C.Mode) (trees budget) (W W₀ : Spun.Witnesses C.S) (t) : @Eq (Star.Parts C.Mode C.Secrets (C.S.Both C.H × Salts) ℕ)
    (pinned ((C.taking W t C.verdict).best.node L first blank trees budget).parts x) (pinned ((C.taking (W.adopt W₀ x) t C.verdict).best.node L first blank' trees budget).parts x) :=
  let A (z : C.Acts) : Star.Parts C.Mode C.Secrets (C.S.Both C.H × Salts) ℕ := ⟨C.dressedTypes, _, _, _, C.firstAt, C.acting x first trees z, C.actingLater x L first trees z, fun _ _ => default⟩
  have k W t (blank : C.Secrets) : @Eq (Star.Parts C.Mode C.Secrets (C.S.Both C.H × Salts) ℕ) (pinned ((C.taking W t C.verdict).node L first blank trees budget).parts x) (A ((C.taking W t C.verdict).acts x L first trees)) := rfl
  (k W (C.taking W t C.verdict).best.tables blank).trans ((congrArg A (C.acts_adopt x L first trees W W₀ t C.verdict).symm).trans (k _ (C.taking (W.adopt W₀ x) t C.verdict).best.tables blank').symm)
theorem Troupe.pinned_blank {p I} [Big p] (C : Troupe p I) (x a b L first trees budget) : pinned (C.node L first a trees budget).parts x = pinned (C.node L first b trees budget).parts x := rfl
theorem adopt_index {p} [Big p] {S : Spun p} (W W₀ : S.Witnesses) (x s) : (W.adopt W₀ x).index s x = W.index s x := congrArg (·.index s x) (show (if x = x then W else W₀) = W from if_pos rfl)
namespace Final
theorem Joined.pairBy {setup} {P : Footing setup} {g} (t : Joined P g) {R x y} (k : t.Matches x y) (z : t.bound.Hands) (f : R → _) : ∃ D : Ridden p128 Bool R, ∀ b, D.only b = bif b then (t.bound.wide.only z).via f else t.fixed k f :=
  ⟨(t.bound.wide.pull (bif · then z else ⟨_, (t.under (t.secret k).1).hand x⟩)).via f, fun | true => rfl | false => by rw [cond_false, Joined.fixed, Joined.free_eq]; rfl⟩
theorem Bound.only_eq {setup base g} (t : Bound setup base g) {W W' x} (z : t.Hand (W, x)) (index) : t.wide.only ⟨_, z⟩ = t.wide.only ⟨(W', x), { z with index }⟩ := by cases g <;> rfl
theorem Member.passesBy {M : Member} {T g g' s' b' x} (t : Bound M.base M.plans g) (t' : Bound s' b' g') (same : g = g' ∧ t.told = t'.told) (z : t.Hand ((M.footing T).tables, x)) {z' : t'.Hands} (rows : z.rows = z'.2.rows) (hash blank some) :
    let h := endRule.on hash; let A := M.node T; let B := t.wide.bond some; ∀ r ∈ (A.honest.sample.run h).support, ∀ (d : _ × Salts) (u : _ × Salts), d.2.Full 32 → u.2.Full 40 →
    let both := (Ride.released A.honest x r).evaluate h; let a := (A.sides x r).evaluate h; let b := ((t'.wide.stock blank).release z' d).evaluate h
    t.wide.Passes h (Star.filed g both.1.commitment (Ride.shownBy both) b.1 ((B.make (⟨_, z⟩, r.1, Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d.1) u a.1 (B.order b.2 a.2)).evaluate h)) := by
  obtain ⟨rfl, told⟩ := same
  intro h A B r m d u v w
  obtain ⟨⟨a, b, -⟩, e⟩ := M.first T x h
  exact t.passesOn (M.footing T).passes (M.footing T).meets.totals (x := ⟨_, z⟩) ((M.footing T).meets.totals.owes _) t' (congrArg (·.1) told) (congrArg (·.2) told) rows hash blank some (A := A) r d u ⟨(e r m).1, v, w⟩ a b (e r m).2
namespace Ring
variable {J : Ring} (x : J.circle.Secrets)
section
variable (provers : ∀ i, Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ) (held : ∀ e, (J.circle.tie e).bound.Hands)
def filesOn := (J.circle.wheel.star provers (J.circle.tie · |>.bound.wide) held).files (J.circle.wheel.hands _ _ _ x.own held)
def besides (more : (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files) : Service J.circle.interfaceAsRun := let node i := (provers i).node (J.site i).budget
  (Kits.together (I := Ride.Linked Unit ℕ) J.draw (fun i => ((node i).service (x.own i)).grading { Member.classes with label := (J.site i).member.score (x.own i) })
    fun i drawn => Kits.outset (node i) (x.own i) ((J.site i).provider.troupe.written J.size (drawn ∘ J.master i))).also fun state => more fun i => (state.1 i).2.2.1
/-- As asRun, with these provers for the kits, and these rows and tables for twins and bonds. -/
def asRunOn : Service J.circle.interfaceAsRun := besides x provers (filesOn x provers held)
end
/-- **Rules of one's own**: for each kit a routine that meets the rules at its secrets alone, fits its picks and is tied; for each twin or bond any tables that meet its rules. -/
structure Rules where
  routine : ∀ i, Rooms.Routine (J.site i).provider.toStaff (x.own i).2 (x.own i).1
  picks : ∀ i, (J.site i).provider.PicksBy (routine i)
  tied : ∀ i, let other guard := (J.owner (J.master i guard)).1
    (x.own i).1.1 = (x.own (other false)).1.1 ∧ ∀ string, ((routine i).tables.load string (x.own i)).2.1 = ((routine (other true)).tables.load string (x.own _)).2.1
  hand : ∀ e, (J.circle.tie e).bound.Hand ((routine (J.ties.memberOf e)).tables, x.own _)
  rows : ∀ e, (hand e).rows = x.rows (J.ties.rootOf e)
variable {x}
namespace Rules
variable (rules : Rules x)
def asRun : Service J.circle.interfaceAsRun := asRunOn x (fun i => let P := (J.site i).provider; ((rules.routine i).troupe.best.node P.links P.somePlaces (x.own i) (2 ^ 26) (J.site i).budget).parts) fun e => ⟨_, rules.hand e⟩
def unruled : Service J.circle.interface := routed (Circle.route x) rules.asRun
/-- **The service** under these rules. -/
def service : Service J.circle.interface := rules.unruled.underRule endRule
end Rules
/-- The service that first draws its rules. With keys all draws are hashed. -/
def drawnBy {count} (rules : Fin (count + 1) → Rules x) (keys : Option (KeyPlan J.circle.interface.Call)) : Service J.circle.interface := Service.underRule endRule <| fromKeys keys <| drawnService fun c => (rules c).unruled
namespace Proof
open _root_.KL.Final.Joined
variable (J) in
abbrev provers (i) : Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ := (J.site i).member.parts (J.tables i)
variable (x) in
structure Hands where
  hand : ∀ e, (J.circle.tie e).bound.Hand (((J.circle.member _).footing (J.tables (J.ties.memberOf e))).tables, x.own _)
  rows : ∀ e, (hand e).rows = x.rows (J.ties.rootOf e)
abbrev Hands.held (hands : Hands x) (e) : (J.circle.tie e).bound.Hands := ⟨_, hands.hand e⟩
theorem Hands.same (hands : Hands x) (e) : (hands.hand e).rows = (hands.hand (J.ties.maker (J.ties.rootOf e))).rows := by rw [hands.rows, hands.rows, J.ties.makes]
def strapped (P : ∀ i, Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) : Service J.circle.interfaceAsRun :=
  besides x P (strapFiles (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf J.ties.maker (fun e => (J.ties.tie e).cut) (fun e => (E e).via Prod.fst) fun i => ((P i).node (J.site i).budget).sides (x.own i))
theorem strapped_eq (P held) : asRunOn x P held = strapped (x := x) (fun i => pinned (P i) (x.own i)) fun e => (J.circle.tie e).bound.wide.only (held e) := rfl
theorem strapped_pin (P E) : strapped (x := x) P E = strapped (x := x) (fun i => pinned (P i) (x.own i)) E := rfl
theorem strapped_own : asRun x = strapped (x := x) (provers J) fun e => (J.circle.tie e).free.only ((J.circle.tie e).secret (x.tied e)) := rfl
def adopting (rules : Rules x) (kit) : (J.site kit).member.Tables := ⟨((Rooms.Proof.adopting (rules.routine kit)).tables, (rules.routine kit).fill), (Rooms.Proof.adopting (rules.routine kit)).meets, fun w s i l h => by
  have := Rooms.Proof.fits_adopting (rules.routine kit) (w, s); by_cases e : (w, s) = ((x.own kit).1, (x.own kit).2) <;> [erw [if_pos e] at this; erw [if_neg e] at this]
  · cases e; exact (rules.picks kit i l h).imp_right (congrFun₂ this ..).mpr
  · exact ((J.site kit).provider.picks w s i l h).2.imp_right (congrFun₂ this ..).mpr⟩
set_option maxHeartbeats 800000 in
theorem adopted (rules : Rules x) : ∃ tables, let y : (J.taking tables).circle.Secrets := x.taking tables; Tied y ∧ ∃ hands : Hands y, rules.asRun = asRunOn y (provers _) hands.held := by
  let T := adopting rules
  have e j s : (T j).1.1.load s (x.own j) = (rules.routine j).tables.load s (x.own j) := (Spun.adopt_load ..).trans (by erw [if_pos rfl])
  have index j s : (rules.routine j).tables.index s (x.own j) = (T j).1.1.index s (x.own j) := Eq.symm (adopt_index ..)
  let held e : (J.circle.tie e).bound.Hand ((T (J.ties.memberOf e)).1.1, x.own _) := { rules.hand e with index g s z u := ((rules.hand e).index g s z u).trans (index ..) }
  refine ⟨T, fun i => ⟨(rules.tied i).1, fun s => show ((T i).1.1.load s (x.own i)).2.1 = ((T _).1.1.load s (x.own _)).2.1 by rw [e, e]; exact (rules.tied i).2 s⟩, ⟨held, rules.rows⟩, Eq.trans (b := asRunOn x (fun i => (J.site i).member.parts (T i)) fun e => ⟨_, held e⟩) ?_ rfl⟩
  rw [Rules.asRun, strapped_eq, strapped_eq]
  exact congrArg₂ strapped (funext fun i => let P := (J.site i).provider; P.troupe.pinned_adopt (x.own i) (x.own i) (P.taking (T i)).blank P.links P.somePlaces (2 ^ 26) (J.site i).budget (rules.routine i).tables P.tables (rules.routine i).fill)
    (funext fun e => Bound.only_eq ..)
set_option maxHeartbeats 800000 in
theorem foundOn [Lifetime] (hands : Hands x) (renews : J.circle.Renews) (k : Tied x) : ∃ fits : ∀ i, Option (J.site i).member.Places → _ → Prop, (∀ i m l, let M := (J.site i).member; M.admits m l → fits i (M.route (x.own i) m l) l ∧ M.standsFor (M.route (x.own i) m l) = m) ∧
    HoldsInEveryRun (asRunOn x (provers J) hands.held) (.all fits Lifetime.turns (2 ^ 64) (2 ^ 64)) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
      ((∀ i, (J.site i).member.Served (x.own i) hash (ServiceView.only (I := Ride.Linked Unit ℕ) view.without i)) ∧ J.circle.BondsPass hash view.published) ∧ OneId view.published := by
  choose fits keeps each using fun i => (J.site i).member.found (renews i) (J.tables i) (x.own i)
  have begins h μ (d : μ ∈ (J.draw.run h).support) (y : ∀ i, _) (m : ∀ i, y i ∈ ((outset x i μ).run h).support) : (∀ i, y i ∈ (((J.site i).member.unruled (J.tables i) (x.own i)).start.run h).support) ∧ OneId (J := J) (fun i => ((y i).1, (y i).2.1), default) := by
    rw [← masters fun i : Fin J.n => ((J.site i).provider.taking (J.tables i)).blank] at d
    exact Fleet.begins _ ready (tied k) h μ d y m
  have := holds_also (more := fun state => filesOn x (provers J) hands.held fun i => (state.1 i).2.2.1) (Q := fun h _ y => ∀ hash, endRule.on hash = h → J.circle.BondsPass hash y)
    (Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.site i).member.Places) (s := fun i => (J.site i).member.unruled (J.tables i) (x.own i)) (draw := J.draw) (Q := fun y => OneId (y, default)) (a := outset x)
      (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.site i).member.Places) each) begins) (by
      rintro _ a m hash rfl e
      refine (Star.begins_pass (J.circle.wheel.hands (provers J) (J.circle.tie · |>.bound.wide) hands.held x.own hands.held) J.ties.guard (Q := fun e => (J.circle.tie e).bound.wide.Passes (endRule.on hash)) (fun i => ((J.circle.member i).first _ (x.own i) hash).1.2.2.1) (fun _ _ => trivial) _
        (fun e => Member.passesBy _ _ (J.ties.same e) (hands.hand e) (hands.same e) hash _ (hands.held e, fun _ _ => 0, fun _ _ => 0)) a ?_ e).imp fun _ => And.imp_right fun y other has same =>
        (J.circle.tie e).takes (by rw [Joined.ridden_eq]; exact y) other (((J.circle.member _).first (J.tables _) (x.own _) hash).1.2.2.2 other has _ _ same)
      obtain ⟨_, u, v⟩ := Ride.mem_bind m; obtain ⟨μ, d, u'⟩ := Ride.mem_bind u; obtain ⟨y, u₀, rfl⟩ := Ride.mem_map_run u'
      exact into_bind (into_bind (Kits.into_each (begins _ μ d y (Star.mem_each u₀)).1) ((PMF.mem_support_pure_iff ..).2 rfl)) v)
  exact ⟨fits, keeps, fun run h view seen finds hash e => have := this run h view seen; ⟨⟨fun i => this.1.1 i finds hash e, this.2 hash e⟩, this.1.2⟩⟩
theorem foundBy [Lifetime] (hands : Hands x) (renews : J.circle.Renews) (k : Tied x) : HoldsInEveryRun (routed (I := J.circle.interfaceAsRun) (Circle.route x) (asRunOn x (provers J) hands.held)) J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served x hash view := by
  obtain ⟨fits, keeps, each⟩ := foundOn hands renews k
  have := Routing.holds (I := J.circle.interfaceAsRun) (route := Circle.route x) (admits := J.circle.limits.admits) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (fun m l a => (keeps m.1 m.2 l a).imp_right (congrArg (Sigma.mk m.1))) each
  exact fun run h view seen finds hash e => have ⟨a, b⟩ := this run h view seen; ⟨⟨(a finds hash e).1, b⟩, (a finds hash e).2⟩
set_option maxHeartbeats 800000 in
theorem asRunOn_eq (x standIn : J.circle.Secrets) (held) : asRunOn x (provers J) held = Service.grading (I := J.circle.interfaceAsRun) (Compiler.Joint.service (sites x standIn) (filesOn x (provers J) held) x.own) (labels x) := by
  have k {I X} (s : Service I) (l : Labels I.Mode (Option ℕ)) (m : s.State → RandomizedOracleAlgorithm X) : (s.grading l).also m = (s.also m).grading (I := I.also X) l := rfl
  refine Eq.trans ?_ (k ((J.fleet.sites standIn.own).service x.own) (labels x) _)
  unfold asRunOn besides; rw [← masters standIn.own]; rfl
set_option maxHeartbeats 800000 in
theorem filesFew (hands : Hands x) {standIn : J.circle.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) (r) : (filesOn x (provers J) hands.held r).QueryBound (2 ^ 60) := by
  obtain ⟨-, node, m, -⟩ := alone x room quiet
  let C := J.circle; let U := C.wheel.star (provers J) (C.tie · |>.bound.wide) hands.held; let z := C.wheel.hands (provers J) (C.tie · |>.bound.wide) hands.held x.own hands.held
  let S := Compiler.Joint.onSites (sites x standIn) U C.memberOf
  have most := room.roots.few
  rw [show filesOn x (provers J) hands.held = S.files ⟨x.own, z.y, z.data⟩ from rfl]
  exact QueryBound.mono' _ (show J.n * (2 ^ 53 + 2 ^ 48) + (J.ties.m * (2 ^ 53 + 2 ^ 48 + 2) + J.ties.k * (2 * (2 ^ 53 + 2 ^ 48) + 7)) ≤ _ by omega)
    (Star.files_few (S := S) (fun i => FewAlg.queryBound ((node i).choose_spec.choose_spec.some.turn.2 _ _).1.2) (fun j => ⟨_, _, ⟨Ridden.stockGood (C.tie (C.maker j)).bound.each _⟩⟩)
      fun e _ _ _ _ => Ridden.few_made (C.tie e).bound.each ((C.tie e).bound.facts.2.2.2.1.trans (Nat.le_add_right ..)) (hands.held e, fun _ _ => 0, fun _ _ => 0) _ _ _ _)
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 1600000 in
theorem acrossBy [Lifetime] (hands : Hands x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) (q) (le : q ≤ Lifetime.turns * 2 ^ 56) : let T := sites x (moved other standIn)
    Star.Below (I := J.circle.interfaceAsRun) (Compiler.Joint.service T (filesOn x (provers _) hands.held) x.own).world (Star.Program.world (I := J.circle.interfaceAsRun) (program standIn) (leakOfAll fun i => (T.node i).tells (x.own i)))
      (.all (fun i => (T.node i).takes) Lifetime.turns q (2 ^ 64)) (J.copies * Lifetime.turns / 2 ^ (if q ≤ 2 ^ 64 then 156 else 154) + Lifetime.turns / 2 ^ 157) := by
  let K := J.runBy other; let P i := (J.site i).provider.taking (J.tables i); let C := J.circle
  let B := J.fleet.duo (fun i => (K.fleet.C i).W) (fun i => (K.fleet.C i).tables) (fun i => (K.fleet.C i).verdict) x.own standIn.own
  choose places shows wide some fit using room.roots.members
  obtain ⟨idle, -, m, -⟩ := alone standIn room quiet
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  replace size i : ∀ c, ((J.fleet.C i).S.plansOf (J.fleet.C i).H c).size ≤ J.size := fun | false => (le_max_left ..).trans (size i) | true => (le_max_right ..).trans (size i)
  let E (b : Bool) e : Ridden p128 Unit ((J.fleet.C (C.memberOf e)).S.Both (J.fleet.C _).H × Salts) := bif b then ((K.circle.tie e).bound.wide.only (hands.held e)).via Prod.fst else (C.tie e).fixed (standIn.tied e) Prod.fst
  have front e : (E false e).front = C.guard e := (freeFacts (C.tie e)).1
  have opens e : (E false e).H.opens = (C.tie e).places := (freeFacts (C.tie e)).2.2.2.2.2.1
  exact Fleet.Bands.ringed (B := B) (y := fun _ => true) (admits := fun i => ((K.site i).provider.taking (K.tables i)).troupe.Fits (x.own i)) K.fleet.first standIn.own
    (Fleet.duo_ready (F := J.fleet) (first := K.fleet.first) (ready (J := J)) (ready (J := K))) (tied (J := K) k) (tied k') size (fun j => (room.tails j).trans_eq (congrArg Stamp.reach (Beside.Proof.stamp ..)).symm)
    (fun i => by rintro _ m l (⟨rfl, a⟩ | ⟨rfl, rfl⟩); exacts [a.met, idle i m]) (fun i r c => show effort (((P i).troupe.best.room r).online c) ≤ _ from le_trans (by cases c <;> omega) (Rooms.Proof.work (P i) r))
    (fun i => ⟨(room.renews i).1.2.2, (room.renews i).2⟩) (fun | i, false => room.spares i false | i, true => room.spares i true) wide (fun _ => rfl) ⟨⟨room.roots.few.1, room.few⟩, m, room.roots.few.2⟩
    C.memberOf C.rootOf C.maker (fun e => (C.tie e).cut) some (E := E) (fun e => (C.tie e).pairBy (standIn.tied e) (hands.held e) Prod.fst)
    (fun e => ⟨_, _, by
      rw [front]
      exact fun | true => ⟨((K.circle.tie e).bound.each (hands.held e)).imp fun _ u => u.via _ fun _ _ _ _ _ => id, fun d _ => (K.circle.tie e).bound.carried (K.circle.tie _).bound (C.same e).2 _ _ (hands.same e) d⟩ | false => strap (C.tie e) _ (C.same e).2 _ _ (congrArg standIn.rows (C.makes _).symm) _ _ fun _ _ _ _ => id⟩)
    (fun e => ⟨⟨(freeFacts (C.tie e)).2.1, (freeFacts (C.tie e)).2.2.1⟩, fun u => ⟨fun c => shapes _ _ (C.same e).2 ((C.tie e).blank, u.2.1) c, apart (standIn := standIn) room.roots e⟩⟩)
    (fun j => by simp only [opens]; exact (room.roots.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm) (fun i g => le_of_eq_of_le (Finset.sum_congr (Finset.ext fun e => by simp only [Finset.mem_filter, front]; rfl) fun e _ => opens e) (fit i g)) q le
set_option maxHeartbeats 800000 in
theorem hidesBy [Lifetime] (hands : Hands x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) (k : Tied x) : let s := routed (I := (J.runBy other).circle.interfaceAsRun) (Circle.route x) (asRunOn x (provers _) hands.held); s.AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 ∧
    ZeroKnowledgeBy (I := J.circle.interface) (simulator standIn) s (Circle.leak x :) J.circle.limits (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  let b := moved other standIn; let K := J.runBy other
  obtain ⟨-, node, -, -⟩ := alone x (standIn := b) (roomBy room) quiet
  have files := filesFew hands (standIn := b) (roomBy room) quiet
  let T := sites x b
  let inner : Limits K.circle.interface.Mode := .all (fun i => (T.node i).takes) Lifetime.turns (2 ^ 64) (2 ^ 64)
  have n : T.m ≤ 16 := room.roots.few.1
  dsimp only; rw [asRunOn_eq x b, leak_eq x b, simulator]
  exact ⟨Rooms.Proof.routed_asks (I := K.circle.interfaceAsRun) (Guarded.asks_change (Compiler.Joint.service_asks (S := T) files fun i => let ⟨_, _, g⟩ := node i; ⟨_, _, _, _, _, g⟩) _) (by omega) le_rfl,
    Routing.hides (I := K.circle.interfaceAsRun) (route := Circle.route x) (back := fun m => ⟨m.1, (K.site _).member.standsFor m.2⟩) (limits := { inner with admits m l := inner.admits m (l.map ((labels x).tag m)) }) (admits := K.circle.limits.admits) (keeps x b)
      (Grading.zeroKnowledge (I := K.circle.interfaceAsRun) (labels x) (limits := inner) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) (Compiler.Joint.remembers (node := T.node) (acrossBy hands room quiet k' k _ (by have := Lifetime.least; omega))))⟩
theorem ruledBy [Lifetime] (rules : Rules x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) :
    (HoldsInEveryRun (I := J.circle.interface) rules.unruled J.circle.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served x hash view) ∧ rules.unruled.AsksAtMost (2 ^ 61) (2 ^ 53 + 2 ^ 48) 0 ∧
    ZeroKnowledgeBy (I := J.circle.interface) (simulator standIn) rules.unruled (Circle.leak x :) J.circle.limits (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  obtain ⟨T, k, hands, e⟩ := adopted rules
  rw [Rules.unruled, e]
  exact ⟨foundBy hands (fun i => (room.renews i).1) k, hidesBy (other := { other with tables := T }) (x := x.taking T) hands room quiet k' k⟩
end Proof
theorem Proof.ownRules (tied : Tied x) : ∃ rules : Rules x, rules.asRun = asRun x := by
  refine ⟨⟨fun i => ⟨(J.tables i).1.1, (Spun.Meets.at (J.tables i).2.1 _).less nofun, (J.tables i).1.2⟩, fun i => (J.tables i).2.2 _ _, tied, fun e => let t := J.circle.tie e; (t.under (t.secret (x.tied e)).1).hand (x.own _), fun _ => if_pos rfl⟩, ?_⟩
  rw [Rules.asRun, Proof.strapped_eq, Proof.strapped_own, Proof.strapped_pin (Proof.provers J)]
  exact congrArg₂ Proof.strapped (funext fun i => let P := (J.site i).provider.taking (J.tables i); P.troupe.best.pinned_blank (x.own i) (x.own i) P.blank P.links P.somePlaces (2 ^ 26) (J.site i).budget) (funext fun e => by rw [Joined.free_eq]; rfl)
/-- Tied tables with the ring's rules for the rows are such rules. -/
theorem tables_areRules (tied : Tied x) : ∃ rules : Rules x, rules.service = service x := (Proof.ownRules tied).imp fun _ => congrArg fun s => (routed (I := J.circle.interfaceAsRun) (Circle.route x) s).underRule endRule
variable (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets}
include room quiet stands
/-- **4 and 5 under rules of one's own**, fixed or drawn, by one simulator for all providers on these plans; also where clients show their files later. -/
theorem rulesServe [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.circle.interface) service J.circle.limits (Served x :) ∧ ZeroKnowledgeBy (simulator standIn) service (Circle.leak x :) J.circle.limits error ∧
      ZeroKnowledgeLater (opening standIn).simulator service (picked x :) (verdictsIn x :) (scoreIn x :) J.circle.limits (error + 1 / 2 ^ 192)
    (∀ rules : Rules x, Serves rules.service J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (drawnBy rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have k rules := Proof.ruledBy (x := x) rules room quiet stands
  have later {s e} (u : ZeroKnowledgeBy (simulator standIn) s (Circle.leak x :) J.circle.limits e) := And.intro u (Later.later (Afterwards.rooted _) u (Afterwards.toldRing x) ⟨le_rfl, le_rfl⟩)
  exact ⟨fun rules => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (k rules).1 (fun _ _ _ => id) run h view seen h rfl, later fun run => ((k rules).2.2.underRule endRule_rare run).imp_left (·.trans Proof.ruled)⟩,
    fun _ rules keys => ⟨keyed_holds (I := J.circle.interface) keys (fun _ _ _ => id) fun c => (k (rules c)).1, later (undrawn (keyed_hides (I := J.circle.interface) (e := J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) keys (fun c => (k (rules c)).2) Proof.ruled
      (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 61) (b := (2 ^ 53 + 2 ^ 48)) (by omega) (by omega))))⟩⟩
end Ring
end Final
end KL
