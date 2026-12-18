-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceInOrder.lean: statements 4 and 5 for rooms under all keys where first programs are tried, as the service runs them. A turn names room and places, or a renewal. A first room's try is kept or dropped for the whole batch, any batch may be named as lost, and the view shows which;
what comes next, the total room on this copy or on a renewed one, is the environment's to name, in any order. A dropped try doesn't count against the copy. Time isn't in the view. -/
import KL.FinalOnceRooms
import KL.Tries
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.Tried.serve {I : Interface} {A B : Type} {S : Service I} {X : ServiceSimulator I A B} {limits : Limits I.Mode} {admits keeps may leak e e' price a b c test} {P : Hash → ServiceView I → Prop} {Even : Prop} (fits : ∀ m l, admits m l → keeps m l → limits.admits m l)
    (only : ∀ m l, admits m l → ¬keeps m l → may m) (found : HoldsInEveryRun S limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P hash view) (blind : ∀ hash view log, P hash view → P hash { view with queryLog := log })
    (zk : ZeroKnowledgeBy X S leak limits e) (small : e + 1 / 2 ^ 250 ≤ e') (asks : S.AsksAtMost a b 0) (full : Even → Tries S (inFull S test) admits keeps) (few : ∀ m l, (test m l).asExperimentStep.QueryBound c)
    (cheap : KeyPlan.price (limits.queries + a + limits.batches * (b + c)) limits.batches ≤ price) :
    let Serves (service : Service (trying I)) error := HoldsInEveryRun service (triedLimits { limits with admits }) (fun hash view => DropsOnly may view ∧ P hash (whatLeft view)) ∧ ZeroKnowledgeBy (triedSimulator X) service (triedLeak keeps leak) (triedLimits { limits with admits }) error
    (∀ attempt, Tries S attempt admits keeps → Serves ((byTries S attempt).underRule endRule) e') ∧ (Even → ∀ keys, Serves (Service.underRule endRule <| Final.fromKeys (some keys) <| byTries S (inFull S test)) (e' + price)) := by
  have holds attempt (tries : Tries S attempt admits keeps) : HoldsInEveryRun (byTries S attempt) (triedLimits { limits with admits }) fun h view => SearchesFind h → DropsOnly may view ∧ ∀ hash, endRule.on hash = h → P hash (whatLeft view) :=
    fun run h v m f => (Tried.holds tries fits found only run h v m).imp_right fun y => y f
  have ruled {s : Service (trying I)} (k : HoldsInEveryRun s (triedLimits { limits with admits }) fun h view => SearchesFind h → DropsOnly may view ∧ ∀ hash, endRule.on hash = h → P hash (whatLeft view)) :
      HoldsInEveryRun (s.underRule endRule) (triedLimits { limits with admits }) fun hash view => DropsOnly may view ∧ P hash (whatLeft view) :=
    fun run h v m => (Compiler.Proof.underRule_of_found k (fun _ _ _ y => ⟨y.1, fun _ e => blind _ _ _ (y.2 _ e)⟩) run h v m).imp_right (· h rfl)
  exact ⟨fun _ tries => ⟨ruled (holds _ tries), ((Tried.hides tries fits zk).underRule endRule_rare).mono' small⟩, fun even keys => ⟨ruled ((derivedViewsAreViews _ _).2 _ (holds _ (full even))), fun run =>
    (((derivedDrawsHide _ _ (inFull_asks asks few) (keys.costs _ _ _)).2 _ _ _ (Tried.hides (full even) fits zk)).underRule endRule_rare run).imp_left (·.trans ((add_right_comm ..).trans_le (add_le_add small cheap)))⟩⟩
namespace KL.Final.Rooms
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {kinds : ℕ → Bool} {rooms : Rooms kinds}
/-- Any room may be asked, first or total, with requests that it admits. -/
def tryLimits [Lifetime] (rooms : Rooms kinds) : Limits (Option rooms.Places) := limitsFor fun places requests => (rooms.setup places.1).Admitted places.2 (requests.map (withClass 0))
namespace Routine
variable {staff : rooms.Staff} {safeguard weights} (routine : Routine staff safeguard weights)
/-- At this string the routine's own tables meet the rules of the room's program, on the requests with their scores. -/
def MeetsAt (string : List Bytes) (places : rooms.Places) (requests : List ClientRequest) : Prop := let C := routine.troupe; let x : C.Secrets := (weights, safeguard)
  (C.crew string x).Met (C.W.load string x) places (requests.map fun member => withClass ((staff.score weights places.1 member).getD 0) member)
/-- **What is kept**: renewals, batches in total rooms, and those for which a first room's tables meet its rules. -/
def Keeps (asked : Option rooms.Places) (requests : List ClientRequest) : Prop := ∀ places ∈ asked, staff.first places.1 → ∀ string, routine.MeetsAt string places requests
/-- Whether a first room refuses doesn't follow the string. -/
def Even : Prop := ∀ places requests string other, staff.first places.1 → (rooms.setup places.1).Admitted places.2 (requests.map (withClass 0)) → routine.MeetsAt string places requests → routine.MeetsAt other places requests
/-- The prover's own test, at the string that the hash function gives. -/
def test (asked : Option rooms.Places) (requests : List ClientRequest) : DeterministicOracleAlgorithm Bool :=
  (drawString (rooms.setup 0).kernel.index.pieces).bind fun string => .done (∀ places ∈ asked, staff.first places.1 → routine.MeetsAt string places requests)
/-- The service that proves each batch where it is asked, below the end rule. -/
abbrev asAsked (budget : LinkBudget) : Service rooms.keyedInterface := staff.asAsked.onceRenewing routine budget
end Routine
namespace Once
open Final.Keyed.Proof Rooms.Proof Rooms.Keyed.Proof
variable (formed : rooms.FormedOnce) {staff : rooms.Staff} {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights} (routine : Routine staff s w)
namespace Proof
def fitting [Lifetime] : Limits (Option rooms.Places) := limitsFor fun places requests => routine.troupe.Fits (w, s) places (requests.map fun member => withClass ((staff.score w places.1 member).getD 0) member)
theorem reaches [Lifetime] : let labels := Cards.Rooms.scores staff.troupe staff.firstClass w; ∀ m l, (fitting routine).admits m l → let picked := staff.asAsked.route s w m l
    (Limits.withLinks ⟨(adopting routine).troupe.Fits (w, s), 0, 0, 0⟩).admits picked (l.map (labels.tag picked)) ∧ picked.map staff.asAsked.standsFor = m := fun
  | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | some m, l, y => by
    have := fits_adopting routine (w, s); erw [if_pos rfl] at this
    exact ⟨(congrArg ((adopting routine).troupe.Fits (w, s) m <| l.map ·) (tag_eq _ w _ m.2)).mpr ((congrFun₂ this ..).mpr y), rfl⟩
theorem kept_fits [Lifetime] : ∀ m l, rooms.tryLimits.admits m l → routine.Keeps m l → (fitting routine).admits m l
  | none, _, y, _ => y
  | some m, l, y, k => by
    by_cases f : staff.first m.1; · exact ⟨fun string => routine.fill string m (w, s) _, k m rfl f⟩
    have := fits_adopting routine (w, s); erw [if_pos rfl] at this
    exact (congrFun₂ this ..).mp (Rooms.Proof.fits (adopting routine) w s m l ⟨f, y⟩)
theorem tests [Lifetime] (even : routine.Even) (h m l) (a : rooms.tryLimits.admits m l) : (routine.test m l).evaluate h = true ↔ routine.Keeps m l := by
  rw [Routine.test, show ∀ x f, DeterministicOracleAlgorithm.evaluate h (.bind x f) = DeterministicOracleAlgorithm.evaluate (α := Bool) h (f (x.evaluate h)) from fun _ _ => evaluate_bind ..]
  exact decide_eq_true_iff.trans ⟨fun k p e f _ => by cases e; exact even _ _ _ _ f a (k _ rfl f), fun k p e f => k p e f _⟩
theorem test_asks (m l) : (routine.test m l).asExperimentStep.QueryBound (2 ^ 48) := Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (Ride.qb_mono _ (Ride.qb_mapM (q := 1) (fun _ => Ride.qb_hash _) _) (by
  obtain ⟨c, calls, -⟩ := Final.Proof.checked (rooms.setup 0).accepted; have := (rooms.setup 0).kernel.index.length_pieces
  replace calls : (rooms.setup 0).kernel.asks + 2 * (rooms.setup 0).kernel.index.counts.sum ≤ 2 ^ 48 := (show (rooms.setup 0).kernel.calls ≤ _ from calls)
  show _ ≤ 2 ^ 48; omega))
include formed
theorem servesFitting [Lifetime] : HoldsInEveryRun (routine.asAsked budget) (fitting routine) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → staff.asAsked.OnceServed budget s w hash view := by
  let labels := Cards.Rooms.scores staff.troupe staff.firstClass w; let T := adopting routine
  let inner : Limits (Option rooms.Places) := Limits.withLinks ⟨T.troupe.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
  have k := Routing.holds (I := keyedTurns rooms.Places) (limits := { inner with admits m l := inner.admits m (l.map (labels.tag m)) }) (reaches routine)
    (HoldsInEveryRun.onRequests (change := labels.tag) (added (step := rooms.stamping) (Y := fun _ => rooms.outer) formed.1 (fun _ => id) (bridged formed) T budget (w, s) Lifetime.turns (2 ^ 64) (2 ^ 64)) fun _ _ => id)
  simp only [Routine.asAsked, Provider.onceRenewing, Provider.renewingBehind, adoptedUnder]
  rintro run _ view seen finds hash rfl
  refine (k run _ view seen).imp_left fun y => ?_
  obtain ⟨z, -, v, y, e⟩ := y finds
  have e' : v = _ := e.symm
  subst e'; exact asRunOwn (made := z) _ (staff.asAsked.asRunBy (fun _ _ => opens_under staff _) y)
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hidesFitting [Lifetime] (renews : staff.Renews budget) (standIn : rooms.Staff) (same : standIn.plans = staff.plans) : ZeroKnowledgeBy (standIn.onceSimulator budget) (routine.asAsked budget) (staff.asAsked.leak s w) (fitting routine)
    (linkBound budget.links Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 42) (2 ^ 51)) := by
  let labels := Cards.Rooms.scores staff.troupe staff.firstClass w; let T := adopting routine; let step := rooms.stamping
  let inner : Limits (Option rooms.Places) := Limits.withLinks ⟨T.troupe.Fits (w, s), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
  have k := Sealed.hides (first := step.run) (cheap formed).1 fun z => acrossUnder (step.bytes z) formed.1 T standIn same renews Lifetime.turns (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) (2 ^ 64) (w, s) (2 ^ 42)
  have a := Outer.hidesLinked (named := rooms.named) (kept := fun _ => id) (a := T.troupe.Fits (w, s)) (told := T.troupe.best.tells (w, s)) (adds (step := step) formed.1 (cheap formed).2)
    (fun m _ l y => (fits formed.1 T _ m.1 m.2 _ l).2 y) (fun m _ l => Troupe.tells_tagged (C := T.troupe) _ m.1 m.2 _ l) k
  have b := Routing.hides (I := keyedTurns rooms.Places) (limits := { inner with admits m l := inner.admits m (l.map (labels.tag m)) }) (reaches routine)
    (Grading.zeroKnowledge (I := keyedTurns rooms.Places) labels (limits := inner) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) a)
  simp only [Routine.asAsked, Provider.onceRenewing, Provider.renewingBehind, adoptedUnder]; rw [← leak_eq]
  exact b
end Proof
omit formed in
/-- **The try in full is such a try**: prove the batch, test the tables at the string, keep or drop. -/
theorem inFull_isATry [Lifetime] (even : routine.Even) (budget) : Tries (routine.asAsked budget) (inFull _ routine.test) rooms.tryLimits.admits routine.Keeps := inFull_tries (Proof.tests routine even)
omit formed in
/-- **Not empty**: at some secrets a routine is even, and all rooms keep all that they admit. -/
theorem someRoutineKeeps [Lifetime] (staff : rooms.Staff) : ∃ weights safeguard, ∃ routine : Routine staff safeguard weights, routine.Even ∧ ∀ asked requests, rooms.tryLimits.admits asked requests → routine.Keeps asked requests := by
  obtain ⟨x, all⟩ := somewhere staff
  let routine : Routine staff x.2 x.1 := ⟨staff.tables, (staff.meets.at _).less nofun, staff.troupe.best.tables⟩
  have k places requests (a : (rooms.setup places.1).Admitted places.2 (requests.map (withClass 0))) string : routine.MeetsAt string places requests := (all places _ (Final.Proof.classes _ _ requests (fun _ => 0) _ a)).met string
  exact ⟨_, _, routine, fun _ _ _ _ _ a _ => k _ _ a _, fun _ _ a p e _ => by cases e; exact k _ _ a⟩
include formed
/-- **4 and 5 with first programs in the service's order.** For any way to try that keeps or drops as Keeps says: only first rooms drop a batch that isn't lost, all that left is served, and clients and verifier learn which tries were kept and the leak of these.
This bit shows to all who see the turns, follows weights, safeguard and all texts of the batch, and a client can steer it. That a total room then serves a dropped batch is the environment's move. No program checks Even, or that the prover's try is such a try.
The simulator is that of any staff on the same plans, run on the kept tries. With PRF keys, for the try in full. -/
theorem triesServe [Lifetime] (other : rooms.Staff) (same : other.plans = staff.plans) (renews : staff.Renews budget) :
    let Serves service error := HoldsInEveryRun service (triedLimits rooms.tryLimits) (fun hash view => DropsOnly (fun asked : Option rooms.Places => ∃ places ∈ asked, staff.first places.1) view ∧ staff.asAsked.OnceServed budget s w hash (whatLeft view)) ∧
      ZeroKnowledgeBy (triedSimulator (other.onceSimulator budget)) service (triedLeak routine.Keeps (staff.asAsked.leak s w)) (triedLimits rooms.tryLimits) error
    let error := Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)
    (∀ attempt, Tries (routine.asAsked budget) attempt rooms.tryLimits.admits routine.Keeps → Serves ((byTries _ attempt).underRule endRule) error) ∧
    (routine.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries (routine.asAsked budget) (inFull _ routine.test)) (error + Lifetime.square / 2 ^ 195)) := by
  exact Tried.serve (limits := Proof.fitting routine) (Proof.kept_fits routine) (fun m l _ n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim) (Proof.servesFitting formed routine) (fun _ _ _ => id) (Proof.hidesFitting formed routine renews other same)
    (Final.Keyed.Proof.smallLinked renews.2.1 le_rfl (by omega) (.inr rfl)) (Proof.asks formed staff.asAsked routine) (inFull_isATry routine · budget) (Proof.test_asks routine) (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 54) (b := 2 ^ 55 + 2 ^ 48) (by omega) (by omega))
end Once
end KL.Final.Rooms
