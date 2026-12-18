-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceKitsInOrder.lean: statements 4 and 5 for several sets on common masters where first programs are tried, as KL/FinalOnceInOrder: long bf16 with short sets beside it, in one view. -/
import KL.FinalOnceKits
import KL.FinalOnceInOrder
noncomputable section
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Beside}
/-- Any room of any set may be asked. -/
def tryLimits [Lifetime] (J : Beside) : Limits J.interface.Mode := { J.limits with admits asked := (J.sets asked.1).tryLimits.admits asked.2 }
/-- Each set proves a batch where it is asked. -/
def WhereAsked (J : Beside) : Prop := ∀ kit, (J.site kit).provider = (J.site kit).provider.toStaff.asAsked
/-- A first room is asked. -/
def AtFirst (J : Beside) (asked : J.interface.Mode) : Prop := ∃ places ∈ asked.2, (J.site asked.1).provider.first places.1
namespace Routines
variable {x : J.Secrets} (routines : Routines x)
def Keeps (asked : J.interface.Mode) : List ClientRequest → Prop := (routines asked.1).Keeps asked.2
def test (asked : J.interface.Mode) : List ClientRequest → DeterministicOracleAlgorithm Bool := (routines asked.1).test asked.2
end Routines
namespace Proof
variable {X P : Type} {first : RandomizedOracleAlgorithm X} {bytes : X → J.Seal} {z : X → J.Stamps} {kept : X → J.interface.Published → P} {tables : J.Tables} {x : J.Secrets}
abbrev Reaches [Lifetime] (tables : J.Tables) (x : J.Secrets) (admits : J.interface.Mode → List ClientRequest → Prop) : Prop := ∀ m l, admits m l →
  (inner tables x).admits (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (⟨(route x m l).1, (J.member _).standsFor (route x m l).2⟩ : J.interface.Mode) = m
theorem reaches [Lifetime] (asked : J.WhereAsked) {routines : Routines x} (fit : routines.Fit) : Reaches (adopting routines fit) x fun m => (Rooms.Once.Proof.fitting (routines m.1)).admits m.2
  | ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | ⟨i, some u⟩, l, y => by
    have a : (J.site i).provider.pick (x i).1 (x i).2 u l = u := by rw [asked i]; rfl
    have b : (J.site i).provider.standsFor u = u := by rw [asked i]; rfl
    have e : route x ⟨i, some u⟩ l = ⟨i, some u⟩ := congrArg (Sigma.mk i) (congrArg some a)
    rw [e]; exact ⟨(Rooms.Once.Proof.reaches (routines i) (some u) l y).1, congrArg (Sigma.mk i) (congrArg some b)⟩
variable (formed : J.Formed)
include formed
set_option maxHeartbeats 1600000 in
theorem foundReaching [Lifetime] (k : Tied tables x) {admits} (reach : Reaches tables x admits) : HoldsInEveryRun (keyingBehind first bytes z kept x (taggedBesideUnder tables · x)) { J.limits with admits } fun h view =>
    (∃ y ∈ (first.run h).support, ∃ published, view.published = kept y published ∧ OneId published ∧ ∀ i, let S := staff tables i; ∃ v : ServiceView (turnsAt (J.Tagged i)),
      ((SearchesFind h → (S.tagged.best.named (namesTagged (bytes y) i)).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x i) (J.site i).budget h v) ∧ KL.Keyed.Lies v) ∧
      (∀ s ∈ v.batches, ∀ m ∈ s.1, Sealing.Tagged ((J.sets i).indexingUnder ((bytes y).1 i)) (J.sets i).named h m) ∧
      (ServiceView.only (I := keyedTurns Unit) { asRun view with published } i).onRequests (Cards.Rooms.scores S.troupe S.firstClass (x i).1).tag = ((stampingAt (bytes y) (z y) i).withLinks _).view h v) ∧
    ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1 := by
  have added := Recast.holdsBehind (R := fun y => stamping (bytes y) (z y)) (same := fun _ => stampingBack ..) (kept := kept) (first := first) (limits := taggedLimits tables x (2 ^ 64)) (admits := (inner tables x).admits) (fun y => keepsStamped formed tables x _ _ _) (fun _ => rfl)
    (G := fun y h m => ∀ u ∈ m.2, Sealing.Tagged ((J.sets m.1).indexingUnder ((bytes y).1 m.1)) (J.sets m.1).named h u)
    (by
      rintro y h c p ⟨i, _ | m⟩ _ ⟨⟩
      simp only [stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
      exact congrArg (fun k => (((J.sets i).indexingUnder ((bytes y).1 i)).at k m).tag) (stampedStart ..)) fun y => besideFound formed k (bytes y)
  have := Routing.holds (I := J.showing P) (route := route x) (admits := admits) (back := fun m => ⟨m.1, (J.member _).standsFor m.2⟩) reach
    (HoldsInEveryRun.onRequests (I := J.showing P) (change := (scores x).tag) added fun _ _ => id)
  refine fun run h view seen => (this run h view seen).imp_left ?_
  rintro ⟨y, m, u, ⟨⟨shows, ids⟩, tags⟩, v⟩
  let w := (stamping (bytes y) (z y)).view h u
  refine ⟨y, m, w.published, congrArg (·.published) v, ?_, fun i => ⟨u.only i, shows i, fun s m => ?_, ?_⟩⟩
  · obtain ⟨id, e⟩ := ids
    refine ⟨id, fun i => ⟨(e i).1, Eq.trans ?_ (e i).2⟩⟩
    refine List.map_map.trans (List.map_congr_left fun f _ => ?_)
    dsimp only [Function.comp]; unfold newly; split <;> rfl
  · obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
    split at c <;> cases c
    obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n
  have e : ServiceView.onRequests (I := J.keyedInterfaceAsRun) (scores x).tag { asRun view with published := w.published } = w := congrArg (fun a : ServiceView (J.showing P) => ({ a with published := w.published } : ServiceView J.keyedInterfaceAsRun)) v
  have k := Recast.only_view (I := Ride.Linked Unit ℕ) (T := fun kit => Option (J.Tagged kit)) (R := fun kit => (stampingAt (bytes y) (z y) kit).withLinks _) (part := keyedPart) (stampingPart (bytes y) (z y)) h u i
  exact (ServiceView.only_onRequests (I := keyedTurns Unit) (scores x).tag _ i).trans ((congrArg (ServiceView.only · i) e).trans k)
set_option maxHeartbeats 1600000 in
theorem servesReaching [Lifetime] (k : Tied tables x) {admits} (reach : Reaches tables x admits) {W S : X → Fin (J.last + 1) → Type} {modes : ∀ y i, Modes ((J.sets i).Places × Tag) (W y i) (S y i) ℕ} {Y : ∀ y i, Outer (modes y i)}
    (bridge : ∀ h, ∀ y ∈ (first.run h).support, ∀ i, (Y y i).Bridges ((J.sets i).sealingUnder ((bytes y).1 i)) (z y i) h) : HoldsInEveryRun (keyingBehind first bytes z kept x (taggedBesideUnder tables · x)) { J.limits with admits } fun h view =>
    (∃ y ∈ (first.run h).support, ∃ published, view.published = kept y published ∧ OneId published ∧ (SearchesFind h → ∀ i, let S := staff tables i
      (Y y i).Serves (S.troupe.relation (x i).1) (S.troupe.right (x i)) (fun m => (S.troupe.room m.1).slots) h (J.site i).budget ((S.tagged.best.named (namesTagged (bytes y) i)).Opens S.someTagged (x i) h)
        ((ServiceView.only (I := keyedTurns Unit) { asRun view with published } i).onRequests (Cards.Rooms.scores S.troupe S.firstClass (x i).1).tag))) ∧
    ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1 := fun run h view seen => (foundReaching formed k reach run h view seen).imp_left fun ⟨y, m, published, a, b, c⟩ => ⟨y, m, published, a, b, fun finds i => by
  obtain ⟨v, ⟨shows, lies⟩, tags, e⟩ := c i
  intro S; erw [e]
  have k := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank (namesTagged (bytes y) i)) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank (namesTagged (bytes y) i)) (x := x i)
    (relation := S.troupe.relation (x i).1) (right := S.troupe.right (x i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder ((bytes y).1 i) S _ _) (Rooms.Keyed.Proof.honestAll ((bytes y).1 i) (formed i) _) (fun _ => ⟨rfl, rfl, rfl⟩) tags (shows finds)
  exact Outer.serves (bridge h y m i) (shows finds).choose_spec.2.2.1 lies k⟩
omit formed in
set_option maxHeartbeats 800000 in
theorem onceReaching [Lifetime] (formed : J.FormedOnce) (k : Tied tables x) {admits} (reach : Reaches tables x admits) : HoldsInEveryRun (onceKeying x (taggedBesideUnder tables · x)) { J.limits with admits } fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  have all := servesReaching (bytes := stamped J.own) (z := J.ownStamps) (kept := fun _ => id) (Y := fun _ i => (J.sets i).outer) (formedOfOnce formed) k reach (bridgedOwn formed)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨y, -, _, rfl, a, b⟩, c⟩ := all run _ view seen
  exact ⟨⟨fun i => ((J.site i).provider.taking (tables i)).asRunBy (fun _ _ o => opensOwn (Rooms.Proof.opens_under (staff tables i) _ o)) (b finds i), a⟩, c⟩
omit formed in
set_option maxHeartbeats 800000 in
theorem sealedReaching [Lifetime] (formed : J.FormedOnce) {sealer} (k : Tied tables x) {admits} (reach : Reaches tables x admits) : HoldsInEveryRun (sealedOnceKeying x sealer (taggedBesideUnder tables · x)) { J.limits with admits } fun h view => SearchesFind h → ∀ hash, endRule.on hash = h →
    UnderTheSeal (sealer.underRule endRule) (OnceServedUnder x) hash view := by
  have all := servesReaching (first := makingAfter sealer) (bytes := fun y => stamped y.1 y.2) (z := stampsUnder) (kept := fun y p => (p, y.1)) (Y := fun y i => (J.sets i).outerUnder (y.1.1 i)) (formedOfOnce formed) k reach (bridgedAfter formed)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨y, m, p, e, a, b⟩, c⟩ := all run _ view seen
  obtain ⟨_, ⟨_, _⟩, _, _, _, _⟩ := view; cases e
  exact ⟨run_underRule .. ▸ (made m).1, ⟨fun i => ((J.site i).provider.taking (tables i)).asRunBy (fun _ _ o => (Rooms.opens_stamped _ _ _ _ _ _).1 (Rooms.Proof.opens_under (staff tables i) _ o)) (b finds i), a⟩, c⟩
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
set_option maxHeartbeats 800000 in
theorem triesBehind [Lifetime] {n} (few : first.QueryBound n) (le : n ≤ (J.last + 2) * 2 ^ 42) (adds : ∀ y i, (stampingAt (bytes y) (z y) i).Asks (2 ^ 54) (5 * 2 ^ 47 + 4)) (room : J.HasRoom) (s : J.StandIn) {others : J.Others} {x : J.Secrets}
    (asked : (J.runBy others).WhereAsked) (routines : Routines (J := J.runBy others) x) (fit : routines.Fit) {Served : Hash → ServiceView (naming (J.showing P)) → Prop} (blind : ∀ hash view log, Served hash view → Served hash { view with queryLog := log })
    (found : ∀ t admits, Tied (J := J.runBy others) t x → Reaches t x admits → HoldsInEveryRun (keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder t · x)) { J.limits with admits } fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view) :
    let S := keyingBehind (J := J.runBy others) first bytes z kept x routines.besideTagged
    let Serves service error := HoldsInEveryRun (I := trying (naming (J.showing P))) service (triedLimits J.tryLimits) (fun hash view => DropsOnly (I := naming (J.showing P)) (J.runBy others).AtFirst view ∧ Served hash (whatLeft view)) ∧
      ZeroKnowledgeBy (triedSimulator (simulatorBehind first bytes z kept s.tables s.secrets)) service (triedLeak routines.Keeps (leak (J := J.runBy others) x)) (triedLimits J.tryLimits) error
    (∀ attempt, Tries S attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries S (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) := by
  intro S
  let K := J.runBy others; let t := adopting routines fit; have kits := fewKits room; have tied := tiedAdopting routines fit; have reach := reaches asked fit
  let L : Limits J.interface.Mode := { J.limits with admits m := (Rooms.Once.Proof.fitting (routines m.1)).admits m.2 }
  have e : S = keyingBehind (J := K) first bytes z kept x (taggedBesideUnder t · x) := congrArg (keyingBehind (J := K) first bytes z kept x) (funext fun b => sameTagged routines b fit)
  have zk : ZeroKnowledgeBy (simulatorBehind first bytes z kept s.tables s.secrets) S (leak (J := K) x) L (J.errorBehind n) := by
    let graded : Limits J.interface.Mode := { inner (J := K) t x with admits m l := (inner (J := K) t x).admits m (l.map ((scores (J := K) x).tag m)) }
    rw [e, leak_eq t]
    exact Routing.hides (I := J.showing _) (route := route (J := K) x) (back := fun m => ⟨m.1, (K.member _).standsFor m.2⟩) (limits := graded) (admits := L.admits) reach
      (Grading.zeroKnowledge (I := J.showing _) (scores (J := K) x) (limits := inner (J := K) t x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) (addedBehind formed few (by omega) adds room s tied))
  have asks : S.AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := e ▸ asksBehind (J := K) formed few (by omega) adds (roomBy room others) t x
  exact Tried.serve (I := naming (J.showing P)) (limits := L) (may := K.AtFirst) (fun m => Rooms.Once.Proof.kept_fits (routines m.1) m.2) (fun m l _ n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim) (e ▸ found t _ tied reach) blind zk (onceSmall room le) asks
    (fun even => inFull_tries fun h m l a => Rooms.Once.Proof.tests (routines m.1) (even _) h m.2 l a) (fun m => Rooms.Once.Proof.test_asks (routines m.1) m.2) (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 72) (b := 2 ^ 54 + 2 ^ 50 + 2 ^ 48) (by omega) (by omega))
end Proof
variable (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets} (asked : (J.runBy others).WhereAsked) (routines : Routines (J := J.runBy others) x) (fit : routines.Fit)
omit formed room standIn asked fit in
theorem inFull_isATry [Lifetime] (even : ∀ kit, (routines kit).Even) : Tries routines.onceUnruled (inFull _ routines.test) J.tryLimits.admits routines.Keeps := inFull_tries fun h m l a => Rooms.Once.Proof.tests (routines m.1) (even _) h m.2 l a
omit formed room asked routines fit in
/-- **Not empty**: at a stand-in's secrets there are such providers and even routines, and all rooms keep all that they admit. -/
theorem someRoutinesKeep [Lifetime] : ∃ others : J.Others, (J.runBy others).WhereAsked ∧ ∃ routines : Routines (J := J.runBy others) standIn.secrets, routines.Fit ∧ (∀ kit, (routines kit).Even) ∧
    ∀ asked requests, J.tryLimits.admits asked requests → routines.Keeps asked requests := by
  let T := staff standIn.tables; let others : J.Others := fun kit => ⟨(T kit).asAsked, rfl, rfl⟩; let x := standIn.secrets
  let routines : Routines (J := J.runBy others) x := fun kit => ⟨(T kit).tables, ((T kit).meets.at _).less nofun, (T kit).troupe.best.tables⟩
  have k kit places requests (a : ((J.sets kit).setup places.1).Admitted places.2 (requests.map (withClass 0))) string : (routines kit).MeetsAt string places requests :=
    (Rooms.Proof.fitted (T kit) places (x kit) _ (standIn.quiet kit _) (Final.Proof.classes _ _ requests (fun _ => 0) _ a)).met string
  exact ⟨others, fun _ => rfl, routines, fun kit => ⟨fun _ _ _ => .inl rfl, standIn.tied kit⟩, fun _ _ _ _ _ _ a _ => k _ _ _ a _, fun | ⟨_, some _⟩, _, a, _, rfl, _ => k _ _ _ a⟩
include formed room asked fit
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun in
/-- **4 and 5 for several sets with first programs in the service's order**, as Rooms.Once.triesServe, whose limits hold; the bit of a try shows to the clients of all sets. The error is that of onceRoutinesServe. -/
theorem onceTriesServe [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := trying J.keyedInterface) service (triedLimits J.tryLimits) (fun hash view => DropsOnly (I := J.keyedInterface) (J.runBy others).AtFirst view ∧ OnceServed (J := J.runBy others) x hash (whatLeft view)) ∧
      ZeroKnowledgeBy (triedSimulator (onceSimulator standIn.secrets standIn.tables)) service (triedLeak routines.Keeps (leak (J := J.runBy others) x)) (triedLimits J.tryLimits) error
    (∀ attempt, Tries routines.onceUnruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.onceUnruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  have c := Proof.cheapOwn formed
  Proof.triesBehind (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped J.own y) (c.2 y)) room standIn asked routines fit (fun _ _ _ => id) fun _ _ k => Proof.onceReaching (J := J.runBy others) formed k
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun in
/-- **The same for sealed files**, whatever makes their bytes within 2^32 queries. -/
theorem onceTriesServeSealedFiles [Lifetime] (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) : let I := J.keyedInterface.also J.Seal; let unruled := routines.sealedOnceUnruled sealer
    let Serves service error := HoldsInEveryRun (I := trying I) service (triedLimits J.tryLimits) (fun hash view => DropsOnly (I := I) (J.runBy others).AtFirst view ∧ UnderTheSeal (sealer.underRule endRule) (OnceServedUnder (J := J.runBy others) x) hash (whatLeft view)) ∧
      ZeroKnowledgeBy (triedSimulator (sealedOnceSimulator standIn.secrets sealer standIn.tables)) service (triedLeak routines.Keeps (leak (J := J.runBy others) x)) (triedLimits J.tryLimits) error
    (∀ attempt, Tries unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries unruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  have c := Proof.cheapAfter formed few
  Proof.triesBehind (Proof.formedOfOnce formed) c.1 (by omega) (fun y => Proof.stampedAdds formed (stamped y.1 y.2) (c.2 y)) room standIn asked routines fit (fun _ _ _ => id) fun _ _ k => Proof.sealedReaching (J := J.runBy others) formed k
end KL.Final.Beside
