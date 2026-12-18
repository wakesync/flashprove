-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceKits.lean: kits behind a first step that names their bytes and what the one-time indexes add. After KL/FinalKeyedKitsSealed. -/
import KL.FinalKeyedKitsSealed
import KL.PathsOuterRecast
import KL.AfterWide
import KL.KeyedRooms
noncomputable section
open FlashProve FlashProve.Compiler VerifiableInference in
theorem KL.Troupe.lies {p I} [Big p] (C : Troupe p I) (L first blank trees budget x limits) : HoldsInEveryRun ((C.node L first blank trees budget).service x) limits (fun _ => KL.Keyed.Lies) ∧
    HoldsInEveryRun (((C.node L first blank trees budget).parts.node budget).service x) limits fun _ => KL.Keyed.Lies :=
  have k := KL.Keyed.lies (honest := C.dressed first blank (fun _ => True) trees) (later := C.later L first blank (fun _ => True) trees) (x := x)
    ⟨fun _ _ _ _ _ _ => ⟨Spun.on_files rfl rfl rfl, fun _ _ => Spun.on_files rfl rfl rfl⟩, rfl, fun _ _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩ budget limits
  ⟨k, k⟩
namespace KL.Final.Beside
open KL.Klv KL.Bridge KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {J : Beside}
variable (J) in
abbrev Stamps : Type := ∀ kit, Paths.Stamp (J.sets kit).Places
variable (J) in
abbrev taggedFace : Interface := (Ride.Linked Unit ℕ).all fun kit => Option (J.Tagged kit)
abbrev stampingAt (bytes : J.Seal) (z : J.Stamps) (kit) := ((J.sets kit).sealingUnder (bytes.1 kit)).stamped ((J.sets kit).indexingUnder (bytes.1 kit)) (J.sets kit).named ℕ (z kit)
/-- As addingUnder, with the openings in the first files and the packed seals. -/
def stamping (bytes : J.Seal) (z : J.Stamps) : type_of% J.adding := Recast.all (I := Ride.Linked Unit ℕ) (fun kit => (stampingAt bytes z kit).withLinks _) keyedPart
variable (J) in
abbrev showing (P : Type) : Interface := { J.keyedInterfaceAsRun with Published := P }
section
variable {X P : Type} (first : RandomizedOracleAlgorithm X) (bytes : X → J.Seal) (z : X → J.Stamps) (kept : X → J.interface.Published → P)
theorem stampingBack (y) (u : J.Stamps) : (stamping y u).back = fun m => ⟨m.1, m.2.map fun z => ((J.sets m.1).named z).1⟩ := rfl
def behind : Recast (J.taggedFace.also X) J.interface.Mode P J.keyedInterfaceAsRun.BatchFile := Recast.behind (fun y => stamping (bytes y) (z y)) _ keyedPart (fun _ => stampingBack ..) kept
/-- The first step, then provers under its bytes, with all that the indexes add, routed and graded. -/
def keyingBehind (x : J.Secrets) (provers : J.Seal → Service J.taggedFace) : Service (naming (J.showing P)) := routed (I := J.showing P) (route x)
  (Service.grading (I := J.showing P) (Service.recast (behind bytes z kept) (.after first fun y => provers (bytes y)) :) (scores x))
def belowBehind (tables : J.Tables) (x : J.Secrets) := ServiceSimulator.after (I := J.taggedFace) first fun y => ((taggedFleetUnder tables (bytes y)).sites x).simulatorFrom
def simulatorBehind (tables : J.Tables) (x : J.Secrets) : ServiceSimulator (naming (J.showing P)) (J.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  routedSimulator (I := J.showing P) (ServiceSimulator.grading (I := J.showing P) ((behind bytes z kept).simulator (belowBehind first bytes tables x)) Member.classes)
end
/-- The error after a first step of so many queries. -/
def errorBehind [Lifetime] (J : Beside) (asks : ℕ) : ℝ≥0∞ := J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * asks * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) + (1 / 2 ^ 249 + asks * (asks * (1 / 2 ^ 256)))
namespace Proof
variable {X P : Type} {first : RandomizedOracleAlgorithm X} {bytes : X → J.Seal} {z : X → J.Stamps} {kept : X → J.interface.Published → P} {tables : J.Tables} {x : J.Secrets} (formed : J.Formed)
theorem stampingPart (y : J.Seal) (u : J.Stamps) (i) : ((stampingAt y u i).withLinks (List ProofFiles)).part = keyedPart := funext fun | none | some (.inl _) | some (.inr _) => rfl
theorem stampedStart (y : J.Seal) (u : J.Stamps) (i h c p) : (((stampingAt y u i).start c p).evaluate h).1.2.2 = ((J.sets i).indexingUnder (y.1 i)).run.evaluate h := by
  simp only [Sealing.stamped, Sealing.recast, evaluate_bind, evaluate_pure]
include formed
theorem keepsStamped [Lifetime] (tables x y) (u : J.Stamps) (q k) : ∀ m l, (inner tables x).admits m l → (taggedLimits tables x q).admits ((stamping y u).mode k m) l
  | ⟨_, none⟩, _, y => y
  | ⟨i, some _⟩, _, y => (Keyed.Proof.fits (formed i) (staff tables i) ..).2 y
set_option maxHeartbeats 1600000 in
theorem besideFound [Lifetime] (k : Tied tables x) (bytes : J.Seal) : HoldsInEveryRun (I := J.taggedFace) (taggedBesideUnder tables bytes x) (taggedLimits tables x (2 ^ 64)) fun h u => (∀ i, let S := staff tables i; let v := ServiceView.only (I := Ride.Linked Unit ℕ) u i
    (SearchesFind h → (S.tagged.best.named (namesTagged bytes i)).Shows S.links S.someTagged S.blank (fun _ => True) (2 ^ 26) (x i) (J.site i).budget h v) ∧ KL.Keyed.Lies v) ∧ OneId u.published := by
  have found i : HoldsInEveryRun ((taggedProversUnder tables bytes i).service (x i)) (Limits.withLinks ⟨(staff tables i).tagged.Fits (x i), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) _ :=
    let N := namesTagged bytes i; let S := staff tables i; let C := S.tagged.best; have r := Keyed.Proof.steady (formed i) S
    (Troupe.Steady.servesFound (C := C.named N) S.someTagged S.blank (2 ^ 26) (V := fun _ => True) (r.1.named (C := C) N) (r.2.namedLink (C := C) N) (x i) (J.site i).budget ⟨S.tagged.Fits (x i), Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
      fun _ _ k => (congrFun₃ (Troupe.same_named (C := C) N).1 ..).mpr k.met).both ((C.named N).lies ..).2
  exact Kits.holds_after (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) (s := fun i => (taggedProversUnder tables bytes i).service (x i)) (draw := J.masters) (Q := OneId)
    (a := fun i drawn => Kits.outset (taggedProversUnder tables bytes i) (x i) (writtenUnder tables bytes i drawn))
    (holds_together (I := Ride.Linked Unit ℕ) (M := fun i => Option (J.Tagged i)) found) fun h μ d y m => by
      rw [← taggedMastersUnder tables bytes formed fun i : Fin (J.last + 1) => (staff tables i).blank] at d
      exact Fleet.begins _ ((taggedReady tables formed).named (framedTagged tables bytes)) (Fleet.Tied.named (F := taggedFleet tables) (tied k)) h μ d y m
set_option maxHeartbeats 1600000 in
/-- Each kit's part of a view is that of its provers, written anew. -/
theorem foundBehind [Lifetime] (k : Tied tables x) : HoldsInEveryRun (keyingBehind first bytes z kept x (taggedBesideUnder tables · x)) J.limits fun h view =>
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
  have := Routing.holds (I := J.showing P) (route := route x) (admits := J.limits.admits) (back := fun m => ⟨m.1, (J.member _).standsFor m.2⟩) keeps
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
/-- And passes the checks of any verifier to which those under the bytes lead. -/
theorem servesBehind [Lifetime] (k : Tied tables x) {W S : X → Fin (J.last + 1) → Type} {modes : ∀ y i, Modes ((J.sets i).Places × Tag) (W y i) (S y i) ℕ} {Y : ∀ y i, Outer (modes y i)}
    (bridge : ∀ h, ∀ y ∈ (first.run h).support, ∀ i, (Y y i).Bridges ((J.sets i).sealingUnder ((bytes y).1 i)) (z y i) h) : HoldsInEveryRun (keyingBehind first bytes z kept x (taggedBesideUnder tables · x)) J.limits fun h view =>
    (∃ y ∈ (first.run h).support, ∃ published, view.published = kept y published ∧ OneId published ∧ (SearchesFind h → ∀ i, let S := staff tables i
      (Y y i).Serves (S.troupe.relation (x i).1) (S.troupe.right (x i)) (fun m => (S.troupe.room m.1).slots) h (J.site i).budget ((S.tagged.best.named (namesTagged (bytes y) i)).Opens S.someTagged (x i) h)
        ((ServiceView.only (I := keyedTurns Unit) { asRun view with published } i).onRequests (Cards.Rooms.scores S.troupe S.firstClass (x i).1).tag))) ∧
    ∀ shown ∈ view.batches, ⟨shown.2.1.1.1, (J.member _).standsFor shown.2.1.1.2⟩ = shown.1 := fun run h view seen => (foundBehind formed k run h view seen).imp_left fun ⟨y, m, published, a, b, c⟩ => ⟨y, m, published, a, b, fun finds i => by
  obtain ⟨v, ⟨shows, lies⟩, tags, e⟩ := c i
  intro S; erw [e]
  have k := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank (namesTagged (bytes y) i)) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank (namesTagged (bytes y) i)) (x := x i)
    (relation := S.troupe.relation (x i).1) (right := S.troupe.right (x i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder ((bytes y).1 i) S _ _) (Rooms.Keyed.Proof.honestAll ((bytes y).1 i) (formed i) _) (fun _ => ⟨rfl, rfl, rfl⟩) tags (shows finds)
  exact Outer.serves (bridge h y m i) (shows finds).choose_spec.2.2.1 lies k⟩
variable {others : J.Others}
attribute [local irreducible] After.Wide in
set_option maxHeartbeats 1600000 in
theorem acrossWide [Lifetime] (bytes : J.Seal) (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) {q n} (fewer : q + n ≤ Lifetime.turns * 2 ^ 51) :
    After.Wide (I := (taggedFleet s.tables).face) n ((taggedFleetUnder s.tables bytes).sites s.secrets).simulatorFrom (taggedBesideUnder (J := J.runBy others) tables bytes x)
      (leakOfAll fun i => leakWithLinks ((staff tables i).tagged.best.tells (x i))) (taggedLimits (J := J.runBy others) tables x q) (J.copies * (9 * Lifetime.turns) / 2 ^ 160 + (J.copies * J.copies * n * 2 ^ 54 : ℕ) * (1 / 2 ^ 256)) := by
  let P i := staff s.tables i; let Q i := staff (J := J.runBy others) tables i; let F := taggedFleet s.tables
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have size i : _ ≤ J.size := Finset.le_sup (Finset.mem_univ i)
  have r : (F.taking (fun i => (Q i).tables) (fun i => (Q i).tagged.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).someTagged).Ready := taggedReady (J := J.runBy others) tables formed
  have t : (F.taking (fun i => (Q i).tables) (fun i => (Q i).tagged.best.tables) (fun i => (F.C i).verdict) fun i => (Q i).someTagged).Tied x := fun i => fun | false, _ => (k i).1 | true, s => (k i).2 s
  have a : ∀ i c, ((F.C i).S.plansOf (F.C i).H c).size ≤ F.size := fun | i, false => (le_max_left ..).trans (size i) | i, true => (le_max_right ..).trans (size i)
  have b j := (room.tails j).trans_eq (congrArg Stamp.reach (stamp _ (s.tables _) _)).symm
  have c i m l : ((Q i).tagged.Fits (x i) m l → (Q i).tagged.best.Met (x i) m l) ∧ (P i).tagged.best.Met (s.secrets i) m [] :=
    ⟨(·.met), ((Keyed.Proof.fits (formed i) (P i) ..).2 (Rooms.Proof.fitted (P i) ⟨m.1, m.2.1⟩ _ [] (s.quiet i _) (idle _))).met⟩
  have d i r c : effort ((((J.site i).provider.taking (s.tables i)).troupe.best.room r).online c) ≤ 2 ^ 53 := le_trans (by cases c <;> omega) (Rooms.Proof.work ((J.site i).provider.taking (s.tables i)) r)
  have f : ∀ i c, ∀ q ∈ ((F.C i).S.plansOf (F.C i).H c).viewOnce.answers, q.2.1 = given → q.1 = givenAns := fun | i, false => room.spares i false | i, true => room.spares i true
  rw [taggedSites (J := J.runBy others) tables bytes x formed]
  exact Fleet.namedWide (taggedReady s.tables formed) r fewer (framedTagged s.tables bytes) _ t (tied s.tied) a b c d (fun i => (room.renews i).imp_left (·.2.2)) f room.few
variable {n : ℕ} (few : first.QueryBound n) (small : n ≤ 2 ^ 66) (adds : ∀ y i, (stampingAt (bytes y) (z y) i).Asks (2 ^ 54) (5 * 2 ^ 47 + 4))
omit formed in
include adds in
theorem addsBehind (y) : (stamping (bytes y) (z y)).Asks ((J.last + 1) * 2 ^ 54) (5 * 2 ^ 47 + 4) := Recast.Asks.all (I := Ride.Linked Unit ℕ) fun i => (adds y i).withLinks _
include few small adds
attribute [local irreducible] ZeroKnowledgeBy After.Wide in
set_option maxHeartbeats 1600000 in
theorem addedBehind [Lifetime] (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) :
    ZeroKnowledgeBy (I := J.showing P) ((behind bytes z kept).simulator (belowBehind first bytes s.tables s.secrets)) (Service.recast (behind bytes z kept) (.after first fun y => taggedBesideUnder (J := J.runBy others) tables (bytes y) x) :)
      (leakOfAll fun i => (provers tables i).leak (x i)) (inner (J := J.runBy others) tables x) (J.errorBehind n) :=
  have := Lifetime.least; have := fewKits room
  Recast.hidesBehind (R := fun y => stamping (bytes y) (z y)) (same := fun _ => stampingBack ..) (limits := taggedLimits (J := J.runBy others) tables x (2 ^ 64)) (admits := (inner (J := J.runBy others) tables x).admits)
    (told := leakOfAll fun i => (provers tables i).leak (x i)) (fun y => keepsStamped (J := J.runBy others) formed tables x (bytes y) (z y) _) (fun | _, _, ⟨⟨_, none⟩, _⟩ => rfl | _, _, ⟨⟨_, some _⟩, _⟩ => rfl) (addsBehind adds)
    (After.Wide.hides few fun y => acrossWide formed (bytes y) room s k (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (J.last + 1) * 2 ^ 54) (by omega))
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 1600000 in
theorem hidesBehind [Lifetime] (room : J.HasRoom) (s : J.StandIn) {tables : (J.runBy others).Tables} (k : Tied tables x) :
    ZeroKnowledgeBy (simulatorBehind first bytes z kept s.tables s.secrets) (keyingBehind (J := J.runBy others) first bytes z kept x (taggedBesideUnder tables · x)) (leak (J := J.runBy others) x) J.limits (J.errorBehind n) := by
  let K := J.runBy others; let graded : Limits J.interface.Mode := { inner (J := K) tables x with admits m l := (inner (J := K) tables x).admits m (l.map ((scores (J := K) x).tag m)) }
  rw [leak_eq tables]
  exact Routing.hides (I := J.showing P) (route := route (J := K) x) (back := fun m => ⟨m.1, (K.member _).standsFor m.2⟩) (limits := graded) (admits := J.limits.admits) (keeps (J := K))
    (Grading.zeroKnowledge (I := J.showing P) (scores (J := K) x) (limits := inner (J := K) tables x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) (addedBehind formed few small adds room s k))
set_option maxHeartbeats 800000 in
theorem asksBehind (room : J.HasRoom) (tables : J.Tables) (x) : (keyingBehind first bytes z kept x (taggedBesideUnder tables · x)).AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := by
  let P i := staff tables i
  have light i : (P i).tagged.best.Light (P i).links (P i).blank (J.site i).budget.links (2 ^ 53) := ⟨Rooms.Proof.work ((J.site i).provider.taking (tables i)), (room.renews i).1.1, fun m => (Keyed.Proof.idle (formed i) (P i) m).met⟩
  have kits := fewKits room
  have each y : (taggedBesideUnder tables (bytes y) x).AsksAtMost ((J.last + 1) * 2 ^ 54) (2 ^ 54) 0 := by
    rw [taggedSites tables _ x formed]
    exact Fleet.asksNamed (F := taggedFleet tables) (x := x) (blank := fun i : Fin (J.last + 1) => (P i).blank) (a := 2 ^ 54) (taggedReady tables formed) (framedTagged tables _) (fun i => (Final.Proof.facts ((J.site i).rooms.setup 0)).2.1.some) light (by norm_num)
  have asks := Recast.asks (I := J.taggedFace.also X) (Recast.Asks.behind (same := fun _ => stampingBack ..) (part := keyedPart) (kept := kept) (R := fun y => stamping (bytes y) (z y)) (addsBehind adds)) (Service.AsksAtMost.after (I := J.taggedFace) few each)
  exact Rooms.Proof.routed_asks (I := J.showing _) (Guarded.asks_change asks _) (by omega) (by norm_num)
end Proof
end KL.Final.Beside
