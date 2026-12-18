-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRingOnceInOrder.lean: 4 and 5 for kits under roots, and for a group beside common roots, where first programs are tried, as KL/FinalOnceInOrder, whose limits hold. -/
import KL.FinalTwinOnce
import KL.FinalOnceInOrder
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ahead VerifiableInference Counted
open scoped ENNReal Classical
namespace Ring
variable {J : Ring}
/-- Any room of any kit may be asked. -/
def tryLimits [Lifetime] (J : Ring) : Limits J.circle.interface.Mode := { J.circle.limits with admits asked := (J.site asked.1).rooms.tryLimits.admits asked.2 }
/-- Each kit proves a batch where it is asked. -/
def WhereAsked (J : Ring) : Prop := ∀ i, (J.site i).provider = (J.site i).provider.toStaff.asAsked
def First (J : Ring) (asked : J.circle.interface.Mode) : Prop := ∃ places ∈ asked.2, (J.site asked.1).provider.first places.1
namespace Rules
variable {x : J.circle.Secrets} (rules : Rules x)
def Keeps (asked : J.circle.interface.Mode) : List ClientRequest → Prop := (rules.routine asked.1).Keeps asked.2
def test (asked : J.circle.interface.Mode) : List ClientRequest → DeterministicOracleAlgorithm Bool := (rules.routine asked.1).test asked.2
def Even : Prop := ∀ i, (rules.routine i).Even
end Rules
namespace Once
open _root_.KL.Final.Joined Ring.Proof Ring.Keyed
variable {x : J.circle.Secrets}
abbrev Reaches (x : J.circle.Secrets) (admits : J.circle.interface.Mode → List ClientRequest → Prop) : Prop := ∀ m l, admits m l → let m' := Circle.route x m l
  ((Ring.Proof.sites x x).node m'.1).takes m'.2 (l.map ((labels x).tag m')) ∧ ⟨m'.1, (J.site _).member.standsFor m'.2⟩ = m
theorem reaches [Lifetime] (asked : J.WhereAsked) (rules : Rules x) : Reaches (J := J.taking (adopting rules)) (x.taking _) fun m => (Rooms.Once.Proof.fitting (rules.routine m.1)).admits m.2
  | ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | ⟨i, some u⟩, l, y => by
    have a : (J.site i).provider.pick (x.own i).1 (x.own i).2 u l = u := by rw [asked i]; rfl
    have b : (J.site i).provider.standsFor u = u := by rw [asked i]; rfl
    have e : Circle.route (J := (J.taking (adopting rules)).circle) (x.taking _) ⟨i, some u⟩ l = ⟨i, some u⟩ := congrArg (Sigma.mk i) (congrArg some a)
    dsimp only; rw [e]; exact ⟨(Rooms.Once.Proof.reaches (rules.routine i) (some u) l y).1, congrArg (Sigma.mk i) (congrArg some b)⟩
variable (formed : J.FormedOnce)
include formed
set_option maxHeartbeats 1600000 in
theorem servedReaching [Lifetime] (k : Tied x) {admits} (reach : Reaches x admits) {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files}
    (start : ∀ t h, ((Service.all (I := Ride.Linked Unit ℕ) fun i => ((proversAt t i).node (J.site i).budget).service (x.own i)).also fun state => more t fun i => (state.1 i).2.2.1).Begins h fun _ y => ∀ hash, endRule.on hash = h → Held t h y) :
    HoldsInEveryRun (I := J.onceInterface) (onceOver x fun t => taggedBesides x (proversAt t) (more t)) { J.circle.limits with admits } fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view := by
  have added := Recast.holdsBehind (R := stamping) (same := back) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (first := J.making.asExperimentStep) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits) (keepsStamped formed _) (fun _ => rfl)
    (G := fun y => TagsAt (tagsOf y)) tagsAt fun y => found (tagsOf y) (formed' formed) k _ (start (tagsOf y))
  have := Routing.holds (I := J.onceInterfaceAsRun) (route := Circle.route x) (admits := admits) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) reach
    (HoldsInEveryRun.onRequests (I := J.onceInterfaceAsRun) (change := (labels x).tag) added fun _ _ => id)
  refine fun run h view seen finds hash e => (this run h view seen).imp_left ?_
  rintro ⟨y, m, u, ⟨shows, tags⟩, v⟩
  subst e
  rw [show view.published.2 = fun i => stampsOf (y i) from congrArg (·.published.2) v]
  exact servedOf formed ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)) finds shows tags (congrArg (fun a : ServiceView J.onceInterfaceAsRun => ({ a with published := a.published.1 } : ServiceView J.keyedInterfaceAsRun)) v)
attribute [local irreducible] ZeroKnowledgeBy in
set_option maxHeartbeats 800000 in
theorem hiddenReaching [Lifetime] (renews : J.circle.Renews) (few : J.n ≤ 16) {admits} (reach : Reaches x admits) {blank ε} {more : J.Tags → (∀ i, J.circle.wheel.Drawn i × Salts) → RandomizedOracleAlgorithm J.circle.Files} (meekly : ∀ t, (∀ h ok, Shy h ok → ∀ r, Star.Avoids h ok (more t r)) ∧ ∀ r, (more t r).QueryBound (2 ^ 60)) {Y : J.Tags → Star.Program J.taggedFace _ _}
    (near : ∀ t, let T := sites t x blank; Star.Below (I := J.taggedFace) (Compiler.Joint.service T (more t) x.own).world
      (Star.Program.world (I := J.taggedFace) (Y t) (leakOfAll fun i => (T.node i).tells (x.own i))) (.all (fun i => (T.node i).takes) Lifetime.turns J.onceQueries (2 ^ 64)) ε) :
    ZeroKnowledgeBy (I := J.onceInterface) (simulatorOnce Y) (onceOver x fun t => taggedBesides x (proversAt t) (more t)) (Circle.leak x) { J.circle.limits with admits } (ε + 1 / 2 ^ 143) := by
  let graded : Limits J.circle.interface.Mode := { Keyed.plain x with admits m l := (Keyed.plain x).admits m (l.map ((labels x).tag m)) }
  have meek t := meek t (x := x) (formed' formed) renews few (meekly t).1 (meekly t).2
  have := Lifetime.most
  have seam := Indexes.hides (good formed) ((List.length_product ..).trans_le (by rw [List.length_finRange]; show J.n * 2 ≤ _; omega)) makes (T := fun t => taggedBesides x (proversAt t) (more t)) (t := fun made => taggedBesides x (proversAt (tagsOf made)) (more (tagsOf made))) (fun _ => rfl)
    (fun t => (meek t).1) (fun t => (meek t).2.2) (limits := Keyed.tags x (2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + J.n * (2 ^ 53 + 2 ^ 49))) (by show 2 ^ 61 + (_ + _ + _ + Lifetime.turns * 2 ^ 55) ≤ _; omega)
    (sim := fun t => (Y t).simulator.extend (Star.same _).remembering) (leak := leakOfAll fun i => ((Keyed.sites x blank).node i).leak (x.own i)) (ε := ε) fun t => by rw [besides_eq t (formed' formed) blank]; exact Compiler.Joint.remembers (node := (sites t x blank).node) (near t)
  have added := Recast.hidesBehind (R := stamping) (same := back) (part := Beside.keyedPart) (kept := fun (made : J.Made) published => (published, fun i => stampsOf (made i))) (limits := Keyed.tags x (2 ^ 64)) (admits := (Keyed.plain x).admits)
    (told := leakOfAll fun i => ((Ring.Proof.sites x x).node i).leak (x.own i)) (keepsStamped formed _) (fun | _, _, ⟨⟨_, none⟩, _⟩ => rfl | _, _, ⟨⟨_, some _⟩, _⟩ => rfl) (adds formed) seam
  rw [leak_eq x x]
  exact Routing.hides (I := J.onceInterfaceAsRun) (back := fun m => ⟨m.1, (J.site _).member.standsFor m.2⟩) (limits := graded) (admits := admits) reach
    (Grading.zeroKnowledge (I := J.onceInterfaceAsRun) (labels x) (limits := Keyed.plain x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) added)
variable {other : J.Other} {x : (J.runBy other).circle.Secrets} {standIn : J.circle.Secrets}
set_option maxHeartbeats 800000 in
theorem ruledReaching [Lifetime] (asked : (J.runBy other).WhereAsked) (rules : Rules x) (room : J.HasRoom) (quiet : standIn.Quiet) (k' : Tied standIn) :
    let L : Limits J.circle.interface.Mode := { J.circle.limits with admits m := (Rooms.Once.Proof.fitting (rules.routine m.1)).admits m.2 }
    (HoldsInEveryRun (I := J.onceInterface) rules.onceUnruled L fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed x hash view) ∧
    ZeroKnowledgeBy (I := J.onceInterface) (onceSimulator standIn) rules.onceUnruled (Circle.leak x :) L (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157 + 1 / 2 ^ 143) := by
  obtain ⟨k, hands, e⟩ := filed rules
  let o : J.Other := { other with tables := adopting rules }; let y : (J.runBy o).circle.Secrets := x.taking _
  have n := room.roots.few.1; have := Lifetime.least; have reach := reaches asked rules
  have near t := across t (formed' formed) (other := o) (x := y) hands room quiet k' k J.onceQueries (by unfold onceQueries; omega)
  rw [if_pos (by unfold onceQueries; omega)] at near
  rw [Rules.onceUnruled]; simp only [(e _ _).1, fun t => (e t (rules.filesAt t)).2]
  have all := And.intro (servedReaching (J := J.runBy o) (x := y) formed k reach (pass · hands)) (hiddenReaching (J := J.runBy o) formed (fun i => (room.renews i).1) n reach (fun t => filesMeek (J := J.runBy o) t (formed' formed) hands (roomBy (other := o) room)) near)
  exact cast (by computes) all
end Once
theorem inFull_isATry [Lifetime] {x : J.circle.Secrets} (rules : Rules x) (even : rules.Even) : Tries rules.onceUnruled (inFull _ rules.test) J.tryLimits.admits rules.Keeps :=
  inFull_tries fun h m l a => Rooms.Once.Proof.tests (rules.routine m.1) (even _) h m.2 l a
/-- **Not empty**: at quiet and tied secrets there are even rules, and all rooms keep all that they admit. -/
theorem someRulesKeep [Lifetime] {x : J.circle.Secrets} (quiet : x.Quiet) (tied : Tied x) : ∃ rules : Rules x, rules.Even ∧ ∀ asked requests, J.tryLimits.admits asked requests → rules.Keeps asked requests := by
  let rules : Rules x := ⟨fun i => ⟨(J.tables i).1.1, (Spun.Meets.at (J.tables i).2.1 _).less nofun, (J.staff i).troupe.best.tables⟩, fun i w l h => ((J.tables i).2.2 _ _ w l h).imp_right fun k => ⟨_, k.met⟩, tied,
    fun e => let t := J.circle.tie e; (t.under (t.secret (x.tied e)).1).hand (x.own _), fun _ => if_pos rfl⟩
  have k i places requests (a : ((J.site i).rooms.setup places.1).Admitted places.2 (requests.map (withClass 0))) string : (rules.routine i).MeetsAt string places requests :=
    (Rooms.Proof.fitted (J.staff i) places (x.own i) _ (quiet i _) (Final.Proof.classes _ _ requests (fun _ => 0) _ a)).met string
  exact ⟨rules, fun _ _ _ _ _ _ a _ => k _ _ _ a _, fun | ⟨_, some _⟩, _, a, _, rfl, _ => k _ _ _ a⟩
variable (J) in
/-- What tries give: only first rooms drop a batch, all that left is served, and the view shows which tries were kept and their leak. -/
def TriesServe [Lifetime] {x : J.circle.Secrets} (rules : Rules x) (simulator : ServiceSimulator J.onceInterface (J.circle.interface.Mode × List (Option ℕ) × Option (List Bool × List ℕ)) (Option (List ℕ))) : Prop :=
  let Serves service error := HoldsInEveryRun (I := trying J.onceInterface) service (triedLimits J.tryLimits) (fun hash view => DropsOnly (I := J.onceInterface) J.First view ∧ OnceServed x hash (whatLeft view)) ∧
    ZeroKnowledgeBy (triedSimulator simulator) service (triedLeak rules.Keeps (Circle.leak x :)) (triedLimits J.tryLimits) error
  (∀ attempt, Tries rules.onceUnruled attempt J.tryLimits.admits rules.Keeps → Serves ((byTries _ attempt).underRule endRule) J.error) ∧
  (rules.Even → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries rules.onceUnruled (inFull _ rules.test)) (J.error + Lifetime.square / 2 ^ 195))
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
set_option maxHeartbeats 800000 in
/-- **4 and 5 under roots with first programs in the service's order**, by the simulator of rulesServeOnce, at its error. -/
theorem rulesTryOnce [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet) (stands : Tied standIn) {other : J.Other} (asked : (J.runBy other).WhereAsked)
    {x : (J.runBy other).circle.Secrets} (rules : Rules x) : (J.runBy other).TriesServe rules (onceSimulator standIn :) :=
  have k := Once.ruledReaching formed asked rules room quiet stands
  Tried.serve (I := J.onceInterface) (limits := { J.circle.limits with admits m := (Rooms.Once.Proof.fitting (rules.routine m.1)).admits m.2 }) (may := (J.runBy other).First) (fun m => Rooms.Once.Proof.kept_fits (rules.routine m.1) m.2) (fun m l _ n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim) k.1 (fun _ _ _ => id) k.2 Once.ruled
    (Once.ruledBy formed rules room quiet stands).2.1 (inFull_isATry rules) (fun m => Rooms.Once.Proof.test_asks (rules.routine m.1) m.2) (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 62) (b := 2 ^ 54 + 2 ^ 48) (by omega) (by omega))
end Ring
/-- **The same for a group of kits beside common roots, behind the programs' yeses.** Behind klo group's second yes such providers have rules at all weights of kit 0 and all safeguards; at the stand-in's secrets some rules keep all. -/
theorem Group.triesBesideRootsOnce [Lifetime] {G : Group} (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) :
    ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → ∀ (weights : (G.sets 0).Weights) (safeguard : ∀ kit, (G.sets kit).Safeguard), (∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1) →
      ∃ other : J.Other, (J.runBy other).WhereAsked ∧ ∃ x : (J.runBy other).circle.Secrets, Nonempty (Ring.Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other), (J.runBy other).WhereAsked → ∀ (x : (J.runBy other).circle.Secrets) (rules : Ring.Rules x),
      (J.runBy other).TriesServe rules (Ring.onceSimulator standIn :) ∧ ∃ own : Ring.Rules standIn, own.Even ∧ ∀ asked requests, J.tryLimits.admits asked requests → own.Keeps asked requests) := by
  obtain ⟨staff, alike, tie, same, is, room, asked, flat, stands⟩ := yes.ring
  refine ⟨staff, alike, tie, same, is, fun level apart w s common => ?_, fun some => ?_⟩
  · obtain ⟨twins, one⟩ := flat level; obtain ⟨all, e⟩ := one.spread 0 w; obtain ⟨T, shared⟩ := ((yes.kept apart).shared (is.1 · |>.1)).2 s common all
    obtain ⟨U, y, k, b⟩ := Ring.reweighed twins asked (staff := T) (x := fun i => (all i, s i)) shared all fun i j => (e i).trans (e j).symm
    exact ⟨⟨fun i => ⟨(staff i).asAsked, rfl, rfl⟩, U, fun e => ⟨_, (tie e).equal⟩⟩, fun _ => rfl, y, ⟨(Ring.tables_areRules k).choose⟩, fun i => (b i).symm ▸ ⟨e i, rfl⟩⟩
  obtain ⟨T, y, quiet, tied⟩ := stands some
  exact ⟨T, y, fun other asked x rules => ⟨Ring.rulesTryOnce (J := (G.ring staff alike tie same).taking T) formed ⟨room.1, room.2, room.3, room.4, room.5.1, room.5.2, room.5.3, room.5.4⟩ quiet (tied other x rules)
    (other := ⟨other.provider, other.tables, other.rule⟩) asked (x := x) rules, Ring.someRulesKeep quiet (tied other x rules)⟩⟩
end KL.Final
