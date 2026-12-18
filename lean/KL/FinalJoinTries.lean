-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinTries.lean: statements 4 and 5 for sites that join on the way, with routines, and with first programs in the service's order. The limits of KL/FinalJoinTop on what is fixed ahead hold. -/
import KL.FinalJoinTop
import KL.FinalJoinRoutine
import KL.FinalOnceInOrder
noncomputable section
namespace KL.Final.Joining
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable (J : Joining)
/-- Any room of any site may be asked. -/
def tryLimits [Lifetime] : Limits J.Mode := { J.limits with admits := Sum.elim (fun m => (J.sets m.1).tryLimits.admits m.2) fun _ => (· = []) }
/-- Each site proves a batch where it is asked. -/
def WhereAsked : Prop := ∀ i, (J.site i).provider = (J.site i).provider.toStaff.asAsked
/-- A first room is asked. -/
def AtFirst : J.Mode → Prop := Sum.elim (fun m => ∃ places ∈ m.2, (J.site m.1).provider.first places.1) fun _ => False
variable {J}
namespace Routines
variable {x : J.Secrets} (routines : Routines x)
def Keeps : J.Mode → List ClientRequest → Prop := Sum.elim (fun m => (routines m.1).Keeps m.2) fun _ _ => True
def test : J.Mode → List ClientRequest → DeterministicOracleAlgorithm Bool := Sum.elim (fun m => (routines m.1).test m.2) fun _ _ => pure true
end Routines
namespace Proof
abbrev Reaches (x : J.Secrets) (admits : J.Mode → List ClientRequest → Prop) : Prop := ∀ m l, admits m l → plainTakes x (route x m l) (l.map ((scores x).tag (route x m l))) ∧ (route x m l).map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id = m
variable (formed : J.Formed)
include formed
theorem foundReaching [Lifetime] {x : J.Secrets} {admits} (reach : Reaches x admits) : HoldsInEveryRun (unruled x) { J.limits with admits } fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served x hash view := by
  have inner (model : Unit → Indexed Tag) b p := servesAt formed (x := x) (fun tag => (handsAt x tag formed).2) model b p
  have added := Front.holds (w := J.front) (outer := ⟨plainTakes x, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (fun h σ m l y => picked formed h σ m l y) fun b p => Sealed.holds (first := J.making.asExperimentStep) (inner · b p)
  have all := Routing.holds (I := J.interfaceAsRun) (route := route x) (admits := admits) (back := Sum.map (fun m => ⟨m.1, (J.member _).standsFor m.2⟩) id) reach
    (HoldsInEveryRun.onRequests (I := J.interfaceAsRun) (change := (scores x).tag) added fun _ _ => id)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨u, ⟨m, k⟩, -, ⟨σ, walk⟩, parts⟩, back⟩ := all run _ view seen
  exact servedOf formed finds m k walk parts back
variable {opens serves : ℕ} (room : J.HasRoom opens serves) {standIn : J.Secrets} (quiet : J.Quiet standIn) {others : J.Others} {x : (J.runBy others).Secrets}
include room quiet
attribute [local irreducible] ZeroKnowledgeBy Compiler.Yard.error in
theorem hidesReaching [Lifetime] {admits} (reach : Reaches (J := J.runBy others) x admits) :
    ZeroKnowledgeBy (I := J.interface) (simulator standIn) (unruled (J := J.runBy others) x) (leak (J := J.runBy others) x) { J.limits with admits } (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 143) := by
  have q : 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48 ≤ Lifetime.turns * (9 * 2 ^ 50) := by have := Lifetime.least; omega
  have w := wrappedReaching (J := J.runBy others) x (fun i => (formed i).1) reach (sim := simulatorAt (J := J) standIn) (fun tag => meekAt (J := J.runBy others) tag formed x) (show 3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) ≤ 2 ^ 57 by norm_num) (hidesUpTo formed room quiet x q)
  rw [front_runBy] at w; exact w
omit formed room quiet in
theorem reaches [Lifetime] (asked : (J.runBy others).WhereAsked) {routines : Routines x} (fit : routines.Fit) :
    Reaches (J := J.runBy (adopting routines fit)) x (Sum.elim (fun m => (Rooms.Once.Proof.fitting (routines m.1)).admits m.2) fun _ => (· = []))
  | .inr _, _, y | .inl ⟨_, none⟩, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | .inl ⟨i, some u⟩, l, y => by
    let P := ((J.runBy others).site i).provider
    have a : P.pick (x.at i).1 (x.at i).2 u l = u := by unfold P; rw [asked i]; rfl
    have b : P.standsFor u = u := by unfold P; rw [asked i]; rfl
    have e : route (J := J.runBy (adopting routines fit)) x (.inl ⟨i, some u⟩) l = .inl ⟨i, some u⟩ := congrArg (Sum.inl <| Sigma.mk i ·) (congrArg some a)
    rw [e]; exact ⟨(Rooms.Once.Proof.reaches (routines i) (some u) l y).1, congrArg (Sum.inl <| Sigma.mk i ·) (congrArg some b)⟩
omit formed room quiet in
theorem ruled [Lifetime] : Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ J.error serves := by rw [add_assoc]; refine add_le_add le_rfl ?_; in_reals; norm_num
end Proof
variable (formed : J.Formed) {opens serves : ℕ} (room : J.HasRoom opens serves) {standIn : J.Secrets} (quiet : J.Quiet standIn) {others : J.Others} {x : (J.runBy others).Secrets}
omit formed room in
include quiet in
/-- **Not empty**: at a stand-in's secrets there are such providers and even routines, and all rooms keep all that they admit. -/
theorem someRoutinesKeep [Lifetime] : ∃ others : J.Others, (J.runBy others).WhereAsked ∧ ∃ routines : Routines (J := J.runBy others) standIn, routines.Fit ∧ (∀ i, (routines i).Even) ∧
    ∀ asked requests, J.tryLimits.admits asked requests → routines.Keeps asked requests := by
  let T := Proof.staff (J := J); let others : J.Others := fun i => ⟨(T i).asAsked, rfl, rfl⟩
  let routines : Routines (J := J.runBy others) standIn := fun i => ⟨(T i).tables, ((T i).meets.at _).less nofun, (T i).troupe.best.tables⟩
  have k i places requests (a : ((J.sets i).setup places.1).Admitted places.2 (requests.map (withClass 0))) string : (routines i).MeetsAt string places requests :=
    (Rooms.Proof.fitted (T i) places (standIn.at i) _ (quiet i _) (Final.Proof.classes _ _ requests (fun _ => 0) _ a)).met string
  exact ⟨others, fun _ => rfl, routines, fun _ _ _ _ => .inl rfl, fun _ _ _ _ _ _ a _ => k _ _ _ a _, fun | .inl ⟨_, some _⟩, _, a => (by rintro _ ⟨⟩ _; exact k _ _ _ a) | .inl ⟨_, none⟩, _, _ => nofun | .inr _, _, _ => trivial⟩
include formed room quiet
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
/-- **4 and 5 with routines**, fixed or drawn, by the same simulator and at the same error. -/
theorem routinesServe [Lifetime] :
    let Serves service error := HoldsInEveryRun (I := J.interface) service J.limits (Served (J := J.runBy others) x) ∧ ZeroKnowledgeBy (simulator standIn) service (leak (J := J.runBy others) x) J.limits error
    (∀ routines : Routines x, routines.Fit → Serves routines.service (J.error serves)) ∧ ∀ count (routines : Fin (count + 1) → Routines x), (∀ c, (routines c).Fit) → ∀ keys,
      Serves (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).unruled) (J.error serves + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  have each (r : Routines x) (fit : r.Fit) : (HoldsInEveryRun (I := J.interface) r.unruled J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served (J := J.runBy others) x hash view) ∧
      r.unruled.AsksAtMost (2 ^ 42) (2 ^ 42 + (3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) + (2 ^ 53 + 2 ^ 49))) 0 ∧ ZeroKnowledgeBy (I := J.interface) (simulator standIn) r.unruled (leak (J := J.runBy others) x) J.limits (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 143) := by
    obtain ⟨a, b, c⟩ := Proof.adopted r fit formed; rw [a, ← b, ← c]
    exact ⟨Proof.found (J := J.runBy (Proof.adopting r fit)) (x := x) formed, Proof.asks (J := J.runBy (Proof.adopting r fit)) formed x, Proof.hides formed room quiet (others := Proof.adopting r fit) x⟩
  exact ⟨fun r fit => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (each r fit).1 (fun _ _ _ => id) run h view seen h rfl, ((each r fit).2.2.underRule endRule_rare).mono' Proof.ruled⟩, fun n r fit keys =>
    ⟨keyed_holds (I := J.interface) keys (fun _ _ _ => id) fun c => (each _ (fit c)).1, undrawn (keyed_hides (I := J.interface) keys (fun c => (each _ (fit c)).2) Proof.ruled (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 42) (by omega) (by omega)))⟩⟩
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
/-- **4 and 5 with first programs in the service's order**, as Rooms.Once.triesServe, whose limits hold; the bit of a try shows to the clients of all sites. -/
theorem triesServe [Lifetime] (asked : (J.runBy others).WhereAsked) (routines : Routines x) (fit : routines.Fit) :
    let Serves service error := HoldsInEveryRun (I := trying J.interface) service (triedLimits J.tryLimits) (fun hash view => DropsOnly (I := J.interface) (J.runBy others).AtFirst view ∧ Served (J := J.runBy others) x hash (whatLeft view)) ∧
      ZeroKnowledgeBy (triedSimulator (simulator standIn)) service (triedLeak routines.Keeps (leak (J := J.runBy others) x)) (triedLimits J.tryLimits) error
    (∀ attempt, Tries routines.unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) (J.error serves)) ∧
    ((∀ i, (routines i).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.unruled (inFull _ routines.test)) (J.error serves + Lifetime.square / 2 ^ 195)) := by
  let L : Limits J.Mode := { J.limits with admits := Sum.elim (fun m => (Rooms.Once.Proof.fitting (routines m.1)).admits m.2) fun _ => (· = []) }
  have reach := Proof.reaches asked fit; obtain ⟨a, b, c⟩ := Proof.adopted routines fit formed
  have found : HoldsInEveryRun (I := J.interface) routines.unruled L fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served (J := J.runBy others) x hash view := by
    rw [a, ← c]; exact Proof.foundReaching (J := J.runBy (Proof.adopting routines fit)) formed reach
  have zk : ZeroKnowledgeBy (I := J.interface) (simulator standIn) routines.unruled (leak (J := J.runBy others) x) L (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 143) := by rw [a, ← b]; exact Proof.hidesReaching formed room quiet reach
  have asks : routines.unruled.AsksAtMost (2 ^ 42) (2 ^ 42 + (3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) + (2 ^ 53 + 2 ^ 49))) 0 := a ▸ Proof.asks (J := J.runBy (Proof.adopting routines fit)) formed x
  exact Tried.serve (I := J.interface) (limits := L) (may := (J.runBy others).AtFirst) (fun | .inl m => Rooms.Once.Proof.kept_fits (routines m.1) m.2 | .inr _ => fun _ y _ => y)
    (fun | .inl m, l, _, n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim | .inr _, _, _, n => n trivial) found (fun _ _ _ => id) zk Proof.ruled asks
    (fun even => inFull_tries fun h => fun | .inl m, l, a => Rooms.Once.Proof.tests (routines m.1) (even _) h m.2 l a | .inr _, _, _ => ⟨fun _ => trivial, fun _ => rfl⟩)
    (c := 2 ^ 48) (fun | .inl m => Rooms.Once.Proof.test_asks (routines m.1) m.2 | .inr _ => fun _ => trivial) (Lifetime.price_le (a := 2 ^ 64 + 2 ^ 42) (by omega) (by omega))
end KL.Final.Joining
