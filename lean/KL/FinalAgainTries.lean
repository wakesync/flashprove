-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgainTries.lean: KL/FinalAgainHeld for services whose turns are tries of first programs, as in KL/FinalOnceInOrder. -/
import KL.FinalAgainHeld
import KL.FinalOnceKitsInOrder
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
theorem Proof.triedWithheld {I : Interface} {A B : Type} {count} {S : Fin (count + 1) → Service I} {attempt : ∀ c, Attempt (S c)} {X : ServiceSimulator I A B} {limits : Fin (count + 1) → Limits I.Mode} {outer : Limits I.Mode} {keeps may leak e e'} {P : Hash → ServiceView I → Prop}
    (same : ∀ c, { limits c with admits := outer.admits } = outer) (fits : ∀ c m l, outer.admits m l → keeps m l → (limits c).admits m l) (only : ∀ m l, outer.admits m l → ¬keeps m l → may m)
    (found : ∀ c, HoldsInEveryRun (S c) (limits c) fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → P hash view) (blind : ∀ hash view log, P hash view → P hash { view with queryLog := log })
    (zk : ∀ c, ZeroKnowledgeBy X (S c) leak (limits c) e) (small : e + 1 / 2 ^ 250 ≤ e') (few : outer.queries ≤ 2 ^ 72) (tries : ∀ c, Tries (S c) (attempt c) outer.admits keeps ∧ (byTries (S c) (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) :
    ServesWithheld (fun c => byTries (S c) (attempt c)) (triedLimits outer) (fun hash view => DropsOnly may view ∧ P hash (whatLeft view)) (triedSimulator X) (triedLeak keeps leak) e' :=
  Proof.withheld (fun _ _ _ y => ⟨y.1, blind _ _ _ y.2⟩) small ⟨show outer.queries + 2 ^ 72 ≤ _ by omega, le_rfl⟩ fun c =>
    ⟨same c ▸ fun run h v m f _ z => (Tried.holds (tries c).1 (fits c) (found c) only run h v m).imp_right fun y => y f _ z, (tries c).2, same c ▸ Tried.hides (tries c).1 (fits c) (zk c)⟩
namespace Rooms.Once
open Final.Keyed.Proof Rooms.Proof Rooms.Keyed.Proof
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {staff : rooms.Staff} {budget : LinkBudget} {s : rooms.Safeguard} {w : rooms.Weights}
include formed
/-- The try in full asks few. -/
theorem inFull_asksFew (routine : Routine staff s w) : (byTries (routine.asAsked budget) (inFull _ routine.test)).AsksAtMost (2 ^ 72) (2 ^ 55) 0 := by
  have : (routine.asAsked budget).AsksAtMost (2 ^ 54) (2 ^ 54 + 2 ^ 50) 0 := by
    let T := adopting routine; obtain ⟨-, -, a, b⟩ := Rooms.Proof.steady T
    have k := Recast.asks (Sealing.behindLinked_asks (fun _ => id) (Proof.adds (step := rooms.stamping) formed.1 (Rooms.cheap formed).2)) (Service.AsksAtMost.after (Rooms.cheap formed).1 fun z => (Proof.bare formed.1 T (rooms.stamping.bytes z) budget (w, s) 0 0 0).2)
    simp only [Routine.asAsked, Provider.onceRenewing, Provider.renewingBehind, adoptedUnder]
    exact routed_asks (I := keyedTurns rooms.Places) (Guarded.asks_change k _) (by omega) (by omega)
  exact asks_more (inFull_asks this (Proof.test_asks routine)) (by norm_num) (by norm_num)
/-- **4 and 5 with tries of first programs and withheld work**: tries are made ahead, made again, lost or let out, as in Rooms.Once.withheld, and each is kept or dropped, as in triesServe, whose limits hold. The routines are drawn and keep the same batches.
Orders show and follow no proof's coins; a lost batch is named before its turn. Stops on a full heap or on the prover's own check aren't covered. -/
theorem triesWithheld [Lifetime] (other : rooms.Staff) (same : other.plans = staff.plans) (renews : staff.Renews budget) {count} (routines : Fin (count + 1) → Routine staff s w) (alike : ∀ c, (routines c).Keeps = (routines 0).Keeps) :
    let Serves (attempt : ∀ c, Attempt ((routines c).asAsked budget)) := ServesWithheld (fun c => byTries ((routines c).asAsked budget) (attempt c)) (triedLimits rooms.tryLimits)
      (fun hash view => DropsOnly (fun asked : Option rooms.Places => ∃ places ∈ asked, staff.first places.1) view ∧ staff.asAsked.OnceServed budget s w hash (whatLeft view))
      (triedSimulator (other.onceSimulator budget)) (triedLeak (routines 0).Keeps (staff.asAsked.leak s w)) (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47))
    (∀ attempt, (∀ c, Tries _ (attempt c) rooms.tryLimits.admits (routines 0).Keeps ∧ (byTries _ (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧ ((∀ c, (routines c).Even) → Serves fun c => inFull _ (routines c).test) := by
  intro Serves
  have all attempt tries : Serves attempt := Final.Proof.triedWithheld (limits := fun c => Proof.fitting (routines c)) (fun _ => rfl) (fun c => alike c ▸ Proof.kept_fits (routines c)) (fun m l _ n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim)
    (fun c => Proof.servesFitting formed (routines c)) (fun _ _ _ => id) (fun c => Proof.hidesFitting formed (routines c) renews other same) (Final.Keyed.Proof.smallLinked renews.2.1 le_rfl (by omega) (.inr rfl)) (show 2 ^ 64 ≤ _ by norm_num) tries
  exact ⟨all, fun even => all _ fun c => ⟨alike c ▸ inFull_isATry (routines c) (even c) budget, inFull_asksFew formed _⟩⟩
end Rooms.Once
namespace Beside
open Proof
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
/-- **The same for kits on common masters.** -/
theorem onceTriesWithheld [Lifetime] {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets} (asked : (J.runBy others).WhereAsked) {count}
    (routines : Fin (count + 1) → Routines (J := J.runBy others) x) (fit : ∀ c, (routines c).Fit) (alike : ∀ c, (routines c).Keeps = (routines 0).Keeps) :
    let Serves (attempt : ∀ c, Attempt (routines c).onceUnruled) := ServesWithheld (I := trying J.keyedInterface) (fun c => byTries (routines c).onceUnruled (attempt c)) (triedLimits J.tryLimits)
      (fun hash view => DropsOnly (I := J.keyedInterface) (J.runBy others).AtFirst view ∧ OnceServed (J := J.runBy others) x hash (whatLeft view)) (triedSimulator (onceSimulator standIn.secrets standIn.tables)) (triedLeak (routines 0).Keeps (leak (J := J.runBy others) x)) J.onceError
    (∀ attempt, (∀ c, Tries (routines c).onceUnruled (attempt c) J.tryLimits.admits (routines 0).Keeps ∧ (byTries (routines c).onceUnruled (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧ ((∀ c kit, (routines c kit).Even) → Serves fun c => inFull _ (routines c).test) := by
  intro Serves
  let K := J.runBy others; have c := cheapOwn formed; have f := formedOfOnce formed; have kits := fewKits room; have adds y := stampedAdds formed (stamped J.own y) (c.2 y)
  let t i := adopting (routines i) (fit i); have tied i := tiedAdopting (routines i) (fit i); have reach i := reaches asked (fit i)
  let L i : Limits J.interface.Mode := { J.limits with admits m := (Rooms.Once.Proof.fitting (routines i m.1)).admits m.2 }
  have e i : (routines i).onceUnruled = onceKeying (J := K) x (taggedBesideUnder (t i) · x) := congrArg (onceKeying (J := K) x) (funext fun b => sameTagged (routines i) b (fit i))
  have zk i : ZeroKnowledgeBy (onceSimulator standIn.secrets standIn.tables) (routines i).onceUnruled (leak (J := K) x) (L i) (J.errorBehind ((J.last + 1) * 2 ^ 42)) := by
    let graded : Limits J.interface.Mode := { inner (J := K) (t i) x with admits m l := (inner (J := K) (t i) x).admits m (l.map ((scores (J := K) x).tag m)) }
    rw [e, leak_eq (t i)]
    exact Routing.hides (I := J.showing _) (route := route (J := K) x) (back := fun m => ⟨m.1, (K.member _).standsFor m.2⟩) (limits := graded) (admits := (L i).admits) (reach i)
      (Grading.zeroKnowledge (I := J.showing _) (scores (J := K) x) (limits := inner (J := K) (t i) x) (grading := graded) ⟨rfl, rfl, rfl, fun _ _ => id⟩ (fun _ _ _ _ _ => trivial) (addedBehind f c.1 (by omega) adds room standIn (tied i)))
  have all attempt tries : Serves attempt := Final.Proof.triedWithheld (I := J.keyedInterface) (limits := L) (outer := J.tryLimits) (may := K.AtFirst) (fun _ => rfl) (fun i => alike i ▸ fun m => Rooms.Once.Proof.kept_fits (routines i m.1) m.2)
    (fun m l _ n => by_contra fun y => n fun p e f => (y ⟨p, e, f⟩).elim) (fun i => e i ▸ onceReaching (J := K) formed (tied i) (reach i)) (fun _ _ _ => id) zk (onceSmall room (by omega)) (show 2 ^ 64 ≤ _ by norm_num) tries
  exact ⟨all, fun even => all _ fun i => ⟨alike i ▸ inFull_isATry (routines i) (even i),
    asks_more (inFull_asks (a := 2 ^ 72) (b := 2 ^ 54 + 2 ^ 50) (e i ▸ asksBehind (J := K) f c.1 (by omega) adds (roomBy room others) (t i) x) fun m => Rooms.Once.Proof.test_asks (routines i m.1) m.2) le_rfl (by norm_num)⟩⟩
end Beside
theorem Proof.triedStands {I : Interface} {S : Service I} {kind} (k : Steadfast S kind) (test) : Steadfast (byTries S (inFull S test)) (·.elim .refused kind) := by
  have files σ book m l : filesOf (byTries S (inFull S test)) (σ, book) m l = (filesOf S σ m.1 l).bind fun y => (test m.1 l).asExperimentStep.bind fun keep => .done (if keep && !m.2 then (some y.1, fun i => some (y.2 i)) else (none, fun _ => none)) := by
    simp only [filesOf, byTries, inFull, Ride.assoc, RandomizedOracleAlgorithm.bind]
    refine congrArg _ (funext fun y => congrArg _ (funext fun keep => ?_)); obtain ⟨m, b⟩ := m; cases keep <;> cases b <;> rfl
  have next {σ σ' book book'} (n : ∀ m l, filesOf S σ m l = filesOf S σ' m l ∨ (filesOf S σ' m l).Always (kind ·.1 = .refused)) m l : filesOf (byTries S (inFull S test)) (σ, book) m l = filesOf (byTries S (inFull S test)) (σ', book') m l ∨
      (filesOf (byTries S (inFull S test)) (σ', book') m l).Always (·.1.elim .refused kind = .refused) := by
    rw [files, files]; refine (n m.1 l).imp (by rw [·]) fun a => Steadfast.always _ a fun y e => Steadfast.always _ (always_true _) fun keep _ => ?_
    show Option.elim (Prod.fst (ite ..)) _ _ = _; split; exacts [e, rfl]
  refine fun ⟨σ, book⟩ => ⟨fun m l => Steadfast.always (P := fun y => ∀ z ∈ y, kind z.1 ≠ .link → ∀ m l, filesOf S σ m l = filesOf S z.2.2 m l ∨ (filesOf S z.2.2 m l).Always (kind ·.1 = .refused)) _
    (Steadfast.always _ ((k σ).1 m.1 l) fun y u => Steadfast.always _ (always_true _) fun keep _ z e => by cases keep <;> cases e; exact u) fun y u => ?_, fun i a => ?_⟩
  · split; exacts [fun e => next (u _ (Option.filter_eq_some_iff.1 ‹_›).1 e), fun _ => next fun _ _ => .inl rfl]
  show RandomizedOracleAlgorithm.Always _ (Option.elim _ _ _); cases book.getD i none; exacts [next fun _ _ => .inl rfl, Steadfast.always _ ((k σ).2 ..) fun _ u => next u]
attribute [local irreducible] Steadfast in
/-- **A held try stands until a link comes or the budget ends.** -/
theorem heldTriesStand : (∀ {kinds} {rooms : Rooms kinds} {staff : rooms.Staff} {safeguard weights} (routine : Rooms.Routine staff safeguard weights) budget, Steadfast (byTries (routine.asAsked budget) (inFull _ routine.test)) (·.elim .refused (kindOf ·.2))) ∧
    ∀ {J : Beside} {x : J.Secrets} (routines : Beside.Routines x), Steadfast (byTries routines.onceUnruled (inFull _ routines.test)) (·.elim .refused (kindOf ·.2)) :=
  ⟨fun {_ _ staff _ _} routine budget => Proof.triedStands (S := routine.asAsked budget) (kind := (kindOf ·.2)) (heldProofsStand.2.1 staff.asAsked routine budget) _, fun routines => Proof.triedStands (S := routines.onceUnruled) (kind := (kindOf ·.2)) (heldProofsStand.2.2 routines) _⟩
end KL.Final
