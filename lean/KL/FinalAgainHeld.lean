-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalAgainHeld.lean: statements 4 and 5 under keys, for services that prove ahead, run trials, lose proofs and let held ones out.
The orders follow the watcher's view, the secrets and the texts, and are shown. They don't follow a proof's draws or a fault.
Made twice on one seed and let out once is prove, trial, release. -/
import KL.AgainHeldStands
import KL.FinalOnceDrawn
import KL.FinalOnceRooms
import KL.FinalOnceKits
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
section
variable {I : Interface} {A B W : Type} {count : ℕ} (services : Fin (count + 1) → Service I)
/-- Other work, whose result is dropped. -/
def Work (W : Type) : Type := {work : ∀ c, W → Desk (services c) → List ClientRequest → RandomizedOracleAlgorithm Unit // ∀ c what desk requests, (work c what desk requests).QueryBound (2 ^ 55)}
/-- The price of keys counts all turns. -/
def heldPrice (turns : ℕ) : ℝ≥0∞ := KeyPlan.price (2 ^ 73 + turns * 2 ^ 55) turns
/-- **What is claimed**: over any number of turns, what left is served, all trials agree, and the simulator is told the leak of what leaves.
What the orders tell isn't hidden. With keys the price counts all turns (t²/2^189 up to 8t). -/
def ServesWithheld (limits : Limits I.Mode) (Served : Hash → ServiceView I → Prop) (simulator : ServiceSimulator I A B) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (error : ℝ≥0∞) : Prop :=
  ∀ (W : Type) (work : Work services W) (turns : ℕ) keys, let service := Service.underRule endRule <| fromKeys keys <| drawnService fun c => withheld (services c) limits.batches (work.1 c)
    HoldsInEveryRun service (heldLimits W limits turns) (fun hash view => Served hash (released view) ∧ AllAgree limits.batches view) ∧
    ZeroKnowledgeBy (waiting W limits.batches simulator) service (leakAtRelease leak) (heldLimits W limits turns) (error + if keys.isSome then heldPrice turns else 0)
variable {services}
theorem Proof.withheld {limits Served} {simulator : ServiceSimulator I A B} {leak e e' a b} (blind : ∀ hash view log, Served hash view → Served hash { view with queryLog := log }) (small : e + 1 / 2 ^ 250 ≤ e') (few : limits.queries + a ≤ 2 ^ 73 ∧ b ≤ 2 ^ 55)
    (k : ∀ c, (HoldsInEveryRun (services c) limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view) ∧ (services c).AsksAtMost a b 0 ∧ ZeroKnowledgeBy simulator (services c) leak limits e) :
    ServesWithheld services limits Served simulator leak e' := fun _ work turns keys =>
  ⟨keyed_holds keys (fun _ _ _ u => ⟨blind _ _ _ u.1, u.2⟩) fun c run h view seen finds hash is => (holds turns (k c).1 run h view seen).imp_left (· finds hash is),
    undrawn (keyed_hides keys (fun c => ⟨Withheld.asks (asks_more (k c).2.1 le_rfl few.2) (work.2 c), Withheld.hides turns (k c).2.2⟩) small (by
      simp only [heldPrice, heldLimits, KeyPlan.price, VerifiableInference.sharedError]; grw [few.1]))⟩
end
/-- At eight turns for each that may leave. -/
theorem heldPrice_le [Lifetime] {turns} (le : turns ≤ 8 * Lifetime.turns) : heldPrice turns ≤ Lifetime.square / 2 ^ 189 := by
  simp only [heldPrice, KeyPlan.price, VerifiableInference.sharedError]; grw [le]; over_turns
/-- **One setup**, on one copy and with links. -/
theorem Once.withheld [Lifetime] {setup : Setup} (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights count}
    (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) :
    ServesWithheld (fun c => provider.onceAlone (routines c)) provider.limits (provider.OnceServed safeguard weights) standIn.onceSimulator (provider.leakWithBits safeguard weights) (keyedHidingError setup) ∧
    ∀ budget, provider.Renews budget → ServesWithheld (fun c => provider.onceRenewing (routines c) budget) provider.limitsWithLinks (provider.OnceServedWithLinks budget safeguard weights) (standIn.onceSimulatorWithLinks budget)
      (provider.leakWithLinks safeguard weights) (keyedHidingErrorWithLinks setup) :=
  ⟨Final.Proof.withheld (fun _ _ _ => id) (Proof.aloneSmall provider le_rfl le_rfl (by norm_num)) ⟨show 2 ^ 64 + _ ≤ _ by norm_num, by norm_num⟩ fun i => ⟨Proof.servesAlone formed provider _, Proof.aloneAsks provider _ formed, Proof.hidesAlone formed provider standIn samePlans (routines i)⟩,
    fun _ renews => Final.Proof.withheld (fun _ _ _ => id) (Proof.renewingSmall renews.2.2.1 (by norm_num)) ⟨show 2 ^ 64 + _ ≤ _ by norm_num, by norm_num⟩ fun i =>
      ⟨Proof.renewing formed provider (routines i) renews, Proof.renewingAsks provider _ formed renews, Proof.hidesRenewing formed provider standIn samePlans (routines i) renews⟩⟩
/-- **Rooms.** -/
theorem Rooms.Once.withheld [Lifetime] {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights count}
    (routines : Fin (count + 1) → Rooms.Routine provider.toStaff safeguard weights) (picks : ∀ c, provider.PicksBy (routines c)) :
    ServesWithheld (fun c => provider.onceRenewing (routines c) budget) provider.limits (provider.OnceServed budget safeguard weights) (other.onceSimulator budget) (provider.leak safeguard weights) (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) :=
  Final.Proof.withheld (fun _ _ _ => id) (Final.Keyed.Proof.smallLinked (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 42) renews.2.1 le_rfl (by omega) (.inr rfl)) ⟨show 2 ^ 64 + _ ≤ _ by norm_num, le_rfl⟩ fun i =>
    ⟨Proof.serves formed provider _ (picks i), Proof.asks formed provider _, Proof.hides formed provider _ (picks i) renews other same⟩
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
/-- **Kits on common masters.** -/
theorem Beside.onceWithheld [Lifetime] {J : Beside} (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets} {count} (routines : Fin (count + 1) → Beside.Routines (J := J.runBy others) x) (fit : ∀ c, (routines c).Fit) :
    ServesWithheld (I := J.keyedInterface) (fun c => (routines c).onceUnruled) J.limits (Beside.OnceServed (J := J.runBy others) x) (Beside.onceSimulator standIn.secrets standIn.tables) (Beside.leak (J := J.runBy others) x) J.onceError := by
  have c := Proof.cheapOwn formed; have f := Proof.formedOfOnce formed; have := Proof.fewKits room
  have adds y := Proof.stampedAdds formed (stamped J.own y) (c.2 y)
  refine Final.Proof.withheld (a := 2 ^ 72) (b := 2 ^ 54 + 2 ^ 50) (fun _ _ _ => id) (Proof.onceSmall room (n := (J.last + 1) * 2 ^ 42) (by omega)) ⟨show 2 ^ 64 + _ ≤ _ by norm_num, by norm_num⟩ fun i => ?_
  have k := Proof.tiedAdopting (routines i) (fit i)
  rw [show (routines i).onceUnruled = onceKeying (J := J.runBy others) x (taggedBesideUnder (Proof.adopting (routines i) (fit i)) · x) from congrArg (onceKeying (J := J.runBy others) x) (funext fun b => Proof.sameTagged _ b (fit i))]
  exact ⟨Proof.onceFound (J := J.runBy others) formed k, Proof.asksBehind (J := J.runBy others) f c.1 (by omega) adds (Proof.roomBy room others) _ x, Proof.hidesBehind f c.1 (by omega) adds room standIn k⟩

/-! ## Ties -/

/-- **What leaves is the held proof**, if it stands, and it is held no longer: no draw serves two releases, or other texts. -/
theorem released_isHeld {I : Interface} {W} (S : Service I) (most) (work : W → _) (state first held turns mode i requests) (room : List.count true turns < most) : ∀ y ∈ held[i]?, y.1.Stands state mode requests →
    ((withheld S most work).batch (state, first, held, turns) (.release mode i) requests).Always fun made => made.1 = .inl y.2.1.1 ∧ made.2.1 = some ∘ y.2.1.2 ∧ made.2.2.2.2.1 = held.eraseIdx i := fun y m stands => by
  simp only [withheld, if_pos room, show held[i]? = some y from m, Option.filter_some, decide_eq_true stands, if_true]
  exact Rolled.all _ (always_true _) fun _ _ => ⟨rfl, rfl, rfl⟩
/-- **It stands until a link comes or the budget ends.** -/
theorem heldProofsStand : (∀ {setup : Setup} (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) budget, Steadfast (provider.onceRenewing routine budget) kindOf) ∧
    (∀ {kinds} {rooms : Rooms kinds} (provider : rooms.Provider) {safeguard weights} (routine : Rooms.Routine provider.toStaff safeguard weights) budget, Steadfast (provider.onceRenewing routine budget) (kindOf ·.2)) ∧
    ∀ {J : Beside} {x : J.Secrets} (routines : Beside.Routines x), Steadfast routines.onceUnruled (kindOf ·.2) :=
  ⟨fun _ _ _ _ _ => .changed (.recast (kind := kindOf) (.after _ fun _ => .within _ _ _ _) _ fun _ => Steadfast.linked _ _) _,
    fun _ _ _ _ _ => .routed (.changed (.recast (kind := kindOf) (.after _ fun _ => .within _ _ _ _) _ fun _ => Steadfast.linked _ _) _) _,
    fun _ => .routed (.changed (.recast (kind := kindOf) (.after _ fun _ => .together _ _ fun _ => .node _ _) _ (by exact fun c m => Steadfast.linked (Beside.stampingAt _ _ m.1) (c.2 m.1) m.2)) _) _⟩
end KL.Final
