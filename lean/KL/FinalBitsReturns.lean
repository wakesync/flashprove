-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsReturns.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for the provider that hands out bits, if it is put back to earlier states. -/
import KL.FinalBitsAlike
import KL.BitsReturns
import KL.FinalOnceMarked
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
variable {setup : Setup} {kinds} {rooms : Rooms kinds} {J : Beside}
/-- **The marks**: count, copy, coins and the logs of past turns stand. A return loses the openings that were kept since. -/
def Provider.bitsMarks (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights) (budget : LinkBudget) : Marks (provider.onceRenewing routine budget).handsBitsInTurns :=
  Marks.withBits (S := provider.onceRenewing routine budget) (((Marks.after _ fun z => .logged (provider.taggedUnder (setup.stamping.bytes z) routine.tables provider.trees) (provider.renewingUnder (setup.stamping.bytes z) routine.tables provider.trees) _ budget).recastLogged _).grading _)
def Rooms.Provider.bitsMarks (provider : rooms.Provider) {safeguard weights} (routine : Rooms.Routine provider.toStaff safeguard weights) (budget : LinkBudget) : Marks (Service.handsBitsInTurns (provider.onceRenewing routine budget)) :=
  Marks.withBits (S := provider.onceRenewing routine budget) ((((Marks.after _ fun z => .logged (Cards.Rooms.sideUnder routine.tagged provider.toStaff.someTagged (weights, safeguard) (rooms.namesTagged (rooms.stamping.bytes z)))
    (Cards.Rooms.renewalsUnder _ provider.toStaff.links ..) (weights, safeguard) budget).recastLogged _).grading _).routed _)
def Beside.Routines.bitsMarks {x : J.Secrets} (routines : Beside.Routines x) : Marks (Service.handsBitsInTurns routines.onceUnruled) :=
  ((((Marks.after _ fun _ => .togetherLogged _ _ fun kit => .logged _ _ _ (J.site kit).budget).recastLogged _).grading _).routed _).withBits
namespace Bits.Proof
variable {I : Interface}
theorem stillBase {T : ServiceTypes} {G V Y R : Type} {Tape} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Y Tape R) (later x budget) : ((honest.linkingService later x).within budget).Still := by
  rintro ⟨t, σ⟩ i ⟨⟩
  simp only [LinkingService.within]; cases batchAt t i; exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
theorem stillAfter {Y} {first : RandomizedOracleAlgorithm Y} {s : Y → Service I} (k : ∀ y, (s y).Still) : (Service.after first s).Still := fun σ i a => let ⟨p, e⟩ := k σ.1 σ.2 i a; ⟨_, congrArg (RandomizedOracleAlgorithm.bind · _) e⟩
theorem stillRecast {M P F} {R : Recast I M P F} {s : Service I} (k : s.Still) : (s.recast R).Still := fun σ i a => let ⟨p, e⟩ := k σ.2.2 i a; ⟨_, congrArg (RandomizedOracleAlgorithm.bind · _) e⟩
theorem stillAll {n} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} (k : ∀ i, (s i).Still) : (Service.all s).Still := fun σ t a => by
  simp only [Service.all]; cases σ.2[t]?; · exact ⟨_, rfl⟩
  rename_i i; obtain ⟨p, e⟩ := k i (σ.1 i) ((σ.2.take t).count i) a
  exact ⟨p, by simp only [Option.elim, e, RandomizedOracleAlgorithm.bind, Function.update_eq_self]; rfl⟩
/-- Each of several services with bits is put back, and one of them is drawn. -/
theorem returns [Lifetime] {M P F A n} {S : Fin (n + 1) → Service (inTurns M P F)} {marks : ∀ i, Marks (S i).handsBitsInTurns} (safe : ∀ i, (marks i).Safe) {X : ServiceSimulator (inTurns M P F) A (Option (List ℕ))} {told} (g : SealedInTurns X told) {leak admits e e' a b} {Served : Hash → _ → Prop} {Taken : Hash → ServiceView ((inTurns M P F).withBits SlotOpening) → Prop}
    (fine : ∀ b, ∀ x ∈ PMF.support (leak b), InOrder (told x.1)) (taken : ∀ hash below view, Served hash below → Bits.Shows () openingAt seatInTurn below view → Taken hash view) (blind : ∀ hash view log, Taken hash view → Taken hash { view with queryLog := log })
    (small : e + 1 / 2 ^ 250 ≤ e') (few : 2 ^ 64 + a ≤ 2 ^ 74 + 2 ^ 70 ∧ b ≤ 7 * 2 ^ 53) (back keys) : let limits : Limits M := ⟨admits, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩
    (∀ i, (HoldsInEveryRun (S i) limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view) ∧ (S i).AsksAtMost a b 0 ∧ ZeroKnowledgeBy X (S i) leak limits e) →
    let service := Service.underRule endRule <| fromKeys keys <| drawnService fun i => putBack (S i).handsBitsInTurns (marks i) back
    (HoldsInEveryRun service { limits with parts := 0 } fun hash view => Taken hash view ∧ ∃ below, Served hash below ∧ Bits.Shows () openingAt seatInTurn below view) ∧
    ZeroKnowledgeBy g.simulator service (bitsLeak (fun a => servedSlots (told a)) bitsInTurn leak) { limits with parts := 0 } (e' + Lifetime.turns / 2 ^ 166 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := fun k =>
  ⟨keyed_holds keys (fun h v l u => ⟨blind h v l u.1, u.2⟩) fun i => (safe i).holds back (limits := ⟨admits, _, _, 2 ^ 64⟩) fun run h view seen finds hash e =>
      let ⟨u, a, b⟩ := holds (turns.1.trans turns.2.2) (k i).1 _ run h view seen; ⟨taken _ u view (a finds hash e) b, u, a finds hash e, b⟩,
    undrawn (keyed_hides keys (fun i => ⟨(safe i).asks back (withBits_asks (k i).2.1), (safe i).hides back (limits := ⟨admits, _, _, 2 ^ 64⟩) (hides g fine (k i).2.2 turns _)⟩) (by rw [add_right_comm]; exact add_le_add small le_rfl) (Lifetime.price_le few.1 few.2))⟩
end Bits.Proof
open Bits.Proof
/-- **4 and 5 with bits survive returns**, on one copy: without asks where the service picks the returns, and with asks where the adversary orders them. -/
theorem Once.restoredWithBits (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights count}
    (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights) : let error (keyed : Bool) := keyedHidingError setup + 1 / 2 ^ 151 + if keyed then 1 / 2 ^ 165 else 0
    let Served hash view := provider.Accepted safeguard weights hash view ∧ ∃ below, provider.OnceServed safeguard weights hash below ∧ Bits.Shows () openingAt seatOf below view
    (∀ back keys, let service := provider.onceDrawn routines (fun service => Final.restored service.handsBits back) keys; let limits := { provider.limits with parts := 0 }
      HoldsInEveryRun service limits Served ∧ ZeroKnowledgeBy (standIn.bitsSimulator formed) service (provider.bitsLeak safeguard weights) limits (error keys.isSome)) ∧
    ∀ keys, let service := provider.onceDrawn routines (fun service => rolledBack service.handsBits) keys
    (HoldsInEveryRun service provider.limits fun hash view => Served hash (answeredBitChecks view) ∧ RefusedIfLost view) ∧
    ZeroKnowledgeBy (forgetting (standIn.bitsSimulator formed)) service (provider.bitsLeak safeguard weights) provider.limits (error keys.isSome) := by
  intro error Served
  have a i : HoldsInEveryRun (provider.onceAlone (routines i)).handsBits provider.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → Served hash view := fun run h view seen finds hash e =>
    let ⟨u, a, b⟩ := holds ((fewAlone provider).1.trans (fewAlone provider).2.2) (Proof.servesAlone formed provider (routines i)) _ run h view seen; ⟨takenAlone _ u view (a finds hash e) b, u, a finds hash e, b⟩
  have b i := withBits_asks (ask := ()) (piece := openingAt) (seat := seatOf) (Proof.aloneAsks provider (routines i) formed)
  have d i := (hides (standIn.opensBehind formed.1 setup.stamping fun _ => id) (fineAlone provider safeguard weights) (Proof.hidesAlone formed provider standIn samePlans (routines i)) (fewAlone provider) (2 ^ 64)).mono' (add_le_add le_rfl (priceAlone provider))
  have small := add_le_add (Proof.aloneSmall provider (more := 2 ^ 42) le_rfl le_rfl (by norm_num)) (le_refl (1 / 2 ^ 151 : ℝ≥0∞)); rw [add_right_comm] at small
  refine ⟨fun back keys => ?_, fun keys => ?_⟩
  · have same i h := bits_restored (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (S := provider.onceAlone (routines i)) (limits := provider.limits) (piece := openingAt) (seat := seatOf) rfl back h
    refine ⟨keyed_holds keys (fun _ _ _ => id) fun i run h view seen => a i ⟨_, _, _, run.fits, fun c p => Final.Proof.noParts (run.bounded c p), run.few⟩ h view (same i h run ▸ seen),
      undrawn (keyed_hides keys (fun i => ⟨Final.Proof.restored_asks (b i), fun run => ?_⟩) small (Proof.price (min_le_right ..)))⟩
    have := d i ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => Final.Proof.noParts (run.bounded c p), run.few⟩
    rwa [show Prob ((Service.withBits () openingAt seatOf (provider.onceAlone (routines i))).world.experiment _ _ _) = _ from funext fun _ => MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · _) (same i h run).symm] at this
  have f i := bits_follow (T := Spun.dressedTypes (setup.kernel.tagged 0) provider.planned) (S := provider.onceAlone (routines i)) (piece := openingAt) (seat := seatOf) rfl
  exact ⟨keyed_holds keys (fun _ _ _ => id) fun i run h view seen finds hash is => (Rolled.holds (f i) (a i) run h view seen).imp_left (· finds hash is),
    undrawn (keyed_hides keys (fun i => ⟨Rolled.asks (b i), Rolled.hides (f i) (d i)⟩) small (Proof.price (min_le_right ..)))⟩
/-- **With renewals**, drawn routines and the provider's keys. A return loses only kept openings, and no ask is answered: this adds little. -/
theorem Once.restoredWithLinksAndBits [Lifetime] (formed : setup.FormedOnce) (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard weights count} (routines : Fin (count + 1) → Routine setup provider.plans safeguard weights)
    (budget) (renews : provider.Renews budget) (back keys) : let limits := { provider.limitsWithLinks with parts := 0 }
    let service := Service.underRule endRule <| fromKeys keys <| drawnService fun i => putBack (provider.onceRenewing (routines i) budget).handsBitsInTurns (provider.bitsMarks (routines i) budget) back
    (HoldsInEveryRun service limits fun hash view => provider.AcceptedWithLinks safeguard weights hash view ∧ ∃ below, provider.OnceServedWithLinks budget safeguard weights hash below ∧ Bits.Shows () openingAt seatInTurn below view) ∧
    ZeroKnowledgeBy (standIn.bitsSimulatorWithLinks formed budget) service (provider.bitsLeakWithLinks safeguard weights) limits (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  returns (a := 2 ^ 51) (b := 2 ^ 54) (fun i => .withBits (.grading (.recastLogged (.after _ fun z => .logged (provider.taggedUnder (setup.stamping.bytes z) (routines i).tables provider.trees) (provider.renewingUnder (setup.stamping.bytes z) (routines i).tables provider.trees) _ budget) (.after fun _ _ _ => id) _) _) (fun _ _ => id) (by exact stillRecast (stillAfter fun _ => by exact stillBase _ _ _ _))) _
    (fineLinked provider safeguard weights) takenLinked (fun _ _ _ => id) (Proof.renewingSmall renews.2.2.1 (by norm_num)) ⟨by omega, by omega⟩ back keys
    fun i => ⟨Proof.renewing formed provider (routines i) renews, Proof.renewingAsks provider _ formed renews, Proof.hidesRenewing formed provider standIn samePlans (routines i) renews⟩
/-- **The same for rooms.** -/
theorem Rooms.Once.restoredWithBits [Lifetime] (formed : rooms.FormedOnce) (provider : rooms.Provider) (other : rooms.Staff) (same : other.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights count}
    (routines : Fin (count + 1) → Routine provider.toStaff safeguard weights) (picks : ∀ i, provider.PicksBy (routines i)) (back keys) : let limits := { provider.limits with parts := 0 }
    let service := Service.underRule endRule <| fromKeys keys <| drawnService fun i => putBack (Service.handsBitsInTurns (provider.onceRenewing (routines i) budget)) (provider.bitsMarks (routines i) budget) back
    (HoldsInEveryRun service limits fun hash view => provider.Accepted safeguard weights hash view ∧ ∃ below, provider.OnceServed budget safeguard weights hash below ∧ Bits.Shows () openingAt seatInTurn below view) ∧
    ZeroKnowledgeBy (other.bitsSimulator formed budget) service (provider.bitsLeak safeguard weights) limits (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have small := Final.Keyed.Proof.smallLinked (q := 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49) + 2 ^ 42) renews.2.1 le_rfl (by omega) (.inr rfl)
  returns (a := 2 ^ 54) (b := 2 ^ 55) (fun i => .withBits (.routed (.grading (.recastLogged (.after _ fun z => .logged (Cards.Rooms.sideUnder (routines i).tagged provider.toStaff.someTagged (weights, safeguard) (rooms.namesTagged (rooms.stamping.bytes z)))
      (Cards.Rooms.renewalsUnder _ provider.toStaff.links ..) (weights, safeguard) budget) (.after fun _ _ _ => id) _) _) _) (fun _ _ => id) (by exact stillRecast (stillAfter fun _ => by exact stillBase _ _ _ _))) _
    fineRooms takenRooms (fun _ _ _ => id) small ⟨by omega, by omega⟩ back keys fun i => ⟨Proof.serves formed provider _ (picks i), Proof.asks formed provider _, Proof.hides formed provider _ (picks i) renews other same⟩
set_option maxHeartbeats 800000 in
attribute [local irreducible] ZeroKnowledgeBy HoldsInEveryRun Service.AsksAtMost in
/-- **The same for kits on shared masters.** A return before one kit's link needs all others on the same copy. -/
theorem Beside.restoredWithBits [Lifetime] (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn) {others : J.Others} {x : J.Secrets} {count} (routines : Fin (count + 1) → Routines (J := J.runBy others) x) (fit : ∀ c, (routines c).Fit) (back keys) :
    let limits := { J.limits with parts := 0 }; let service := Service.underRule endRule <| fromKeys keys <| drawnService fun c => putBack (Service.handsBitsInTurns (routines c).onceUnruled) (routines c).bitsMarks back
    (HoldsInEveryRun (I := J.keyedInterface.withBits SlotOpening) service limits fun hash view => Accepted (J := J.runBy others) x hash view ∧ ∃ below, OnceServed (J := J.runBy others) x hash below ∧ Bits.Shows () openingAt seatInTurn below view) ∧
    ZeroKnowledgeBy (bitsSimulator standIn.secrets formed standIn.tables) service (bitsLeak (J := J.runBy others) x) limits (J.onceError + Lifetime.turns / 2 ^ 166 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) := by
  let K := J.runBy others; have f := Proof.formedOfOnce formed; have c := Proof.cheapOwn formed; have := Proof.fewKits room
  have adds y := Proof.stampedAdds formed (stamped J.own y) (c.2 y)
  have k i : (routines i).bitsMarks.Safe := .withBits (.routed (.grading (.recastLogged (.after _ fun _ => .togetherLogged _ _ (fun kit => .logged _ _ _ (K.site kit).budget) fun _ _ _ => id) (.after fun _ _ _ => id) _) _) _) (fun _ _ => id)
    (by exact stillRecast (stillAfter fun _ => stillAll (I := Ride.Linked Unit ℕ) fun _ => by exact stillBase _ _ _ _))
  have e i : (routines i).onceUnruled = onceKeying (J := K) x (taggedBesideUnder (Proof.adopting (routines i) (fit i)) · x) := congrArg (onceKeying (J := K) x) (funext fun b => Proof.sameTagged _ b (fit i))
  have found i : HoldsInEveryRun (routines i).onceUnruled J.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → OnceServed (J := K) x hash view := e i ▸ Proof.onceFound (J := K) formed (Proof.tiedAdopting _ (fit i))
  have asks i : (routines i).onceUnruled.AsksAtMost (2 ^ 72) (2 ^ 54 + 2 ^ 50) 0 := e i ▸ Proof.asksBehind (J := K) (first := J.making.asExperimentStep) (bytes := stamped J.own) (z := J.ownStamps) (kept := fun _ => id) f c.1 (by omega) adds (Proof.roomBy room others) _ x
  have hides i : ZeroKnowledgeBy (onceSimulator standIn.secrets standIn.tables) (routines i).onceUnruled (leak (J := K) x) J.limits (J.errorBehind ((J.last + 1) * 2 ^ 42)) :=
    e i ▸ Proof.hidesBehind (kept := fun _ => id) f c.1 (by omega) adds room standIn (Proof.tiedAdopting _ (fit i))
  exact returns k _ (fineKits (J := K) x) (takenKits (J := K)) (fun _ _ _ => id) (Proof.onceSmall room (by omega)) ⟨by omega, by omega⟩ back keys fun i => ⟨found i, asks i, hides i⟩
end KL.Final
