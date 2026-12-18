-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBitsRoots.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 with bits for kits under published roots and for setups beside common roots. After KL/FinalBits. -/
import KL.FinalBitsAlike
import KL.BitsCourt
import KL.FinalTwinShownOnce
import KL.FinalStarOnce
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference Bits.Proof Keyed.Proof Once.Proof

/-! ## Published roots -/
namespace Ring
variable {J : Ring} (formed : J.FormedOnce) (P : J.Published)
def opensUnder (standIn : J.circle.Secrets) : SealedInTurns (onceSimulatorUnder P standIn) (·.2.2) := opensOver formed fun t => (laidAt t standIn _).sealed (laidAt_starts ..)
def opensAhead (own : ∀ i, (J.site i).member.Secrets) : SealedInTurns (onceSimulatorAhead P own) (·.2.2) :=
  opensOver formed fun t => have few := fleetSlots (fleetAt t) own fun i : Fin J.n => (J.staff i).fewSlots; (laying _ few _).sealed (laying_starts _ few _)
/-- **The simulators**: those of the service below, which open a slot when they are told its bits. -/
def bitsSimulatorUnder (standIn : J.circle.Secrets) := (opensUnder formed P standIn).simulator
def bitsSimulatorAhead (own : ∀ i, (J.site i).member.Secrets) := (opensAhead formed P own).simulator
variable {P} [Lifetime] (room : J.HasOpenRoom) {other other' : J.Other} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} (rows : x.rows = P.rows) (nameless : P.Nameless)
include room rows nameless
/-- **4 and 5 with bits under published roots.** -/
theorem published_servesWithBits {standIn : J.circle.Secrets} (idle : Idle standIn.own) (stands : Tied standIn) (given : standIn.rows = P.rows) :
    let Serves service error := ServesWithBits (I := J.onceInterface) () Compiler.openingAt seatInTurn service J.circle.limits (OnceServed x :) (Accepted x :) (bitsSimulatorUnder formed P standIn) (bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := published_servesOnce formed room rows nameless idle stands given
  ⟨fun rules => serves _ (fineRing x) (takenRing (x := x)) (k.1 rules) turns, fun n rules keys => serves _ (fineRing x) (takenRing (x := x)) (k.2 n rules keys) turns⟩
variable {own : ∀ i, (J.site i).member.Secrets} (idle : Idle own) (stands : Together own)
include idle stands
/-- **The same at any published weights.** -/
theorem published_servesWithBitsAtAnyWeights :
    let Serves service error := ServesWithBits (I := J.onceInterface) () Compiler.openingAt seatInTurn service J.circle.limits (OnceServed x :) (Accepted x :) (bitsSimulatorAhead formed P own) (bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
    (∀ rules : Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Rules x) keys, Serves (onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0) :=
  have k := published_servesOnceAtAnyWeights formed room rows nameless idle stands
  ⟨fun rules => serves _ (fineRing x) (takenRing (x := x)) (k.1 rules) turns, fun n rules keys => serves _ (fineRing x) (takenRing (x := x)) (k.2 n rules keys) turns⟩
include formed in
/-- **Any two safeguards look alike** at equal leaks. -/
theorem published_lookAlikeWithBits (rows' : x'.rows = P.rows) (rules : Rules x) (rules' : Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    AlikeWithBits (I := J.onceInterface.withBits SlotOpening) (rules.onceServiceUnder P).handsBitsInTurns (rules'.onceServiceUnder P).handsBitsInTurns (bitsLeak x :) (bitsLeak x' :) J.circle.limits (error + error) :=
  alikeOf ((published_servesWithBitsAtAnyWeights formed room rows nameless idle stands).1 rules).2 ((published_servesWithBitsAtAnyWeights formed room rows' nameless idle stands).1 rules').2
end Ring
/-- **For a group under published roots.** The simulator has the roots' rows, tables and draws, and serves all who have these rows and whose draws ask for no ID. -/
theorem Group.servesUnderPublishedRootsWithBits {G : Group} [Lifetime] (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0)) :
    ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), (Nonempty (Ring.Rules x) ∧ ∃ P : J.Published, x.rows = P.rows) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ standIn : (J.taking tables).circle.Secrets, ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets), ∀ P : J.Published, x.rows = P.rows → P.Nameless →
      let Serves service error := ServesWithBits (I := J.onceInterface) () openingAt seatInTurn service J.circle.limits (Ring.OnceServed x :) (Ring.Accepted x :)
        (Ring.bitsSimulatorAhead (J := J.taking tables) formed P standIn.own :) (Ring.bitsLeak x :) (error + Lifetime.turns / 2 ^ 166)
      (∀ rules : Ring.Rules x, Serves (rules.onceServiceUnder P) J.error) ∧ ∀ count (rules : Fin (count + 1) → Ring.Rules x) keys, Serves (Ring.onceDrawnUnder (J := J.runBy other) P rules keys :) (J.error + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) := by
  obtain ⟨staff, alike, tie, same, is, a, b⟩ := Group.servesUnderPublishedRootsOnce yes formed
  refine ⟨staff, alike, tie, same, is, a, fun some => ?_⟩
  obtain ⟨T, y, k⟩ := b some
  refine ⟨T, y, fun other x P rows nameless => ?_⟩
  have k := k other x P rows nameless; let g := Ring.opensAhead (J := (G.ring staff alike tie same).taking T) formed P y.own
  exact ⟨fun rules => serves g (fineRing x) (takenRing (x := x)) (k.1 rules) turns, fun n rules keys => serves g (fineRing x) (takenRing (x := x)) (k.2 n rules keys) turns⟩

/-! ## Setups beside common roots -/
namespace Joint.Holding
variable {J : Joint} (x : J.Holding)
def bitsLeak := VerifiableInference.bitsLeak (servedSlots ·.2) bitsInTurn x.leak
/-- Each batch at the setup that ran, by this setup's verifier and files. -/
def Accepted (hash : Hash) (view : ServiceView (J.onceInterface.withBits SlotOpening)) : Prop := let files := view.published.1.1
  VerifiableInference.Accepted (Z := Σ i, (J.setup i).Places × (keyedBatches Unit).BatchFile) fileInTurn (fun mode file => (batchIn mode.2 file).map (⟨mode.1, ·⟩))
    (fun batch => (x.staff _).TakenBy (x.own _).2 (x.own _).1 (J.setup _).outer hash (files batch.1).1 (files batch.1).2 batch.2) (fun batch => Provider.SlotTakenBy (J.setup _).outer hash (files batch.1).1 (files batch.1).2 batch.2) view
def opens (formed : J.FormedOnce) : SealedInTurns x.onceSimulator (·.2) :=
  ((Sealed.ahead (I := J.taggedWheel.interface) fun _ => ((Bits.star _ fun (i : Fin J.n) _ => (J.provider i).fewSlots).sealed (star_starts ..)).kept).recast (R := J.addingOnce)
    (leaves (blindBehind (R := stamping) fun _ _ m => (blindStamped (blindUnder (formed.1 m.1).1 _) _).withLinks _ _ m.2) (fun k m => (spareStamped _ _ _ _).withLinks _ (k.2 m.1) m.2) partKept)).graded _
def bitsSimulator (formed : J.FormedOnce) := (x.opens formed).simulator
theorem fine (b) : ∀ told ∈ (x.leak b).support, InOrder told.1.2 := fineLinked (x.staff b.mode.1) _ _ ⟨b.mode.2, b.members⟩
theorem taken (hash below view) (k : x.OnceServed hash below) (shows : Compiler.Bits.Shows () openingAt seatInTurn below view) : x.Accepted hash view := by
  rw [Accepted, (Prod.mk.inj shows.1).2]
  exact Openable.accepted Openable.seatsInTurn (Openable.all (v := ServiceView.without (I := (keyedTurns Unit).all fun i => Option (J.setup i).Places) { below with published := below.published.1 }) fun i => let ⟨_, m, _, within, _, k⟩ := k.1 i; Openable.withLinks within (openable k m)) shows
/-- 4 and 5 with bits, for this holding and for drawn ones with its leak. -/
def ServesWithBitsBy [Lifetime] (formed : J.FormedOnce) (standIn : J.Holding) : Prop := let error := Lifetime.square / 2 ^ 168
  ServesWithBits () openingAt seatInTurn x.onceService J.limits x.OnceServed x.Accepted (standIn.bitsSimulator formed) x.bitsLeak (error + Lifetime.turns / 2 ^ 166) ∧
  ∀ count (drawn : Fin (count + 1) → J.Holding) keys, (∀ c, (drawn c).leak = x.leak) → ServesWithBits () openingAt seatInTurn (Joint.onceDrawnBy drawn keys) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view)
    (fun hash view => ∃ c, (drawn c).Accepted hash view) (standIn.bitsSimulator formed) x.bitsLeak (error + (if keys.isSome then Lifetime.square / 2 ^ 195 else 0) + Lifetime.turns / 2 ^ 166)
theorem withBits [Lifetime] (formed : J.FormedOnce) (standIn : J.Holding) (k : (HoldsInEveryRun x.onceService J.limits x.OnceServed ∧ ZeroKnowledgeBy standIn.onceSimulator x.onceService x.leak J.limits (Lifetime.square / 2 ^ 168)) ∧
    ∀ count (drawn : Fin (count + 1) → J.Holding) keys, (∀ c, (drawn c).leak = x.leak) → HoldsInEveryRun (Joint.onceDrawnBy drawn keys) J.limits (fun hash view => ∃ c, (drawn c).OnceServed hash view) ∧
      ZeroKnowledgeBy standIn.onceSimulator (Joint.onceDrawnBy drawn keys) x.leak J.limits (Lifetime.square / 2 ^ 168 + if keys.isSome then Lifetime.square / 2 ^ 195 else 0)) : x.ServesWithBitsBy formed standIn :=
  ⟨serves _ x.fine x.taken k.1 turns, fun n drawn keys one => serves _ x.fine (fun h u v ⟨c, a⟩ b => ⟨c, (drawn c).taken h u v a b⟩) (k.2 n drawn keys one) turns⟩
end Joint.Holding
/-- **4 and 5 with bits under common roots, with rules of one's own**, fixed or drawn. Any holding stands in. -/
theorem servesUnderRootsWithBits [Lifetime] {J : Joint} (formed : J.FormedOnce) (renews : J.Renews) (room : J.HasRoom) (standIn x : J.Holding) : x.ServesWithBitsBy formed standIn :=
  x.withBits formed standIn (servesUnderRootsOnce formed renews room standIn x)
/-- **For setups beside common roots**, behind the programs' yeses. -/
theorem setupsServeBesideRootsWithBits [Lifetime] {last} (setup : Fin (last + 1) → Setup) (formed : (∀ i, (setup i).FormedOnce) ∧ ∀ i j, PublicFiles.OneIndex (setup i) (setup j)) (plans : _ → Scrolls) (report : _ → Klp.Report)
    (runs : ∀ i, (report i).yes ∧ ∃ pin texts statement tokens veil, (setup i).Read pin texts statement tokens ∧
      Klp.checks (setup i).certificates (setup i).oneTimeNames (setup i).batchNames (plans i) veil statement tokens pin texts = some (report i))
    (twins : Twins (last + 1)) {rooms} (yes : twins.Checked setup plans rooms) (some : yes.Level ∨ ∀ i, Nonempty (setup i).Weights) (budget : _ → LinkBudget)
    (within : ∀ i, (budget i).links ≤ min (report i).links (2 ^ 15) ∧ (budget i).batches ≤ min (report i).serves (yes.served i)) :
    ∃ provider tie same, ((∀ i, (provider i).plans = plans i) ∧ ∀ e, (tie e).root = twins.root e ∧ (tie e).plans = twins.plans e) ∧
    let J : Joint := ⟨_, twins.roots, twins.count, setup, provider, budget, twins.memberOf, twins.rootOf, fun _ => false, tie, twins.maker, twins.makes, same⟩
    (yes.Level → Nonempty J.Holding ∧ ∀ (weights : (setup 0).Weights) (safeguard : ∀ i, (setup i).Safeguard), ∃ x : J.Holding, ∀ i, (x.own i).1.1 = weights.1 ∧ (x.own i).2 = safeguard i) ∧
    ∀ standIn x : J.Holding, x.ServesWithBitsBy formed standIn :=
  let ⟨provider, tie, same, is, a, b⟩ := setupsServeBesideRootsOnce setup formed plans report runs twins yes some budget within
  ⟨provider, tie, same, is, a, fun standIn x => x.withBits _ standIn (b standIn x)⟩
end KL.Final
