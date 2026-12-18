-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Services.Rings

/-! The statements for sets under roots, and for groups of sets behind the programs' yeses. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final FlashProve FlashProve.Compiler VerifiableInference TwoParty.Carry
open Final.Ring (Rules Tied)
namespace Ring
variable (N : Type) {J : Final.Ring} [Lifetime] (formed : J.FormedOnce)
section
variable (room : J.HasRoom) {standIn : J.circle.Secrets} (quiet : standIn.Quiet)
include formed room quiet
section
variable (stands : Tied standIn)
include stands
/-- **Completeness and zero knowledge under roots**, begun at once, or with sets, roots and twins that are made at any turn. -/
theorem rulesServe : (∃ simulator : BitsSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), RulesServe x simulator J.error) ∧
    ∃ simulator : BitsSimulator J.onceInterfaceBegun N (Option (Ran J)), ∀ other (x : (J.runBy other).circle.Secrets), RulesServeBegun x simulator J.error :=
  ⟨⟨ringSimulator N (Final.Ring.bitsSimulator standIn formed), fun _ x => Carry.rulesServe x (fun _ _ _ _ => rfl) (Final.Ring.rulesServeWithBits formed room quiet stands)⟩,
    begunSimulator N (Final.Ring.bitsSimulatorBegun formed standIn), fun _ x => Carry.rulesServeBegun x (fun _ _ _ _ => rfl) (Final.Ring.rulesServeBegunWithBits formed room quiet stands)⟩
/-- **Zero knowledge where requests are shown later.** -/
theorem rulesHideLater : (∃ simulator : LaterSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), RulesHideLater x simulator J.error) ∧
    ∃ simulator : LaterSimulator J.onceInterfaceBegun N (Option (Ran J)), ∀ other (x : (J.runBy other).circle.Secrets), RulesHideLaterBegun x simulator J.error :=
  ⟨⟨simulator (Final.Ring.showingOnce formed standIn).byAsk (laterReading (I := J.onceInterface) Option.isSome (fun _ => id) (ringReads J).bit (·.bind (·.score))) Lifetime.turns N,
      fun _ x => Carry.rulesHideLater x (Final.Ring.zeroKnowledgeLaterWithBits formed room quiet stands)⟩,
    simulator (Final.Ring.showingBegun formed standIn).byAsk (laterReading (I := J.onceInterfaceBegun) Option.isSome (fun _ => id) (Reads.passed (I := J.onceInterface) (ringReads J) Sum.getLeft?).bit (·.bind (·.score))) Lifetime.turns N,
      fun _ x => Carry.rulesHideLaterBegun x (Final.Ring.zeroKnowledgeLaterWithBitsBegun formed room quiet stands)⟩
/-- **Secrets look alike at equal instances.** -/
theorem rulesLookAlike {other other'} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets} (rules : Rules x) (rules' : Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    Alike (I := J.onceInterface) (Service.handsBitsInTurns rules.onceService) (Service.handsBitsInTurns rules'.onceService) J.circle.limits (claims x :) (claims x' :) N (error + error) ∧
    Alike (I := J.onceInterfaceBegun) (Service.handsBitsInTurns rules.onceServiceBegun) (Service.handsBitsInTurns rules'.onceServiceBegun) J.limitsBegun (claimsBegun x :) (claimsBegun x' :) N (error + error) :=
  let ⟨⟨_, a⟩, _, b⟩ := rulesServe N formed room quiet stands; ⟨Hides.lookAlike ((a _ x).1 rules).2 ((a _ x').1 rules').2, Hides.lookAlike ((b _ x).1 rules).2 ((b _ x').1 rules').2⟩
/-- **With held work.** -/
theorem servesWithHeldWork (W : Type) : ∃ simulator : ℕ → BitsSimulator (Withheld.holding J.onceInterface W) N (Option (Ran J)), ∀ other (x : (J.runBy other).circle.Secrets) count (rules : Fin (count + 1) → Rules x),
    ServesWithHeldWork (I := J.onceInterface) (Served x :) () openingAt seatInTurn J.circle.limits (claims x :) simulator (fun c => (rules c).onceUnruled) J.error :=
  (heldByOne (I := J.onceInterface) N W (ringReads J) (Final.Ring.opensOnce formed standIn) J.circle.limits).imp fun _ k _ x _ rules =>
    k (Final.Ring.withheldWithBits formed room quiet stands rules) (by exact tellsRing x) (by exact carriesRing x) fun _ => by exact ringFiles x
/-- **With tries of programs that may refuse a batch.** -/
theorem rulesTry : ∃ simulator : BitsSimulator (trying J.onceInterface) N (Option (Ran J)), ∀ other, (J.runBy other).WhereAsked → ∀ (x : (J.runBy other).circle.Secrets) (rules : Rules x), TriesServe rules simulator :=
  ⟨bitsSimulator (I := trying J.onceInterface) (Reads.passed (I := J.onceInterface) (ringReads J) (some ·.1)) (slotsIf (servedSlots ·.2.2)) (Final.Ring.opensOnce formed standIn).tried.simulator Lifetime.turns N,
    fun _ asked _ rules => triesServe asked (Final.Ring.rulesTryWithBits formed room quiet stands asked rules)⟩
/-- **Completeness where all scores are listed.** -/
theorem acceptsWhereAllListed (all : ∀ i room, ((J.site i).rooms.setup room).ListsAll) {other} {x : (J.runBy other).circle.Secrets} (rules : Rules x) :
    Completes (I := J.onceInterface) (Service.handsBitsInTurns rules.onceService) J.circle.limits (claims x :) N (AllAccepted x :) :=
  let ⟨⟨_, a⟩, _⟩ := rulesServe N formed room quiet stands; fun h n k z v m => (((a _ x).1 rules).1 h n k z v m).imp_right (ringAllAccepted x all)
end
/-- **On one table**, begun at once or at any turn. -/
theorem servesOnOneTable (plain : J.Plain) (stands : Final.Ring.OneTable standIn) : ∃ (simulator : BitsSimulator J.onceInterface N (Ran J)) (begun : BitsSimulator J.onceInterfaceBegun N (Option (Ran J))),
    ∀ other (x : (J.runBy other).circle.Secrets) (one : Final.Ring.OneTable x) routine picks hand rows, let rules := Final.Ring.Plain.rules (J := J.runBy other) plain one routine picks hand rows
      ServesBy x simulator rules.onceService J.error ∧ ServesBegunBy x begun rules.onceServiceBegun J.error :=
  ⟨ringSimulator N (Final.Ring.bitsSimulator standIn formed), begunSimulator N (Final.Ring.bitsSimulatorBegun formed standIn), fun _ x one a b c d =>
    have k := Final.Ring.servesOnOneTableWithBits formed room quiet plain stands one a b c d
    ⟨serves k.1 (tellsRing x :) (carriesRing x :) ((ringFiles x).files.underRule _), serves k.2 ((tellsRing x).coming :) ((carriesRing x).came :) ((begunFiles x).files.underRule _)⟩⟩
end
variable (room : J.HasOpenRoom) {P : J.Published} (nameless : P.Nameless)
include formed room nameless
/-- **Under published roots**, given idle secrets that are tied and have the roots' rows, or idle secrets that fit together. The simulator has the roots' rows, tables and draws. -/
theorem published_serves (some : (∃ standIn : J.circle.Secrets, Final.Ring.Idle standIn.own ∧ Tied standIn ∧ standIn.rows = P.rows) ∨ ∃ own : ∀ i, (J.site i).member.Secrets, Final.Ring.Idle own ∧ Final.Ring.Together own) :
    ∃ simulator : BitsSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), x.rows = P.rows → RulesServeUnder x P simulator J.error :=
  some.elim (fun ⟨y, a, b, c⟩ => ⟨ringSimulator N (Final.Ring.bitsSimulatorUnder formed P y), fun _ x rows => rulesServeUnder x (fun _ _ _ _ => rfl) (Final.Ring.published_servesWithBits formed room rows nameless a b c)⟩)
    fun ⟨y, a, b⟩ => ⟨ringSimulator N (Final.Ring.bitsSimulatorAhead formed P y), fun _ x rows => rulesServeUnder x (fun _ _ _ _ => rfl) (Final.Ring.published_servesWithBitsAtAnyWeights formed room rows nameless a b)⟩
/-- **Any two safeguards look alike** at equal instances. -/
theorem published_lookAlike {own : ∀ i, (J.site i).member.Secrets} (idle : Final.Ring.Idle own) (stands : Final.Ring.Together own) {other other'} {x : (J.runBy other).circle.Secrets} {x' : (J.runBy other').circle.Secrets}
    (rows : x.rows = P.rows) (rows' : x'.rows = P.rows) (rules : Rules x) (rules' : Rules x') : let error := J.error + Lifetime.turns / 2 ^ 166
    Alike (I := J.onceInterface) (rules.onceServiceUnder P).handsBitsInTurns (rules'.onceServiceUnder P).handsBitsInTurns J.circle.limits (claims x :) (claims x' :) N (error + error) :=
  let ⟨_, a⟩ := published_serves N formed room nameless (.inr ⟨own, idle, stands⟩); Hides.lookAlike ((a _ x rows).1 rules).2 ((a _ x' rows').1 rules').2
end Ring

namespace Group
open _root_.TwoParty.Ring
variable (N : Type) {G : Final.Group} [Lifetime] (yes : G.Checked) (formed : (∀ kit, (G.sets kit).FormedOnce) ∧ ∀ kit other, PublicFiles.OneIndex ((G.sets kit).setup 0) ((G.sets other).setup 0))
include formed
/-- **Completeness and zero knowledge for a group of sets beside common roots.** -/
theorem servesBesideRoots : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → (∃ tables, Nonempty (J.taking tables).circle.Secrets) ∧ ∃ simulator : BitsSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), RulesServe x simulator J.error) :=
  let ⟨staff, like, tie, same, is, a, b⟩ := Final.Group.servesBesideRootsWithBits yes formed
  ⟨staff, like, tie, same, is, a, fun some => let ⟨_, y, k⟩ := b some; ⟨⟨_, ⟨y⟩⟩, ringSimulator N (Final.Ring.bitsSimulator y formed :), fun o x => Carry.rulesServe x (fun _ _ _ _ => rfl) (k o x)⟩⟩
/-- **Begun at any turn.** -/
theorem servesBegunBesideRoots : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → (∃ tables, Nonempty (J.taking tables).circle.Secrets) ∧ ∃ simulator : BitsSimulator J.onceInterfaceBegun N (Option (Ran J)), ∀ other (x : (J.runBy other).circle.Secrets), RulesServeBegun x simulator J.error) :=
  let ⟨staff, like, tie, same, is, a, b⟩ := Final.Group.servesBegunBesideRootsWithBits yes formed
  ⟨staff, like, tie, same, is, a, fun some => let ⟨T, y, k⟩ := b some
    ⟨⟨T, ⟨y⟩⟩, begunSimulator N (Final.Ring.bitsSimulatorBegun (J := (G.ring staff like tie same).taking T) formed y :), fun o x => Carry.rulesServeBegun x (fun _ _ _ _ => rfl) (k o x)⟩⟩
/-- **With tries of programs that may refuse a batch.** Some secrets keep every admitted try. -/
theorem triesBesideRoots : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → ∀ (weights : (G.sets 0).Weights) (safeguard : ∀ kit, (G.sets kit).Safeguard), (∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1) →
      ∃ other : J.Other, (J.runBy other).WhereAsked ∧ ∃ x : (J.runBy other).circle.Secrets, Nonempty (Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → ∃ tables, ∃ (standIn : (J.taking tables).circle.Secrets) (simulator : BitsSimulator (trying J.onceInterface) N (Option (Ran J))),
      ∀ other : J.Other, (J.runBy other).WhereAsked → ∀ (x : (J.runBy other).circle.Secrets) (rules : Rules x),
      TriesServe rules simulator ∧ ∃ own : Rules standIn, own.Even ∧ ∀ asked requests, J.tryLimits.admits asked requests → own.Keeps asked requests) :=
  let ⟨staff, like, tie, same, is, a, b⟩ := Final.Group.triesBesideRootsWithBits yes formed
  ⟨staff, like, tie, same, is, a, fun some => let ⟨T, y, k⟩ := b some; let J := G.ring staff like tie same
    ⟨T, y, bitsSimulator (I := trying J.onceInterface) (Reads.passed (I := J.onceInterface) (ringReads J) (Option.some ·.1)) (slotsIf (servedSlots ·.2.2)) ((Final.Ring.opensOnce (J := J.taking T) formed y).tried.simulator :) Lifetime.turns N,
      fun o asked x r => (k o asked x r).imp_left (triesServe asked)⟩⟩
/-- **Zero knowledge where requests are shown later.** -/
theorem hidesLater : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → (∃ tables, Nonempty (J.taking tables).circle.Secrets) ∧ ∃ simulator : LaterSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), RulesHideLater x simulator J.error :=
  let ⟨staff, like, tie, same, is, b⟩ := Final.Group.hidesLaterWithBits yes formed
  ⟨staff, like, tie, same, is, fun some => let ⟨T, y, k⟩ := b some; let J := G.ring staff like tie same
    ⟨⟨T, ⟨y⟩⟩, simulator ((Final.Ring.showingOnce (J := J.taking T) formed y).byAsk :) (laterReading (I := J.onceInterface) Option.isSome (fun _ => id) (ringReads J).bit (·.bind (·.score))) Lifetime.turns N, fun o x => Carry.rulesHideLater x (k o x)⟩⟩
/-- **Under published roots.** The simulator has the roots' rows, tables and draws. -/
theorem servesUnderPublishedRoots : ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (yes.rooted.Level → G.Apart → let Common (safeguard : ∀ kit, (G.sets kit).Safeguard) := ∀ kit, (safeguard kit).1 = (safeguard (G.keeper kit)).1
      (∃ safeguard, Common safeguard) ∧ ∀ (weights : (G.sets 0).Weights) safeguard, Common safeguard → ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), (Nonempty (Rules x) ∧ ∃ P : J.Published, x.rows = P.rows) ∧ ∀ kit, (x.own kit).1.1 = weights.1 ∧ (x.own kit).2 = safeguard kit) ∧
    (yes.rooted.Level ∨ (∀ kit room, ¬G.first kit room) ∧ J.Held → (∃ tables, Nonempty (J.taking tables).circle.Secrets) ∧ ∀ P : J.Published, P.Nameless →
      ∃ simulator : BitsSimulator J.onceInterface N (Ran J), ∀ other (x : (J.runBy other).circle.Secrets), x.rows = P.rows → RulesServeUnder x P simulator J.error) :=
  let ⟨staff, like, tie, same, is, a, b⟩ := Final.Group.servesUnderPublishedRootsWithBits yes formed
  ⟨staff, like, tie, same, is, a, fun some => let ⟨T, y, k⟩ := b some
    ⟨⟨T, ⟨y⟩⟩, fun P nameless => ⟨ringSimulator N (Final.Ring.bitsSimulatorAhead (J := (G.ring staff like tie same).taking T) formed P y.own :), fun o x rows => rulesServeUnder x (fun _ _ _ _ => rfl) (k o x P rows nameless)⟩⟩⟩
/-- **The class of shapes beside common roots.** Where each batch is proved under the key asked for, a turn declares only that key. -/
theorem shapesLookAlike (level : yes.rooted.Level) (apart : G.Apart) {depth dial} (isClass : ((G.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((G.sets 0).setup 0).Unfixed 0) :
    Listed ((G.sets 0).setup 0) depth dial ∧ ∃ staff alike tie same, G.Runs staff tie ∧ let J := G.ring staff alike tie same
    (∀ weights : (G.sets 0).Weights, ∃ (other : J.Other) (x : (J.runBy other).circle.Secrets), Nonempty (Rules x) ∧ ∀ kit, (x.own kit).1.1 = weights.1) ∧
    (∀ (other other' : J.Other) (x : (J.runBy other).circle.Secrets) (x' : (J.runBy other').circle.Secrets) (rules : Rules x) (rules' : Rules x'), let error := J.error + Lifetime.turns / 2 ^ 166
      Alike (I := J.onceInterface) (Service.handsBitsInTurns rules.onceService) (Service.handsBitsInTurns rules'.onceService) J.circle.limits (claims x :) (claims x' :) N (error + error)) ∧
    ∀ (other : J.Other) (x : (J.runBy other).circle.Secrets), (∀ kit, ((J.runBy other).site kit).AsAsked) → ∀ asked requests, (claims x).declared asked requests = asked := by
  obtain ⟨staff, alike, tie, same, is, a, b⟩ := servesBesideRoots N yes formed
  obtain ⟨⟨g, common⟩, all⟩ := a level apart; obtain ⟨-, _, k⟩ := b (.inl level)
  exact ⟨(Final.Group.shapesLookAlikeWithBits yes formed level apart isClass unfixed).1, staff, alike, tie, same, is, fun w => let ⟨o, x, u, v⟩ := all w g common; ⟨o, x, u, fun i => (v i).1⟩,
    fun o o' x x' r r' => Hides.lookAlike ((k o x).1 r).2 ((k o' x').1 r').2, fun _ x => ringAsked x⟩
end Group
end TwoParty
