-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import KL.FinalSixRun
import Proofs.Services.RingBase
import Proofs.Services.Sets

/-! Several sets: tries, held work, returns, requests that are shown later, and the forms behind the programs' yeses. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Paths KL.Final KL.Withheld FlashProve FlashProve.Compiler VerifiableInference Beside
namespace Carry
theorem heldByOneSet {I : Interface} {A B C D : Type} (N W : Type) {ask piece seat} {S : ServiceSimulator I A B} {ok served} {bit : B → ℕ → C} (opens : Bits.Sealed S ask piece seat ok served bit (2 ^ 24)) (g : Reads I.Mode D A C) (most : ℕ) :
    ∃ simulator : ℕ → BitsSimulator (holding I W) N (Option D), ∀ {claims : Claims I D} {limits Old New T leak n} {services : Fin (n + 1) → Service I} {ε}, Tells claims g served bit leak → WithheldWithBits served bit opens limits Old T leak services ε →
      Carries claims limits.admits ask piece seat Old New → (∀ c, FilesAll (services c) (Named claims limits.admits)) → limits.batches = most → ServesWithHeldWork New ask piece seat limits claims simulator services ε :=
  ⟨_, fun a b c d e => servesWithHeldWork a b c d e⟩
variable [Lifetime] {J : Beside} (x : J.Secrets) {P N W : Type} {S : ServiceSimulator (face J P) (Told J) (Option (List ℕ))} (opens : SealedInTurns S (·.2.2)) (others : J.Others) {Old : Hash → ServiceView (face J P) → Prop} {New : Hash → Record (face J P) → Prop}
abbrev triedReads (J : Beside) (P : Type) := Reads.passed (I := face J P) (A := Told J) (M' := J.interface.Mode × Bool) (setReads J) (some ·.1)
abbrev trySimulator (N : Type) : BitsSimulator (trying (face J P)) N (Option J.interface.Mode) := Carry.bitsSimulator (I := trying (face J P)) (triedReads J P) (slotsIf (servedSlots ·.2.2)) opens.tried.simulator Lifetime.turns N
variable (carries : Carries (I := face J P) (Sets.claimsOn (J := J.runBy others) x P :) (FittingIn (J := J.runBy others) x :) () openingAt seatInTurn Old New) (asked : (J.runBy others).WhereAsked) (r : Routines (J := J.runBy others) x)
include carries asked
theorem carriesKept : Carries (I := face J P) (Sets.claimsOn (J := J.runBy others) x P :) (fun m l => J.tryLimits.admits m l ∧ r.Keeps m l) () openingAt seatInTurn Old New := carries.mono (keptIn (J := J.runBy others) x asked r)
theorem carriesTried : Carries (I := trying (face J P)) (Claims.tried (I := face J P) (Sets.claimsOn (J := J.runBy others) x P :) r.Keeps) (J.tryLimits.admits ·.1) () openingAt (·.bind seatInTurn)
    (fun h view => DropsOnly (I := face J P) (J.runBy others).AtFirst view ∧ Old h (whatLeft view)) (ServedByTries New (J.runBy others).AtFirst) := (carriesKept x others carries asked r).tried
theorem stepTries {s : Service (face J P)} {attempt T ε may} (named : FilesAll s (Named (Sets.claimsOn (J := J.runBy others) x P :) J.tryLimits.admits)) (t : Tries s attempt J.tryLimits.admits r.Keeps) (keys) :
    let s := Service.underRule endRule <| fromKeys keys <| byTries s attempt
    TriesWithBits (I := face J P) (servedSlots ·.2.2) bitsInTurn opens J.tryLimits Old T (leak (J := J.runBy others) x :) may r.Keeps s ε →
      ServesByTries New () openingAt seatInTurn J.tryLimits (Sets.claimsOn (J := J.runBy others) x P :) may r.Keeps (trySimulator opens N) s ε :=
  fun k => servesByTries (tellsBy x others) k (carriesKept x others carries asked r) (((named.tried t).files.fromKeys _).underRule _)
end Carry
open Carry
attribute [local irreducible] ServesByTries ServesWithHeldWork TriesWithBits WithheldWithBits Carry.Tells Carry.Carries HidesLaterBy ZeroKnowledgeLaterWithBits
namespace Sets
section
variable [Lifetime] {J : Beside} (N : Type) (formed : J.FormedOnce) (room : J.HasRoom) (standIn : J.StandIn)
include formed room standIn
/-- **With tries of programs that may refuse a batch.** -/
theorem triesServe : ∃ simulator : BitsSimulator (trying J.keyedInterface) N (Option J.interface.Mode), ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others; K.WhereAsked → ∀ routines : Routines (J := K) x, routines.Fit →
    let Serves service error := ServesByTries (I := J.keyedInterface) (Served (J := K) x :) () openingAt seatInTurn J.tryLimits (claims (J := K) x :) K.AtFirst routines.Keeps simulator service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries routines.onceUnruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries routines.onceUnruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  ⟨trySimulator (standIn.opens formed) N, fun others x asked r fit => have k := triesServeWithBits formed room standIn asked r fit
    have c {a T ε may} := stepTries (N := N) x (standIn.opens formed) others (carriesSets (J := J.runBy others) x) asked r (s := r.onceUnruled) (attempt := a) (T := T) (ε := ε) (may := may) (namedKeying (J := J.runBy others) x)
    ⟨fun a t => c t none (k.1 a t), fun even keys => c (testsIn (J := J.runBy others) x r even (I := J.keyedInterface)) _ (k.2 even keys)⟩⟩
/-- **The same on sealed files.** -/
theorem triesServeSealedFiles (sealer : RandomizedOracleAlgorithm J.Seal) (few : sealer.QueryBound (2 ^ 32)) : ∃ simulator : BitsSimulator (trying (J.keyedInterface.also J.Seal)) N (Option J.interface.Mode),
    ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others; K.WhereAsked → ∀ routines : Routines (J := K) x, routines.Fit → let unruled := routines.sealedOnceUnruled sealer
    let Serves service error := ServesByTries (I := J.keyedInterface.also J.Seal) (ServedSealed (J := K) x sealer :) () openingAt seatInTurn J.tryLimits (sealedClaims (J := K) x :) K.AtFirst routines.Keeps simulator service (error + Lifetime.turns / 2 ^ 166)
    (∀ attempt, Tries unruled attempt J.tryLimits.admits routines.Keeps → Serves ((byTries _ attempt).underRule endRule) J.onceError) ∧
    ((∀ kit, (routines kit).Even) → ∀ keys, Serves (Service.underRule endRule <| fromKeys (some keys) <| byTries unruled (inFull _ routines.test)) (J.onceError + Lifetime.square / 2 ^ 195)) :=
  ⟨trySimulator (sealedOpens formed standIn sealer) N, fun others x asked r fit => have k := triesServeSealedFilesWithBits formed room standIn asked r fit sealer few
    have c {a T ε may} := stepTries (N := N) x (sealedOpens formed standIn sealer) others (carriesSealedSets (J := J.runBy others) x sealer) asked r (s := r.sealedOnceUnruled sealer) (attempt := a) (T := T) (ε := ε) (may := may) (namedKeying (J := J.runBy others) x)
    ⟨fun a t => c t none (k.1 a t), fun even keys => c (testsIn (J := J.runBy others) x r even (I := J.keyedInterface.also J.Seal)) _ (k.2 even keys)⟩⟩
/-- **With held work.** -/
theorem serveWithHeldWork (W : Type) : ∃ simulator : ℕ → BitsSimulator (holding J.keyedInterface W) N (Option J.interface.Mode), ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
    ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) →
      ServesWithHeldWork (I := J.keyedInterface) (Served (J := K) x :) () openingAt seatInTurn J.limits (claims (J := K) x :) simulator (fun c => (routines c).onceUnruled) J.onceError :=
  (heldByOneSet (I := face J J.keyedInterface.Published) N W (standIn.opens formed) (setReads J) Lifetime.turns).imp fun _ u others x _ r fit => u (tellsBy x others) (withheldWithBits formed room standIn r fit) (carriesBy x others (carriesSets (J := J.runBy others) x)) (fun _ => namedKeying (J := J.runBy others) x) rfl
/-- **With tries and held work.** -/
theorem triesServeWithHeldWork (W : Type) : ∃ simulator : ℕ → BitsSimulator (holding (trying J.keyedInterface) W) N (Option (Option J.interface.Mode)), ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others; K.WhereAsked →
    ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → (∀ c, (routines c).Keeps = (routines 0).Keeps) →
    let Serves (attempt : ∀ c, Attempt (routines c).onceUnruled) := ServesWithHeldWork (I := trying J.keyedInterface) (ServedByTries (I := J.keyedInterface) (Served (J := K) x :) K.AtFirst) () openingAt (·.bind seatInTurn) (triedLimits J.tryLimits)
      (Claims.tried (I := J.keyedInterface) (claims (J := K) x :) (routines 0).Keeps) simulator (fun c => byTries (routines c).onceUnruled (attempt c)) J.onceError
    (∀ attempt, (∀ c, Tries (routines c).onceUnruled (attempt c) J.tryLimits.admits (routines 0).Keeps ∧ (byTries (routines c).onceUnruled (attempt c)).AsksAtMost (2 ^ 72) (2 ^ 55) 0) → Serves attempt) ∧
    ((∀ c kit, (routines c kit).Even) → Serves fun c => inFull _ (routines c).test) :=
  (heldByOneSet (I := trying (face J J.keyedInterface.Published)) N W (standIn.opens formed).tried (triedReads J _) Lifetime.turns).imp fun _ u others x asked n r fit alike => have k := triesWithheldWithBits formed room standIn asked r fit alike
    have c := carriesTried (P := J.keyedInterface.Published) x others (carriesSets (J := J.runBy others) x) asked (r 0); have d := (tellsBy (P := J.keyedInterface.Published) x others).tried (r 0).Keeps
    have f {i a} (t : Tries (I := face J _) (r i).onceUnruled a J.tryLimits.admits (r 0).Keeps) := FilesAll.tried (claims := (claimsOn (J := J.runBy others) x _ :)) (namedKeying (J := J.runBy others) x) t
    ⟨fun a t => u d (k.1 a t) c (fun i => f (t i).1) rfl,
      fun even => u d (k.2 even) c (fun i => f (alike i ▸ testsIn (J := J.runBy others) x (r i) (even i) (I := J.keyedInterface))) rfl⟩
/-- **After returns** to earlier states, without later calls. A return before one set's link needs all others on the same copy. -/
theorem serveAfterReturns : ∃ simulator : BitsSimulator J.keyedInterface N J.interface.Mode, ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
    ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ back keys,
      Serves (I := J.keyedInterface) (Service.underRule endRule <| fromKeys keys <| drawnService fun c => putBack (Service.handsBitsInTurns (routines c).onceUnruled) (routines c).bitsMarks back) { J.limits with parts := 0 }
        (claims (J := K) x :) (Served (J := K) x :) simulator (J.onceError + Lifetime.turns / 2 ^ 166 + price keys) :=
  ⟨setSimulator (standIn.opens formed) N, fun others x _ r fit back keys => have k := restoredWithBits formed room standIn r fit back keys
    ⟨Carries.completes (I := face J _) (limits := { J.limits with parts := 0 }) (carriesBy x others (carriesSets (J := J.runBy others) x)) k.1
      (.keyed (fun c => (FilesAll.withBits (s := (r c).onceUnruled) (namedKeying (J := J.runBy others) x)).putBack.files) keys), hidesBy (I := face J _) (S := (standIn.opens formed).simulator) k.2 (tellsBy x others)⟩⟩
/-- **Zero knowledge where requests are shown later**, on files as they are and on sealed ones. -/
theorem hideWhenShownLater :
    (∃ simulator : LaterSimulator J.keyedInterface N J.interface.Mode, ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
      let Hides (service : Service J.keyedInterface) error := HidesLaterBy (Service.handsBitsInTurns service) J.limits (claims (J := K) x :) simulator (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ routines : Routines (J := K) x, routines.Fit → Hides routines.onceService J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ keys,
        Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).onceUnruled) (J.onceError + price keys)) ∧
    ∀ sealer : RandomizedOracleAlgorithm J.Seal, sealer.QueryBound (2 ^ 32) → ∃ simulator : LaterSimulator (J.keyedInterface.also J.Seal) N J.interface.Mode, ∀ (others : J.Others) (x : J.Secrets), let K := J.runBy others
      let Hides (service : Service (J.keyedInterface.also J.Seal)) error := HidesLaterBy (Service.handsBitsInTurns service) J.limits (sealedClaims (J := K) x :) simulator (error + Lifetime.turns / 2 ^ 166 + 1 / 2 ^ 192)
      (∀ routines : Routines (J := K) x, routines.Fit → Hides (routines.sealedOnceService sealer) J.onceError) ∧ ∀ count (routines : Fin (count + 1) → Routines (J := K) x), (∀ c, (routines c).Fit) → ∀ keys,
        Hides (Service.underRule endRule <| fromKeys keys <| drawnService fun c => (routines c).sealedOnceUnruled sealer) (J.onceError + price keys) :=
  ⟨⟨_, fun others x => have k := zeroKnowledgeLaterWithBits (others := others) (x := x) formed room standIn; ⟨fun r p => laterIn x (k.1 r p), fun n r p keys => laterIn x (k.2 n r p keys)⟩⟩,
    fun sealer few => ⟨_, fun others x => have k := zeroKnowledgeLaterWithBitsForSealedFiles (others := others) (x := x) formed room standIn sealer few; ⟨fun r p => laterIn x (k.1 r p), fun n r p keys => laterIn x (k.2 n r p keys)⟩⟩⟩
end
/-- **Sets on one commitment are a ring too**: the same checks, with more files at the start. -/
theorem isRing {J : Beside} (tables : J.Tables) (ties) (x : (J.ring tables ties).circle.Secrets) : let R := J.ring tables ties
    (R.FormedOnce → J.FormedOnce) ∧ R.making = J.making ∧ ∀ hash r, TwoParty.Ring.Served x hash r ↔
      Served x.own hash ⟨r.commitment, r.published.1.1, r.turns, r.handed⟩ ∧ R.circle.BondsPassOnce hash r.published.1 r.published.2 :=
  ⟨(·.1), rfl, fun _ _ => ⟨fun ⟨⟨⟨⟨a, d⟩, b⟩, c⟩, e⟩ => ⟨⟨⟨⟨a, d⟩, c⟩, e⟩, b⟩, fun ⟨⟨⟨⟨a, d⟩, c⟩, e⟩, b⟩ => ⟨⟨⟨⟨a, d⟩, b⟩, c⟩, e⟩⟩⟩

/-! ## Behind the programs' yeses -/
open Klp.Rooms KL.Main KL.Bond VerifiableInference.WithLinks CommitAndProve
open OnRequest (Request)
variable [Lifetime] (N : Type)
/-- **Sealed sets**: seats, weights and teams exist; completeness and zero knowledge hold for all routines that fit, and all teams give commit-and-prove arguments. -/
def ServeSealed (J : Beside) (formed : J.FormedOnce) (sealer : DeterministicOracleAlgorithm J.Seal) (asks : ℕ) : Prop :=
  ((∀ kit, ∃ seat, (J.site kit).provider.toStaff.Seats seat) ∧ Nonempty J.Weights ∧ J.HasTeams ∧ ∃ teams : J.Teams, teams.Cover) ∧ let step := sealer.asExperimentStep
    (∃ simulator : BitsSimulator (J.keyedInterface.also J.Seal) N J.interface.Mode, ∀ (others : J.Others) (secrets : J.Secrets) (routines : Routines (J := J.runBy others) secrets), routines.Fit →
      Serves (I := J.keyedInterface.also J.Seal) (Service.handsBitsInTurns (routines.sealedOnceService step)) J.limits (sealedClaims (J := J.runBy others) secrets :) (ServedSealed (J := J.runBy others) secrets step :) simulator (J.onceError + Lifetime.turns / 2 ^ 166)) ∧
    ∃ standIn : J.StandIn, ∀ teams : J.Teams,
      let With {X : Type} (P : Placing (Final.Sets.Places J.sets) X Unit) := IsZKCPArgWhereTaken (requestRelation P.key P.request) (teams.Takes P) (teams.sealedArgumentOn sealer P)
        (bothExtracted (Final.Sets.sealedExtractor J.sets) J.sealedSafeguards fun _ => ()) (standIn.simulatorOn (makingAfter step) (fun y => stamped y.1 y.2) stampsUnder P (Beside.Proof.formedOfOnce formed))
      let error committerQueries proverQueries := OnRequests.errorForBrought J.last (committerQueries + proverQueries + asks) 1
      With (X := Final.Sets.Places J.sets × Request) (.alone (·.1) (·.2) fun _ => 0) (fun _ _ => True) 0 error (onFirstCopies J J.onceError) ∧
      With (X := (Final.Sets.Places J.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) (InTurns (·.1.1.1) (·.2) (J.site · |>.budget)) 0 error (withOpeningsOnCopies J.onceError J.links)
attribute [local irreducible] Serves ServesWithBits in
theorem _root_.TwoParty.Carry.serveSealed {J : Beside} {formed sealer asks} (k : J.ServesSealedOnRequests formed sealer asks) : ServeSealed N J formed sealer asks :=
  let ⟨a, s, b, c⟩ := k; ⟨a, ⟨setSimulator (sealedOpens formed s sealer.asExperimentStep) N, fun others x r fit =>
    stepSets x _ others (carriesSealedSets (J := J.runBy others) x _) (b others x r fit) ((namedKeying (J := J.runBy others) x).files.underRule _)⟩, s, c⟩
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links)))
  (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Final.Sets.Kept sets) (masters : Masters sets (lines · 0))
include lined fit batches yes free kept
/-- **Completeness and zero knowledge for several sets as they are served.** One simulator serves all providers on the plans and all routines that fit. -/
theorem serveBehindTheChecks (formed : ∀ kit, (sets kit).FormedOnce) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    (Nonempty J.Weights ∧ J.HasTeams) ∧ ∃ simulator : BitsSimulator J.keyedInterface N J.interface.Mode, ∀ (others : J.Others) (secrets : J.Secrets) (routines : Routines (J := J.runBy others) secrets), routines.Fit →
      Serves (I := J.keyedInterface) (Service.handsBitsInTurns routines.onceService) J.limits (claims (J := J.runBy others) secrets :) (Served (J := J.runBy others) secrets :) simulator (J.onceError + Lifetime.turns / 2 ^ 166) := by
  obtain ⟨staff, alike, planned, ⟨-, room, -, ⟨standIn⟩, some⟩, teams, -⟩ := checkedOnMasters sets lined fit budget batches yes free kept masters
  refine ⟨staff, alike, planned, ?_⟩
  intro J
  exact ⟨⟨some, teams⟩, (serve (J := J) N formed room standIn).imp fun _ k o x => (k o x).1.1⟩
variable (serves : ∀ kit, 0 < (budget kit).batches) (formed : Final.Sets.AllFormedOnce sets) (unlisted : ∀ kit room, ((sets kit).setup room).Unlisted) (read : ∀ kit, (sets kit).Read)
  (parts : ∀ i j, masters.of i = masters.of j → ((sets i).setup 0).part ((read i).statement 0) = ((sets j).setup 0).part ((read j).statement 0))
include serves unlisted parts
/-- **Sealed sets on one text.** -/
theorem sealedOnMasters (text : Final.Sets.OneText read) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    ServeSealed N J formed.2.1 (onceSealing (J := J) read) ((last + 1) * 2218) :=
  let ⟨staff, same, a, b⟩ := sealedOnMastersOnRequests sets lined fit budget batches serves yes free kept formed unlisted read masters parts text; ⟨staff, same, a, serveSealed N b⟩
end Sets
end TwoParty
