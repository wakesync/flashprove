-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOlder.lean: lemmas: 4 and 5 for batches, and shapes that look alike, in the older game of a service (Library/Face/Service). One adversary holds the requests of all corrupted clients and may ask for the opening of a slot, which is the check without texts; a watcher is this adversary without requests. The limits at the heads of KL/FinalTop and of its sections hold. The last lines name further forms.
Definitions: KL/FinalOnceServe, BitsGame and FinalBits (the service, which hands each client the opening of its bits). -/
import KL.FinalAll
import KL.FinalBitsListed
import KL.FinalBitsAlike
import KL.FinalShownGives
import KL.RequestTakenSpec
import KL.FinalBondOnce
import KL.FinalBitsBegun
import KL.FinalBitsHalls
import KL.FinalBitsJoin
import KL.FinalBitsKeys
import KL.FinalBitsRoots
import KL.FinalBitsLists
import KL.FinalBitsReturns
import KL.FinalBitsMore
import KL.FinalBitsCourtLater
import KL.FinalBitsOneTable
import KL.FinalBitsCompiled
namespace KL.Final.Older
open KL.Klv hiding turns
open KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open Quick.Run (L)
open scoped ENNReal Classical
section
open KL.Keyed
variable [Lifetime]
/-- **The provider of the step below the single theorem is the service under 4 and 5**, before bits are handed out. The draw of places is the definition Moves.argument, and that both open the bits alike isn't stated. Their service makes the indexes of the commit proofs, is then its service within the budget, adds the openings and scores the requests. Each routine is some rule's at its own secrets. For a set: Keyed.Once.Rooms.provider_isTheService. -/
theorem provider_isTheService {pp : Keyed.OneSetup.PublicParameters} (passes : pp.Passes) (other : Final.Provider passes.setup) (same : other.plans = pp.plans) (weights safeguard) :
    (∀ (rule : Keyed.OneSetup.Rule passes) budget, other.onceServiceWithLinks (same ▸ rule.routine weights safeguard) budget = let step := passes.setup.stamping
      (((Service.after (I := turnsAt (pp.files.Places × Tag)) step.run fun made => ((Keyed.Once.OneSetup.provider rule made).service weights safeguard).within budget).recast (Setup.addingBehindLinked step fun _ => id)).grading
        (pp.files.kernel.scores other.firstClass weights)).underRule endRule) ∧
    ∀ routine : Routine passes.setup pp.plans safeguard weights, ∃ rule : Keyed.OneSetup.Rule passes, rule.routine weights safeguard = routine :=
  Keyed.Once.OneSetup.provider_isTheService other same weights safeguard
end
section
variable {setup : Setup} (formed : setup.FormedOnce)
include formed
/-- **4.** The defined provider hands each served client the opening of its slot, and opens single slots at an ask. In every run within the limits, on one copy and with links, with any routine whose tables meet the rules and the plans' promises at its own secrets, the verifier accepts each served request with its score, if the files allow score and temperature, and with the bits that the provider names, which are right (taken_iff), and each asked slot as a committed request, with the bits that its opening shows.
The provider names the first valid of all 42 scores, which 5 tells. It is accepted only if score and temperature are listed; no provider that scores within a shorter list is stated here.
Under the indexers' seals: klv seal's tests take them (Once.honestSealPasses; the batch's if its rows don't read the code's points, Keyed.honestSealPasses), and don't show that a seal is that one; klv's yeses to these files: Once.sealTakesTheIndexers, OnRequests.pairSaysYes (requests, not asked slots). A request that isn't well formed gets no file; no receipt is stated.
For all weights in the format; that a real model is in it only a commit proof shows. -/
theorem completeness [Lifetime] (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (routine : Routine setup provider.plans safeguard weights) :
    (HoldsInEveryRun (provider.onceService routine).handsBits provider.limits fun hash view =>
      provider.Accepted safeguard weights hash view ∧ ∃ batches, provider.OnceServed safeguard weights hash batches ∧ Bits.Shows () openingAt seatOf batches view) ∧
    ∀ budget, provider.Renews budget → HoldsInEveryRun (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks fun hash view =>
      provider.AcceptedWithLinks safeguard weights hash view ∧ ∃ turns, provider.OnceServedWithLinks budget safeguard weights hash turns ∧ Bits.Shows () openingAt seatInTurn turns view :=
  have k := Once.servesWithBits formed provider provider rfl safeguard weights routine; ⟨k.1.1, fun budget renews => (k.2 budget renews).1⟩
/-- 4 accepts a request only if the files list the provider's first valid score for it, which follows the weights. Where all 42 scores are listed, the verifier accepts each served request whose temperature the files take. For sets and roots: Rooms.Once.acceptsWhereAllListed and its kin. -/
theorem completeness_whereAllListed [Lifetime] (all : setup.ListsAll) (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights) (routine : Routine setup provider.plans safeguard weights) :
    HoldsInEveryRun (provider.onceService routine).handsBits provider.limits (provider.AllAccepted safeguard weights) ∧
    ∀ budget, provider.Renews budget → HoldsInEveryRun (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (provider.AllAcceptedWithLinks safeguard weights) :=
  Once.acceptsWhereAllListed formed all provider safeguard weights routine
omit formed in
/-- What is accepted in 4: the verifier is that of 1. -/
theorem taken_iff (provider : Provider setup) (safeguard weights hash commitment published batch member client opening named) :
    provider.TakenBy safeguard weights setup.outer hash commitment published batch member client (opening, named) ↔ ∃ first ∈ published.head?, ∃ score ∈ provider.score weights member, ∃ bits ∈ named,
      setup.IsVerdict weights safeguard (score :: member.prompt) member.output bits ∧ (setup.allows (score :: member.prompt) → (setup.requestVerifier.verify (commitment, first.safeguardCommitment) ⟨score :: member.prompt, member.output, bits⟩
        (setup.sealing.proofOf first batch.1 batch.2.1 { batch.2.2.1 with client }, opening)).evaluate hash = true) := Iff.rfl
/-- **5.** Verifiers that hold any of the requests learn plans, budget, places, their scores, their numbers in the batch and their bits, and the bits of each slot that they ask for, when they ask; nothing else, within the limits, on one copy and with links. An ask may name any slot and tells its bits, also of honest, empty or refused numbers (shared slots: the neighbour's). Whom the service answers isn't in the game.
The simulators are those of any stand-in on the same plans; Setup.standIn names one by setup and plans. The error is 2^-147 or 2^-146, plus 2^-151, on one copy, and with links 2^-134 or 2^-132, plus 2^-144, at 2^22 turns. -/
theorem zeroKnowledge [Lifetime] (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (safeguard : setup.Safeguard) (weights : setup.Weights) (routine : Routine setup provider.plans safeguard weights) :
    ZeroKnowledgeBy (standIn.bitsSimulator formed) (provider.onceService routine).handsBits (provider.bitsLeak safeguard weights) provider.limits (keyedHidingError setup + 1 / 2 ^ 151) ∧
    ∀ budget, provider.Renews budget → ZeroKnowledgeBy (standIn.bitsSimulatorWithLinks formed budget) (provider.onceServiceWithLinks routine budget).handsBitsInTurns (provider.bitsLeakWithLinks safeguard weights) provider.limitsWithLinks
      (keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166) :=
  have k := Once.servesWithBits formed standIn provider samePlans safeguard weights routine; ⟨k.1.2, fun budget renews => (k.2 budget renews).2⟩
/-- With links, the simulator answers an ask from the bits of the asked slot alone. -/
theorem simulator_readsTheAskedSlot (standIn : Provider setup) (budget state turn slot told told') (same : told slot = told' slot) :
    (standIn.bitsSimulatorWithLinks formed budget).part state turn slot told = (standIn.bitsSimulatorWithLinks formed budget).part state turn slot told' :=
  congrArg (ServiceSimulator.part (ServiceSimulator.extend ..) state turn slot) same
/-- **Shapes in a class look alike.** Each of the usual shapes has weights (the least of each family, where the key pins no value and lays all kinds in two or more layers, else none; a list: listedShapesAreCommitted), and any two providers on the same plans look alike to watchers, and to clients with equal scores, numbers and own bits; with asks, at equal bits in all slots. Bits that differ between models tell them apart. For a set: Rooms.Once.shapesLookAlikeWithBits. -/
theorem shapesLookAlike [Lifetime] (provider : Provider setup) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0) :
    Listed setup depth dial ∧ ∀ other : Provider setup, other.plans = provider.plans → ∀ safeguard safeguard' weights weights' (routine : Routine setup provider.plans safeguard weights) (routine' : Routine setup other.plans safeguard' weights'),
      (let service := (provider.onceService routine).handsBits; let service' := (other.onceService routine').handsBits; let error := keyedHidingError setup + 1 / 2 ^ 151
        AlikeWithBits service service' (provider.bitsLeak safeguard weights) (other.bitsLeak safeguard' weights') provider.limits (error + error) ∧
        AlikeToWatchers service service' { provider.limits with parts := 0 } { provider.limits with parts := 0 } (error + error)) ∧
      ∀ budget, provider.Renews budget → let service := (provider.onceServiceWithLinks routine budget).handsBitsInTurns; let service' := (other.onceServiceWithLinks routine' budget).handsBitsInTurns
        let error := keyedHidingErrorWithLinks setup + Lifetime.turns / 2 ^ 166
        AlikeWithBits service service' (provider.bitsLeakWithLinks safeguard weights) (other.bitsLeakWithLinks safeguard' weights') provider.limitsWithLinks (error + error) ∧
        AlikeToWatchers service service' { provider.limitsWithLinks with parts := 0 } { provider.limitsWithLinks with parts := 0 } (error + error) :=
  Once.shapesLookAlikeWithBits formed provider isClass unfixed
end
section
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.FormedOnce)
include formed
/-- **4 and 5 for a set**, by the simulator of any staff on the same plans; scores as in 4. The pick of a length key may follow the secrets and all texts of the batch, and is told. With tries in the service's order: Rooms.Once.triesServeWithBits. -/
theorem serving_forRooms [Lifetime] (provider : rooms.Provider) (standIn : rooms.Staff) (samePlans : standIn.plans = provider.plans) (budget) (renews : provider.Renews budget) {safeguard weights}
    (routine : Rooms.Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) :
    ServesWithBits () openingAt seatInTurn (provider.onceService routine budget) provider.limits (provider.OnceServed budget safeguard weights) (provider.Accepted safeguard weights)
      (standIn.bitsSimulator formed budget) (provider.bitsLeak safeguard weights) (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47) + Lifetime.turns / 2 ^ 166) :=
  (Rooms.Once.routinesServeWithBits formed provider standIn samePlans budget renews).1 routine picks
end
section
open Beside Klp.Rooms
variable [Lifetime] {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links)))
  (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (masters : Masters sets (lines · 0))
include lined fit batches yes free kept
/-- **4 and 5 for several sets as they are served**, behind klv's keep of each key, klr's yeses on each set and klr beside, short of a collision among the kept files. Sealed files have the form (Top.formed_forRooms).
One simulator serves all providers on the plans and all routines that fit; scores as in 4. Set, length key and places of a batch show. The pick of a length key may follow the secrets and all texts of the batch, and is told; on one bit see Rooms.pickIsOneBit. The error is J.onceError (Beside.onceError_le) and the price of the openings. -/
theorem serving_forKits (formed : ∀ kit, (sets kit).FormedOnce) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    (Nonempty J.Weights ∧ J.HasTeams) ∧ ∃ standIn : J.StandIn, ∀ (others : J.Others) (secrets : J.Secrets) (routines : Routines (J := J.runBy others) secrets), routines.Fit →
      ServesWithBits (I := J.keyedInterface) () openingAt seatInTurn routines.onceService J.limits (OnceServed (J := J.runBy others) secrets) (Beside.Accepted (J := J.runBy others) secrets)
        (bitsSimulator (J := J) standIn.secrets formed standIn.tables) (Beside.bitsLeak (J := J.runBy others) secrets) (J.onceError + Lifetime.turns / 2 ^ 166) := by
  obtain ⟨staff, alike, planned, ⟨-, room, -, ⟨standIn⟩, some⟩, teams, -⟩ := checkedOnMasters sets lined fit budget batches yes free kept masters
  refine ⟨staff, alike, planned, ?_⟩
  intro J
  exact ⟨⟨some, teams⟩, standIn, fun _ _ => (routinesServeWithBits (J := J) formed room standIn).1⟩
end
end KL.Final.Older
#print axioms KL.Final.Older.provider_isTheService
#print axioms KL.Final.Older.completeness
#print axioms KL.Final.Older.completeness_whereAllListed
#print axioms KL.Final.Older.taken_iff
#print axioms KL.Final.Older.zeroKnowledge
#print axioms KL.Final.Older.simulator_readsTheAskedSlot
#print axioms KL.Final.Older.shapesLookAlike
#print axioms KL.Final.Older.serving_forRooms
#print axioms KL.Final.Older.serving_forKits
#print axioms KL.Final.Ring.Again.withheld
#print axioms KL.Final.withheldUnderRootsOnce
#print axioms KL.Final.Keys.Once.Serve.served
#print axioms VerifiableInference.Beginning.build_view
#print axioms KL.Final.Once.servesWithBits
#print axioms KL.Final.Once.drawnServesWithBits
#print axioms KL.Final.Once.servesSealedFilesWithBits
#print axioms KL.Final.Rooms.Once.routinesServeWithBits
#print axioms KL.Final.Rooms.Once.sealed_routinesServeWithBits
#print axioms KL.Final.Beside.routinesServeWithBits
#print axioms KL.Final.Beside.routinesServeSealedFilesWithBits
#print axioms KL.Final.Ring.rulesServeWithBits
#print axioms KL.Final.Once.lookAlikeWithBits
#print axioms KL.Final.Once.drawn_lookAlikeWithBits
#print axioms KL.Final.Once.shapesLookAlikeWithBits
#print axioms KL.Final.Rooms.Once.lookAlikeWithBits
#print axioms KL.Final.Rooms.Once.alikeToWatchersWithBits
#print axioms KL.Final.Rooms.Once.shapesLookAlikeWithBits
#print axioms KL.Final.Beside.routinesLookAlikeWithBits
#print axioms KL.Final.Ring.rulesLookAlikeWithBits
#print axioms KL.Final.Beside.servesBegunWithBits
#print axioms KL.Final.Ring.rulesServeBegunWithBits
#print axioms KL.Final.Ring.rulesLookAlikeBegunWithBits
#print axioms KL.Final.Group.servesBegunBesideRootsWithBits
#print axioms KL.Final.Ring.Again.servesWithBits
#print axioms KL.Final.Ring.Again.servesLaterWithBits
#print axioms KL.Final.once_servesAsCompiledWithBits
#print axioms KL.Final.once_servesFromTheOracleProofWithBits
#print axioms KL.Final.Beside.serveWithBits
#print axioms KL.Final.Court.rulesServeWithBits
#print axioms KL.Final.Court.rulesLookAlikeWithBits
#print axioms KL.Final.Bench.servesWithBits
#print axioms KL.Final.Bench.lookAlikeWithBits
#print axioms KL.Final.Court.zeroKnowledgeLaterWithBits
#print axioms KL.Final.Halls.crewsServeWithBits
#print axioms KL.Final.Halls.crewsLookAlikeWithBits
#print axioms KL.Final.Once.withheldWithBits
#print axioms KL.Final.Rooms.Once.withheldWithBits
#print axioms KL.Final.Rooms.Once.triesServeWithBits
#print axioms KL.Final.Rooms.Once.triesWithheldWithBits
#print axioms KL.Final.Beside.withheldWithBits
#print axioms KL.Final.Beside.triesServeWithBits
#print axioms KL.Final.Beside.triesServeSealedFilesWithBits
#print axioms KL.Final.Beside.triesWithheldWithBits
#print axioms KL.Final.Ring.withheldWithBits
#print axioms KL.Final.Ring.rulesTryWithBits
#print axioms KL.Final.Group.triesBesideRootsWithBits
#print axioms KL.Final.Joining.routinesServeWithBits
#print axioms KL.Final.Joining.triesServeWithBits
#print axioms KL.Final.Joining.Roots.rootedWithBits
#print axioms KL.Final.Branching.servesWithBits
#print axioms KL.Final.Judge.servesWithBits
#print axioms KL.Final.Judge.servesAloneWithBits
#print axioms KL.Final.Judge.lookAlikeWithBits
#print axioms KL.Final.Sets.Keeper.servesWithBits
#print axioms KL.Final.Sets.Keeper.servesWithBitsAndLinks
#print axioms KL.Final.Keys.Once.routinesServeWithBits
#print axioms KL.Final.Once.zeroKnowledgeLaterWithBits
#print axioms KL.Final.Once.zeroKnowledgeLaterWithBitsForSealedFiles
#print axioms KL.Final.Rooms.Once.zeroKnowledgeLaterWithBits
#print axioms KL.Final.Rooms.Once.zeroKnowledgeLaterWithBitsForSealedFiles
#print axioms KL.Final.Beside.zeroKnowledgeLaterWithBits
#print axioms KL.Final.Beside.zeroKnowledgeLaterWithBitsForSealedFiles
#print axioms KL.Final.Ring.zeroKnowledgeLaterWithBits
#print axioms KL.Final.Ring.zeroKnowledgeLaterWithBitsBegun
#print axioms KL.Final.Group.hidesLaterWithBits
#print axioms KL.Final.Once.acceptsWhereAllListed
#print axioms KL.Final.Rooms.Once.acceptsWhereAllListed
#print axioms KL.Final.Beside.acceptsWhereAllListed
#print axioms KL.Final.Ring.acceptsWhereAllListed
#print axioms KL.Final.Once.scoresAndBitsTellLittle
#print axioms KL.Final.Once.listsAreCompleteWithBits
#print axioms KL.Final.Rooms.Once.listsAreCompleteWithBits
#print axioms KL.Final.Once.zeroKnowledgeWithBits_sealsShown
#print axioms KL.Final.Once.checkWithoutTexts_hides
#print axioms KL.Final.refusedGetsNoOpening
#print axioms KL.Final.Once.notesWithBits
#print axioms KL.Final.Rooms.Once.zeroKnowledgeWithBits_sealsShown
#print axioms KL.Final.Beside.shapesLookAlikeWithBits
#print axioms KL.Final.Group.servesBesideRootsWithBits
#print axioms KL.Final.Group.shapesLookAlikeWithBits
#print axioms KL.Final.Beside.servesOnOneTableWithBits
#print axioms KL.Final.Ring.servesOnOneTableWithBits
#print axioms KL.Final.withheldUnderRootsWithBits
#print axioms KL.Final.Sets.Keeper.lookAlikeWithBits
#print axioms KL.Final.Sets.Keeper.lookAlikeWithBitsAndLinks
#print axioms KL.Final.Bits.Proof.returns
#print axioms KL.Final.Once.restoredWithBits
#print axioms KL.Final.Once.restoredWithLinksAndBits
#print axioms KL.Final.Rooms.Once.restoredWithBits
#print axioms KL.Final.Beside.restoredWithBits
#print axioms KL.Final.Ring.published_servesWithBits
#print axioms KL.Final.Ring.published_servesWithBitsAtAnyWeights
#print axioms KL.Final.Ring.published_lookAlikeWithBits
#print axioms KL.Final.Group.servesUnderPublishedRootsWithBits
#print axioms KL.Final.servesUnderRootsWithBits
#print axioms KL.Final.setupsServeBesideRootsWithBits
#print axioms KL.Final.Once.bondsServeAndHide
#print axioms KL.Final.Joining.Roots.Proof.found
#print axioms KL.Final.Joining.Proof.adopted
#print axioms KL.Final.Joining.Proof.found
#print axioms KL.Final.Joining.Proof.wrappedReaching
#print axioms KL.Final.Judge.completeness
#print axioms KL.Final.Sets.Proof.behindFirst
#print axioms KL.Final.Bench.onceServes
#print axioms KL.Final.Beside.isRingOnce
#print axioms KL.Final.Once.Proof.drawnClosed
#print axioms KL.Final.Once.sealsAreTheIndexers
#print axioms KL.Final.Once.notesForTheRefused
#print axioms KL.Final.Rooms.Once.sealsAreTheIndexers
#print axioms KL.Final.Once.batchBringsTheLastLink
#print axioms VerifiableInference.Coming.build_view
#print axioms KL.Final.Ring.Once.served
#print axioms KL.Final.Ring.Once.hidden
#print axioms KL.Final.laterGivesAtOnce
#print axioms KL.Final.Six.roomsHide
#print axioms KL.Final.Six.hidesRooted
#print axioms KL.Final.Beside.sealedOnMastersOnRequests
#print axioms FlashProve.Compiler.Bits.holds
#print axioms FlashProve.Compiler.Bits.Sealed.hides
#print axioms KL.Bond.serves
#print axioms KL.IndexedIop.Layout.served_ofIop
#print axioms KL.IndexedIop.Layout.completeness_ofIop
#print axioms KL.IndexedIop.Layout.completeness
#print axioms KL.IndexedIop.Layout.zeroKnowledge
#print axioms KL.IndexedIop.Layout.zeroKnowledge_ofIop
#print axioms KL.IndexedIop.Layout.hidden_ofIop
#print axioms KL.IndexedIop.Onces.completeness
#print axioms KL.IndexedIop.Onces.zeroKnowledge
#print axioms KL.Keyed.Ring.slotsOf
#print axioms KL.Final.OnRequests.pairSaysYes
#print axioms KL.Final.OnRequests.pairSaysYes_forRooms
#print axioms KL.Final.Once.nothingBeyondShown
#print axioms KL.Final.Rooms.Once.nothingBeyondShown
#print axioms KL.Final.OnRequests.keptText_readsAlike
#print axioms KL.Final.OnRequests.yes_withTheKeptText
