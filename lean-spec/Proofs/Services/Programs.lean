-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RequestTaken
import Proofs.Services.Base

/-! What the provider hands out reaches the programs: their yes, the indexers' seals and the last link. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Hash KL.Paths KL.Final KL.Final.OnRequests FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
namespace Carry
theorem below {I : Interface} {D N} {claims : Claims I D} {s : Service I} {limits : Limits I.Mode} {ask piece seat Old} {New : Hash → Record I → Prop} (old : HoldsInEveryRun s limits Old) (room : limits.batches ≤ limits.parts)
    (files : Files s (Named claims limits.admits)) (k : ∀ h u hd, Old h u → New h (recorded u hd)) : Completes (s.withBits ask piece seat) limits claims N New :=
  completes (Bits.holds room old limits.parts) files.withBits fun h _ hd ⟨u, a, b⟩ _ => stripped_eq b ▸ k h u hd a
theorem itemsMono {I : Interface} {D} {claims : Claims I D} {admits admits' view hd} (k : Items claims admits' view hd) (imp : ∀ m l, admits' m l → admits m l) : Items claims admits view hd :=
  fun x m => (k x m).imp_right fun r c e => (r c e).imp fun _ => .imp_left (imp _ _)
theorem pairSays {setup : Setup} {score s w build out log c p m f r client given} (k : PairTakes setup score s w build out log c p m f r client given) : Says setup w s score r given :=
  let ⟨_, _, c, a, b, d, e, _⟩ := k; ⟨c, a, b, d, e⟩
end Carry
open Carry Bits.Proof
variable [Lifetime] (N : Type)
namespace OneSetup
variable {setup : Setup} (provider : Provider setup) {safeguard weights} (routine : Routine setup provider.plans safeguard weights)
/-- **Completeness at the programs.** Behind the kept file and the seal of the indexers' seals, the program says yes to each served request with its score and bits, if the files allow score and temperature, at BLAKE2b, on one copy and with links. -/
theorem programSaysYes {build kept sealed out} (keeps : setup.KeptAs build kept) {places} (made : L sealed = (setup.ownSeals blake2b places).2) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) (log : Bool) :
    let Takes commitment published (batch : setup.Places × (keyedBatches setup.Places).BatchFile) := PairTakes setup (provider.score weights) safeguard weights build out log commitment published batch.1 batch.2.2.1
    (Completes (provider.onceService routine).handsBits provider.limits (claims provider safeguard weights) N fun hash r => hash = blake2b →
      Accepted fileOf (fun places file => some (places, file)) (fun _ => provider.score weights) (Takes r.commitment r.published) (fun _ _ _ => True) r.handed) ∧
    ∀ budget, provider.Renews budget → Completes (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) N fun hash r => hash = blake2b →
      Accepted fileInTurn batchIn (fun _ => provider.score weights) (Takes r.commitment r.published) (fun _ _ _ => True) r.handed :=
  have k := pairSaysYes keeps provider _ _ routine made seals log
  ⟨completes k.1 (FilesAll.files unnamed).withBits fun _ _ _ a items e => accepted (a e) items (tiesAlone fun _ _ _ _ => pairSays),
    fun budget renews => completes (k.2 budget renews) (FilesAll.files unnamed).withBits fun _ _ _ a items e => accepted (a e) items (tiesLinked fun _ _ _ _ => pairSays)⟩
/-- **Tag and seals of each batch are the indexers'**, on one copy and with links. -/
theorem sealsAreTheIndexers : (Completes (provider.onceService routine).handsBits provider.limits (claims provider safeguard weights) N fun hash r => ∀ shown ∈ r.turns, shown.2.1.1 = setup.ownSeals hash shown.1) ∧
    ∀ budget, Completes (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) N fun hash r =>
      ∀ shown ∈ r.turns, ∀ file, shown.2.1 = some (.inl file) → ∃ places ∈ shown.1, file.1 = setup.ownSeals hash places :=
  have k := Once.sealsAreTheIndexers provider routine
  ⟨below k.1 ((fewAlone provider).1.trans (fewAlone provider).2.2) (FilesAll.files unnamed) fun _ _ _ => id, fun budget => below (k.2 budget) (turns.1.trans turns.2.2) (FilesAll.files unnamed) fun _ _ _ => id⟩
/-- **A batch brings the last link.** -/
theorem batchBringsTheLastLink (formed : setup.FormedOnce) (budget) (renews : provider.Renews budget) :
    Completes (provider.onceServiceWithLinks routine budget).handsBitsInTurns provider.limitsWithLinks (claimsWithLinks provider safeguard weights) N fun _ r => ∃ first ∈ r.published.head?,
      ∀ turn places file own more, r.turns[turn]? = some (some places, some (.inl file), own :: more) → ∀ link ∈ r.linkBefore turn,
        ∃ last ∈ link.head?, (besideSetup (first.weights, first.safeguardWeights) { file.2.1 with client := [] }).2 = (some last.weights, some last.safeguardWeights) :=
  below (Once.batchBringsTheLastLink formed provider _ _ routine budget renews) (turns.1.trans turns.2.2) (FilesAll.files unnamed) fun _ _ _ => id
end OneSetup
namespace OneSet
variable {kinds} {rooms : Rooms kinds} (provider : rooms.Provider) {safeguard weights} (routine : Rooms.Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) (budget : LinkBudget)
include picks
/-- **Completeness at the programs for a set**, on the file of the key that ran. -/
theorem programSaysYes (formed : rooms.FormedOnce) {build : rooms.Room → String} {kept sealed out : rooms.Room → ByteArray} (log : Bool)
    (keeps : ∀ room, (rooms.setup room).KeptAs (build room) (kept room)) (made : ∀ m : rooms.Places, L (sealed m.1) = (rooms.ownSeals blake2b m).2)
    (seals : ∀ room, Entry.sealingAll (build room) (blake false (kept room)) (kept room) (sealed room) = some (out room)) :
    Completes (Service.handsBitsInTurns (provider.onceService routine budget)) provider.limits (claims provider safeguard weights) N fun hash r => hash = blake2b →
      Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (provider.score weights ·.1.1) (fun batch => let room := batch.1.1
        PairTakes (rooms.setup room) (provider.score weights room) (safeguard.at room) (weights.at room) (build room) (out room) log r.commitment r.published batch.1.2 batch.2.2.1) (fun _ _ _ => True) r.handed :=
  completes (pairSaysYes_forRooms formed provider routine picks budget log keeps made seals) ((FilesAll.files routes).underRule _).withBits fun _ _ _ a items e =>
    accepted (a e) (itemsMono items fitting) (tiesRooms fun _ _ _ _ => pairSays)
theorem sealsAreTheIndexers : Completes (Service.handsBitsInTurns (provider.onceService routine budget)) provider.limits (claims provider safeguard weights) N fun hash r =>
    ∀ shown ∈ r.asRun.turns, ∀ file, shown.2.1 = some (.inl file) → ∃ places ∈ shown.1, file.1 = rooms.ownSeals hash places :=
  below (Rooms.Once.sealsAreTheIndexers provider routine picks budget) (turns.1.trans turns.2.2) ((FilesAll.files routes).underRule _) fun _ _ _ => id
end OneSet
end TwoParty
