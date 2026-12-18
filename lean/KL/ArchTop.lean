-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchTop.lean: the single theorem in the definition of KL/ArchNotion: seven steps, a commit key for the model and one for the block of safeguards, a verifier key for each length, score and bits in the request, a provider that counts and declines, links on top. Built, not claimed: no run rests on it.
The errors are those of KL/FinalTop. They are over a random hash function; inputs, files, plans and an honest provider's data and rules are fixed before it. Picks after queries: KL/ArchPickedAll and ArchPickedMore (all four, at larger errors), ArchPickedTop (completeness and hiding).
Limits. Those at the heads of KL/FinalTop and KL/ArchRequestTop and in the doc strings of FinalTop's six forms hold, but that the provider counts and bits are always given. All four are under the indexer's seals, and no program shows that a seal is that one; under other seals, and on digests alone, only soundness is stated (soundUnderAnySeals, KL/RequestDigests).
One block is committed, also if it has no private field; a spec without safeguards gets no keys. With kits that block is the family of their safeguards. Both commitments come from one draw. The rule on commit keys is shown here for one key, rooms and any keys under a split planner, which is a premise, and not for kits, shared commitments and roots; each generator of KL/Derive is split for rooms (KL/DeriveSound, DeriveTop); that the shipped one is such a generator isn't proved, but left to tests.
A verifier key holds both commit keys in full, so it names them by construction; every step reads the public files; no size is stated. The relation is the files', and may follow the key: bits are those of the key's room, and kits may differ in function.
The public files under a key's name, not the key, tell the spec: digests of the model block, the constraints block without its judges and the key's text, the listed scores, and the relation in the spec's terms. A root names no text.
Score and temperature are tested against the list in the room's files; the rooms of a kit list the same (Top.roomsAllowAlike). A proof names its places in the batch, drawn by a public law. With groups each has its own N; N for all keys together is stated where links serve all keys.
Against the proposal: a commitment includes its file's head; the indexer draws no coins; the planner picks what spec and parameters leave open; links are ours; a reply without a listed score gets no proof, which isn't hidden here.
Provider, indexer and the law of the places are definitions, to which no program is tied; the verifier is tied to klv pair below. Definitions: KL/ArchNotion, ArchScheme, ArchRequestScheme, ArchFromKeyed. -/
import KL.ArchSpec
import KL.ArchRequestTies
import KL.ArchRequestMet
import KL.ArchRunsTop
import KL.ArchBatchSharedTop
import KL.ArchBatchAnyTop
noncomputable section
open scoped ENNReal Classical
namespace KL.Arch.Steps
open KL.Klv hiding turns
open KL.Main KL.Hash KL.Final FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Architecture CommitAndProve.Architecture.FromKeyed
open KL.Keyed.Top (CutAtHeads cutAtHeads proofOfFiles)
open KL.Keyed.Once (OnceAccepts)
open Quick.Run (L)
variable [Lifetime]

/-! ## The seven steps with N requests under all keys, the same with links; the public files under a key's name tell the spec, and the relation is the spec's -/

/-- **One length, one key**, for every planner, all rules and every law of the places. Nothing is declared as shown. -/
theorem isArgument (planner rules placings) : let X := forASetup planner rules placings; let Admits spec par := Keyed.Once.OneSetup.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp _ => stated pp.files) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, Admits spec par → OneSetup.HoldsAsTheSpec OneSetup.alone (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans passes.requests.2.2) (Top.isPreprocessingArgument planner rules placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.2) k, k, tells_forASetup _ planner⟩
/-- **A key for each length**, over one commitment to each part. Rooms whose programs may refuse take no request: their proofs are sound, and no provider that tries them is covered here. -/
theorem isArgument_forRooms (planner rule placings) : let X := forRooms planner rule placings; let Admits spec par := Keyed.Once.Rooms.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, Admits spec par → Rooms.HoldsAsTheSpec Rooms.alone (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans (passes.requests.2.trans (min_le_right ..))) (Top.isPreprocessingArgument_forRooms planner rule placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.trans (min_le_right ..)) k, k, tells_forRooms _ planner⟩
/-- **Any number of keys**, all fixed before the hash function. The prover indexes for each request, and the proof brings tag and seal, which the verifier checks. -/
theorem isArgument_forAnyKeys (planner rule placings) : let X := forAnyKeys planner rule placings; let Admits spec par := Keyed.Once.Any.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp name => stated (pp.publicFiles name)) (fun pp name spec => NamesDigests (spec name.1) (pp.par.texts name.1)) ∧
      ∀ spec par, Admits spec par → Any.HoldsAsTheSpec Any.alone (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans (passes.requests.2.trans (min_le_right ..))) (Top.isPreprocessingArgument_forAnyKeys planner rule placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.trans (min_le_right ..)) k, k, tells_forAnyKeys _ planner⟩
/-- **Kits with one count**: several sets of rooms on one commitment to the model, up to 16 safeguards and 32 rooms. The verifier checks the commit proofs of all kits. -/
theorem isArgument_forKits {copies : ℕ} (planner) (rule : Keyed.SeveralKits.Rule copies) (placings) : let X := forKits planner rule placings; let Admits spec par := Keyed.Once.Kits.Passes copies (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Kits.HoldsAsTheSpec (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => (passes.each 0).requests.1.trans passes.turns.1) (Top.isPreprocessingArgument_forKits planner rule placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.turns.1) k, k, tells_forKits planner⟩
/-- The first three for the provider that draws tables and slot, fills its batch and hashes its draws from keys. -/
theorem asRun (planner) {seatings} (runs : Keyed.AsRun.OneSetup.Runs seatings) (placings) : let X := forASetupAsRun planner runs placings; let Admits spec par := Keyed.Once.OneSetup.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp _ => stated pp.files) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, Admits spec par → OneSetup.HoldsAsTheSpec OneSetup.among (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans passes.requests.2.2) (Top.asRun planner runs placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.2) k, k, tells_forASetup _ planner⟩
/-- For rooms. -/
theorem asRun_forRooms (planner) {seatings} (runs : Keyed.AsRun.Rooms.Runs seatings) (placings) : let X := forRoomsAsRun planner runs placings; let Admits spec par := Keyed.Once.Rooms.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated (pp.room room)) (fun pp _ spec => NamesDigests spec pp.par.text) ∧
      ∀ spec par, Admits spec par → Rooms.HoldsAsTheSpec Rooms.among (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans (passes.requests.2.trans (min_le_right ..))) (Top.asRun_forRooms planner runs placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.trans (min_le_right ..)) k, k, tells_forRooms _ planner⟩
/-- For any keys. -/
theorem asRun_forAnyKeys (planner) {seatings} (runs : Keyed.AsRun.Any.Runs seatings) (placings) : let X := forAnyKeysAsRun planner runs placings; let Admits spec par := Keyed.Once.Any.Passes (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1
    (X.withoutLinks (·.par.requests)).IsSecure Admits X.extractor X.simulator 0 ε ε ζ ∧ X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp name => stated (pp.publicFiles name)) (fun pp name spec => NamesDigests (spec name.1) (pp.par.texts name.1)) ∧
      ∀ spec par, Admits spec par → Any.HoldsAsTheSpec Any.among (X.derive spec par) :=
  have k := oneGroup_isSecure (fun _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ passes => passes.requests.1.trans (passes.requests.2.trans (min_le_right ..))) (Top.asRun_forAnyKeys planner runs placings)
  ⟨oneGroup_withoutLinks (fun _ _ => few_or_refuses fun passes => passes.requests.2.trans (min_le_right ..)) k, k, tells_forAnyKeys _ planner⟩

/-! ## Groups of keys with their own counts. One bit a request is declared as shown. -/

/-- **Kits that share a commitment**, begun together in one state. Each kit is a group. The bit tells whether a first try was kept; it may follow data and request, and the asker can steer it. The premise on it can always be met (Top.bitsExist).
Each proof brings its kit's commit proofs, and step 5 checks the kits whose files are given. Where no kit finds a master's safeguard the extractor puts any, so binding doesn't give that each kit's block is well formed; the games on digests extract the key's own (Top.pair_isInTheGame). -/
theorem isArgument_forSharedCommitments {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Shared.relation pp).showing (bit pp)) (kept pp)) :
    let X := forSharedCommitments provider planner placings bit; let Admits spec par := Keyed.InOrder.OwnCounts.Passes copies order (X.derive spec par); let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1
    X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated ((pp.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Shared.HoldsAsTheSpec bit (X.derive spec par) :=
  ⟨byKey_isSecure (fun _ _ => rfl) (Top.isPreprocessingArgument_forSharedCommitments provider planner placings bit even).1, tells_forSharedCommitments bit planner order⟩
/-- **The same under a pinned root**, at about twice the error: the model's commitment is the root, and a verifier reads one kit and its twin. Proofs, step 5 and the extractor are as above; on digests: KL/RequestRootDigests. -/
theorem isArgument_underAPinnedRoot {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (planner placings bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Rooted.relation pp).showing (bit pp)) (kept pp)) :
    let X := underAPinnedRoot provider planner placings bit; let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (X.derive spec par); let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1
    X.IsSecure Admits 0 ε ε ζ ∧ TellsTheSpec X.derive Admits (fun pp room => stated ((pp.kits.kit room.1).room room.2)) (fun pp room (spec : List Dsl.Files) told => ∃ own ∈ spec[room.1.1]?, NamesDigests own (pp.kits.kit room.1).par.text told) ∧
      ∀ spec par, Admits spec par → Rooted.HoldsAsTheSpec bit (X.derive spec par) :=
  ⟨byKey_isSecure (fun _ _ => rfl) (Top.isPreprocessingArgument_underAPinnedRoot provider planner placings bit even).1, tells_underAPinnedRoot bit planner order⟩

/-! ## The rule on commit keys, and several runs of the indexer. Limits: KL/ArchRunsTop. -/

/-- **The rule.** If the files of each commit program follow from its block and the parameters of the commitment (Split), then so do commit key, openings, step 5 and extractor, whatever the other constraints and lengths. -/
theorem oneCommitKey : (∀ planner rules placings, Split planner (block commitFields) → let X := forASetup planner rules placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => Keyed.Once.OneSetup.Passes (X.derive spec par)) (block commitFields)) ∧
    (∀ planner rule placings, OfRooms.Split planner (block commitFields) → let X := forRooms planner rule placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => Keyed.Once.Rooms.Passes (X.derive spec par)) (block commitFields)) ∧
    ∀ planner rule placings, OfKeys.Split planner (OfKeys.block commitFields) → let X := forAnyKeys planner rule placings
      OneCommitKey X.derive X.argument X.extractor (fun spec par => Keyed.Once.Any.Passes (X.derive spec par)) (OfKeys.block commitFields) := ruleOnCommitKeys
/-- **Several runs over one commitment**: binding and soundness for rooms and for any keys, and all four with one N for up to 16 runs. klv's hold by side and join play the game on digests: KL/ArchRunsProgram. -/
theorem overRuns : type_of% (@OfRooms.overRuns _) ∧ type_of% (@OfKeys.overRuns _) ∧ type_of% (@OneCopy.overRuns _) := ⟨@OfRooms.overRuns _, @OfKeys.overRuns _, @OneCopy.overRuns _⟩

/-! ## Batches, as an extension (KL/ArchBatch). Limits: KL/ArchBatchTop, ArchBatchSharedTop. -/

/-- **One proof serves several clients**, each checks its own request, and the simulator reads the requests of corrupted clients alone, which must hold, and the law's table of places, any function of all requests (kits: a bit too); at the errors above. One request in a batch is the case of one client. -/
theorem inBatches : (type_of% (@InBatches.isSecure _) ∧ type_of% (@InBatches.isSecure_forRooms _) ∧ type_of% (@InBatches.isSecure_forAnyKeys _) ∧ type_of% (@InBatches.isSecure_forSharedCommitments _) ∧ type_of% (@InBatches.isSecure_underAPinnedRoot _)) ∧
    type_of% (@InBatches.oneClient _) ∧ type_of% (@InBatches.sameVerifier _) :=
  ⟨⟨@InBatches.isSecure _, @InBatches.isSecure_forRooms _, @InBatches.isSecure_forAnyKeys _, @InBatches.isSecure_forSharedCommitments _, @InBatches.isSecure_underAPinnedRoot _⟩, @InBatches.oneClient _, @InBatches.sameVerifier _⟩

/-! ## The verifier. With BLAKE2b for the oracle, steps 5 and 7 answer as klv pair. Further ties: KL/ArchRequestTies, by linkedOf_accepts and linkedOfOne_accepts. -/

attribute [local irreducible] blake2b
/-- **One key.** On the indexer's seals and a well-formed request the verifier's answer is that of klv pair. -/
theorem accepts_eq_program {pp} (passes : Keyed.Once.OneSetup.Passes pp) (planner rules placings) : let X := forASetup planner rules placings
    let B := linkedOfOne (OneSetup.keyed (rules pp passes.toPasses) (placings pp passes.toPasses)) pp.par.requests pp.par.links Lifetime.turns
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    (X.links pp).argument (X.group pp) = B ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ sealed tag, pp.files.OnceTags (L sealed) tag → ∀ commitment blockCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer pp.files tag sealed (commitment, blockCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ pp.files.readPlaces bytes, L sealed = pp.files.outer.pack places made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → pp.files.WellFormed x.text x.reply →
      let (model, block, link) := cutAtHeads pp.files commitment blockCommitment shared links
      (B.accepts (keys.2 ()).2 (two model.1 block.1) (two model.2 block.2) (some x) (.inr (link, places, proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨keys, a, b⟩ := Top.acceptsAll_eq_program passes rules placings
  obtain ⟨own, c, d⟩ := linkedOfOne_accepts pp.par.requests pp.par.links Lifetime.turns a
  exact ⟨congrArg (linkedOfOne · _ _ _) (Top.acceptsAll_eq_onceVerifier passes rules placings).1, own, c, fun sealed tag e cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit =>
    (congrArg (·.run blake2b) (d ..)).trans (b sealed tag e cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit)⟩
/-- **Rooms**, under the key of the proof's room. -/
theorem accepts_eq_program_forRooms {pp} (passes : Keyed.Once.Rooms.Passes pp) (planner rule placings) : let X := forRooms planner rule placings
    let B := linkedOfOne (Rooms.keyed (rule pp passes.toPasses) (placings pp passes.toPasses)) pp.par.requests pp.par.links Lifetime.turns; let once := passes.rooms.outer.make.evaluate (endRule.on blake2b)
    (X.links pp).argument (X.group pp) = B ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∀ room : pp.Room, let files := pp.room room; ∃ first, let made := (files.sealing.make first).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ commitment blockCommitment bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (commitment, blockCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → ∀ places ∈ files.readPlaces bytes, L sealed = passes.rooms.outer.pack ⟨room, places⟩ made.sealed once →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let (model, block, link) := cutAtHeads files commitment blockCommitment shared links
      (B.accepts (keys.2 room).2 (two model.1 block.1) (two model.2 block.2) (some x) (.inr (link, ⟨room, places⟩, proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  obtain ⟨keys, a, b⟩ := Top.acceptsAll_eq_program_forRooms passes rule placings
  obtain ⟨own, c, d⟩ := linkedOfOne_accepts pp.par.requests pp.par.links Lifetime.turns a
  exact ⟨congrArg (linkedOfOne · _ _ _) (Top.acceptsAll_eq_onceVerifier_forRooms passes rule placings).1, own, c, fun room => (b room).imp fun _ b sealed tag e cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit =>
    (congrArg (·.run blake2b) (d ..)).trans (b sealed tag e cm cm' bytes shared links asked veiled answer k places read packed i x file opening asks fit)⟩
open Keyed.Kits.Outers.Own (only) in
/-- **Shared commitments.** Given the files of the key's kit alone, on the indexer's seals for the room that the bit names. -/
theorem accepts_eq_program_forSharedCommitments {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) {pp} (passes : Keyed.InOrder.OwnCounts.Passes copies order pp) (planner placings bit) :
    let X := forSharedCommitments provider planner placings bit; let P := passes.once; let once kit := ((pp.kit kit).room 0).outer.make.evaluate (endRule.on blake2b)
    let B := linkedOf (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns (Shared.keyed provider P (placings pp P))
    (X.links pp).argument (X.group pp) = B ∧ ∃ keys, B.index.run blake2b = .pure (some keys) ∧ ∃ first : ∀ kit room, ((pp.kit kit).room room).Places, ∀ kit (mode : (pp.kit kit).Mode) (bit : Bool),
      let ran := if bit then order pp kit mode else mode; let files := (pp.kit kit).room ran.1; let made := (files.sealing.make (first kit ran.1)).evaluate (endRule.on blake2b)
      ∀ sealed tag, files.OnceTags (L sealed) tag → ∀ (c c' : List Commitment) bytes shared (links : Option (ByteArray × ByteArray)) asked veiled answer,
      OnRequests.Answer files tag sealed (c.headD default, c'.getD (pp.guardOf kit) default) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer → files.readPlaces bytes = some ran.2 →
      L sealed = (P.each kit).rooms.outer.pack ran made.sealed (once kit) →
      ∀ (i : ℕ) (x : Request) file opening, asked[i]? = some (x.given file opening) → files.WellFormed x.text x.reply →
      let link := (cutAtHeads ((pp.kit kit).room 0) default default shared links).2.2; let only := only (K := Keyed.Beside.tagged P.beside) (α := Bytes) kit
      (B.accepts (keys.2 ⟨kit, mode.1⟩).2 (two c c') (two (only (L shared.weights)) (only (L shared.guardWeights))) (some x)
          (.inr (link, ⟨kit, mode⟩, bit, (L shared.weights, L shared.guardWeights), proofWith shared file (L opening)))).run blake2b = PMF.pure (answer.1.getD i false) := by
  intro X P once B
  obtain ⟨keys, a, first, b⟩ := Top.acceptsAll_eq_program_forSharedCommitments provider passes placings
  obtain ⟨own, c, d⟩ := linkedOf_accepts (X := Shared.keyed provider P (placings pp P)) (·.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns a
  have e := congrArg (linkedOf (fun ρ : Shared.Room pp => ρ.1) (fun kit => (pp.kit kit).par.requests) (fun kit => (pp.kit kit).par.links) pp.par.turns) (Top.acceptsAll_eq_onceVerifier_forSharedCommitments provider passes placings).1
  exact ⟨e, own, c, first, fun kit mode bit sealed tag e c c' bytes shared links asked veiled answer k read packed i x file opening asks fit =>
    (congrArg (·.run blake2b) (d ..)).trans (b kit mode bit sealed tag e c c' bytes shared links asked veiled answer k read packed i x file opening asks fit)⟩
/-- **Soundness under any seals that pass their checks**, behind klq's yes, heads named first, one proof; clients rest on 1 and the games on digests (Top.underSeals_eq_program): the provider sees the keys, and names tag, seals and places last. For one key and for rooms. -/
theorem soundUnderAnySeals : (∀ {pp} (passes : Keyed.Once.OneSetup.Passes pp) rule placing, let own := OneSetup.keyed rule placing
      CheatsAtMost (argument own.argument (fun _ => ()) (count pp.par.requests pp.par.links Lifetime.turns)) (extractor _ _ own.extractor) (fun _ cm => underSeals (fun _ => pp.files.allows) (Keyed.Once.OneSetup.underSeals passes rule) (cm none) (cm (some 0)))
        (fun found x => ¬∃ data, (∀ part, found part = some (data part)) ∧ (FromKeyed.relation (OneSetup.relation OneSetup.alone pp)).holds () data x.2.2.1) fun a b => indexedError (a + b)) ∧
    ∀ {pp} (passes : Keyed.Once.Rooms.Passes pp) rule placing, let own := Rooms.keyed rule placing
      CheatsAtMost (argument own.argument (fun _ => ()) (count pp.par.requests pp.par.links Lifetime.turns)) (extractor _ _ own.extractor) (fun _ cm => underSeals (fun m : pp.Mode => (pp.room m.1).allows) (Keyed.Once.Rooms.underSeals passes rule) (cm none) (cm (some 0)))
        (fun found x => ¬∃ data, (∀ part, found part = some (data part)) ∧ (FromKeyed.relation (Rooms.relation Rooms.alone pp)).holds x.2.2.2.2.1.1 data x.2.2.1) fun a b => indexedError (a + b) :=
  ⟨fun passes rule placing => have k := Top.soundUnderAnySeals passes rule placing; (cheatsAlike _ _ _ _ k :), fun passes rule placing => have k := Top.soundUnderAnySeals_forRooms passes rule placing; (cheatsAlike _ _ _ _ k :)⟩

/-! ## The relation, and that nothing is empty -/

/-- **What a request that holds is**, under one key: the files list score and temperature, the reply is within the score, and the bits are those of the block. At a score that allows no gap each token is the one that the model draws.
In the terms of the spec: Keyed.Top.overTheSpec. For the other forms: KL/ArchRequestScheme. -/
theorem holds_iff {pp : Keyed.OneSetup.PublicParameters} (passes : pp.Passes) (Takes data) (x : Request) : let R := (claims (OneSetup.claims Takes)).relation pp; let model := data none; let block := data (some (0 : Fin 1))
    (R.holds () data x ↔ pp.files.Holds model block x.asked) ∧
    (R.holds () data x → x.score.1 % 7 = 0 → ∀ position (within : position < x.reply.length), pp.files.nextToken model (x.words ++ x.reply.take position) = some x.reply[position]) :=
  Top.right_iff passes.setup (fun _ _ => True) _ _ x
/-- **Not empty.** Behind the programs' yeses (for any keys both are premises; kits stop below Admits) the inputs are admitted, data exist, and each listed score has requests that hold and requests that don't, at each allowed temperature (Met); a score is listed (one setup, rooms, any keys); rules, laws of the places, bits and providers exist. The statements are those of KL/ArchRequestMet, whose relations these are. -/
theorem notEmpty {copies : ℕ} : (∀ (C : CommitAndProve.Preprocessing.Claims) pp key model block x, ((claims C).relation pp).holds key (both model block) x = (C.relation pp).holds key model block x ∧ ((claims C).relation pp).takes key x = (C.relation pp).takes key x) ∧
    (type_of% (@Top.notEmpty _) ∧ type_of% (@Top.notEmpty_forRooms _) ∧ type_of% (@Top.notEmpty_forAnyKeys _) ∧ type_of% (@Top.notEmpty_forKits _) ∧ type_of% (@Top.notEmpty_forSharedCommitments _) ∧ type_of% (@Top.notEmpty_underAPinnedRoot _)) ∧
    (Nonempty Keyed.OneSetup.Rules ∧ Nonempty Keyed.Rooms.Rule) ∧ type_of% (@Top.aScoreIsListed _) ∧ type_of% (@Top.placingsExist _ copies) ∧ type_of% (@Top.triesAreKept _ copies) :=
  ⟨fun _ _ _ _ _ _ => ⟨rfl, rfl⟩, ⟨@Top.notEmpty _, @Top.notEmpty_forRooms _, @Top.notEmpty_forAnyKeys _, @Top.notEmpty_forKits _, @Top.notEmpty_forSharedCommitments _, @Top.notEmpty_underAPinnedRoot _⟩,
    ⟨Keyed.Once.OneSetup.notEmpty.1, Keyed.Once.Rooms.notEmpty.1⟩, @Top.aScoreIsListed _, Top.placingsExist, Top.triesAreKept⟩
end KL.Arch.Steps
