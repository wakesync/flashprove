-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalTop.lean: the top lemmas of this folder; ../lean-spec has the statements. The parties are indexer, provider and verifier, and a request carries its bits. Batches and commit proofs read public indexes. klv's verifier takes a seal for each, checks it against the index's true rows at two points, and opens the index under its root.
A commit program without an index is taken too; the verifier then reads its tape itself, and klv prints oindex or gindex none.
The Lean verifier checks seals with each proof, klv once, at klv seal; a seal taken unchecked is trusted. No time or size is stated.
All ask the form that klv keep and seal test (SealedAllAs.formed; a set short of a collision of index digests; several sets also ask an index on each side in all or none, which klr beside compares). In bf16 a commitment serves two functions, short and long, and the spec tells which runs (the ending).
Errors are over a random hash function; files, plans, and an honest provider's secrets and routines are fixed before it, but in the picked forms. Prover and indexer are definitions, to which no program is tied.
For a setup and a set the verifier is the output of our compiler for oracle proofs with indexes (KL/IopIndexed, IopOnce), which stands on the library's and fits our files. klv pair refuses files that ask no seal (a test in Main without a theorem, off for toy keys; the direct verifier: KL/FinalDirect). Theorems in KL.Final.Keyed, whose verifier takes the batch's seal alone, are steps.
The limits at the head of KL/KeyedTop all hold for the single theorem here, but that keys also hold seals and tags, and the indexer hashes the indexes.
The bits are part of 1; 3 is on slots without texts. 4 (completeness) and 5 (zero knowledge) stand here for one request a proof, in the single theorem and in 6. For batches of several clients: Arch.InBatches.isSecure, its forms _forRooms, _forKits, _forSharedCommitments, _underAPinnedRoot and _forAnyKeys, and hidesFromAnyClients (KL/ArchBatch*Top; right requests at a given score, the indexer's seals, no prover's program tied); in the older game of a service, with refused requests and slots that are opened later: KL/FinalOlder, which also has the provider's pick of a score and shapes that look alike. Nothing is said of requests that aren't shown, nor that all slots were shown. Slots without texts: a setup and a set, also under a root; not in the single theorem or 6.
Names in the code: a room is a length key, a kit a set of length keys on one pair of commitments, a class a score (or a class of models), one-time files those of the commit proofs, a statement the key's text (the canonical spec with the parameters at that key).
Definitions: KL/KeyedNotion (the primitive), PathsScheme and OnceScheme (its steps), RequestGame (requests with bits, soundness), RequestSystem (the verifier and the relation), FinalSpec (specs). -/
import KL.FinalWholeValid
import KL.FinalJudgeRows
import KL.FinalJudgeMember
import KL.DeriveTop
import KL.DeriveRooted
import KL.RequestByName
import KL.FinalOnceRule
import KL.FinalOnceSeal
import KL.FinalOnceSeals
import KL.FinalOnceAlike
import KL.FinalSixSeats
import KL.FinalSixRun
import KL.RequestInGame
import KL.FinalOnceBeside
import KL.FinalVariant
namespace KL.Final.Top
open KL.Klv hiding turns
open KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve
open Quick.Run (L)
open scoped ENNReal Classical

/-! ## The program -/

/-- **What it means that the program answers as the verifier**: each request with its bits gets the answer of verifies, on its own receipt and opening, and each request that is given by its slot that of verifiesCommitted. Places that don't fit get no to all. -/
theorem answer_iff (files : PublicFiles) (tag sealed commitments bytes shared links asked veiled answer) :
    OnRequests.Answer files tag sealed commitments bytes shared links asked veiled answer ↔ match files.readPlaces bytes with
      | some chosen => let proof file : files.KeyedProof := ((chosen, tag), L sealed, shared.files commitments.2 file, links.files)
        answer = (asked.map fun x => verifies files commitments ⟨x.client.1, x.client.2.1, x.bits⟩ (proof x.client.2.2) (L x.opening),
          veiled.map fun x => verifiesCommitted files commitments x.slot x.bits (proof .empty) (L x.opening))
      | none => answer = (asked.map fun _ => false, veiled.map fun _ => false) := .rfl
attribute [local irreducible] Entry.keep Entry.sealingAll Entry.opening Entry.holding Entry.held Entry.noteOf Entry.fits blake verifyKept verifyHeld OnRequests.Answer in
/-- Behind one's own keep and seal, and hold after them, klv pair answers as the Lean verifier under the keys, at the setup that keep read. The sealed file notes the key's text that keep checked. Any seals are taken. Split and join: joined_isTheVerifier. -/
theorem program_isTheVerifier {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    Entry.checked (Entry.noteOf out) = Entry.label statement ∧
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ log (commitments : Commitment × Commitment) shared links,
      let Answers (run : Option String → ByteArray → Option ByteArray → List Asked → List Veiled → Verdicts) := ∀ given batch places asked veiled,
        if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then OnRequests.Answer setup tag sealed commitments (places.getD .empty) { shared with batch } links asked veiled (run given batch places asked veiled)
        else run given batch places asked veiled = noToAll asked veiled
      Answers (fun given => verifyKept log (Entry.opening given log commitments.1 commitments.2 shared links build (blake false out) out)) ∧
      ∀ given logAtHold, ∀ held ∈ Entry.holding given logAtHold commitments.1 commitments.2 shared links build (blake false out) out,
        Answers fun given => verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) :=
  ⟨(Once.sealed_namesTheStatement keeps seals).1, OnRequests.program_isTheVerifier keeps seals⟩
/-- On the texts with seals, packed in any way, every answer but "no to all" is the verifier's at a setup. -/
theorem yes_givesSetup (pin texts certificates oneTimeNames batchNames statement tokens log) (commitments : Commitment × Commitment) (shared : Shared) (places : Option ByteArray) (links asked veiled build) (pack : ByteArray → ByteArray) :
    let sealed := pack ((Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build).getD .empty)
    let answer := Entry.verifyFile build statement log commitments.1 commitments.2 shared places links (Entry.keptSealedAll build pin texts certificates oneTimeNames batchNames statement tokens pack) asked veiled
    answer = noToAll asked veiled ∨ ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ setup.shared = places.isSome ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧
      OnRequests.Answer setup tag sealed commitments (places.getD .empty) shared links asked veiled answer :=
  OnRequests.yes_givesSetup pin texts certificates oneTimeNames batchNames statement tokens log commitments shared places links asked veiled build pack
/-- Exit code 0, on the texts or behind keep, seal and hold: there is a setup, the verifier under the keys accepts each request with its bits, the score is under the client's bar, and the reply has ended, by the caller's word.
Under seals. It speaks of single replies, and the bits may have any values. A call with requests that are given by their slots doesn't end in 0. -/
theorem exitZero (pin texts certificates oneTimeNames batchNames statement tokens log) (commitments : Commitment × Commitment) (shared : Shared) (places : Option ByteArray) (links owns sent veiled build) (pack : ByteArray → ByteArray) :
    let asked := List.map (Entry.asked sent) owns
    let Means sealed answer shared := Entry.exit asked veiled owns answer = 0 → ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.FormedOnce ∧ setup.shared = places.isSome ∧
      ∃ tag, setup.OnceTags (L sealed) tag ∧ OnRequests.Passed setup tag sealed commitments (places.getD .empty) shared links owns sent
    Means (pack ((Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build).getD .empty))
      (Entry.verifyFile build statement log commitments.1 commitments.2 shared places links (Entry.keptSealedAll build pin texts certificates oneTimeNames batchNames statement tokens pack) asked veiled) shared ∧
    ∀ kept ∈ Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build, ∀ sealed, ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ given batch,
      Means sealed (verifyKept log (Entry.opening given log commitments.1 commitments.2 shared links build (blake false out) out) batch places asked veiled) { shared with batch } ∧
      ∀ givenAtHold logAtHold, ∀ held ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 shared links build (blake false out) out,
        Means sealed (verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places asked veiled) { shared with batch } :=
  OnRequests.exitZero pin texts certificates oneTimeNames batchNames statement tokens log commitments shared places links owns sent veiled build pack
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll verifyHeld blake Entry.noteOf OnRequests.Answer in
/-- **The road behind keep.** Behind keep, seal and hold, for a set with split and join, every answer of klv pair is that of the verifier under the keys, on the held commit files and links and the length key's seals, or no to all. A verifier that takes the files trusts their maker for keep, seals and split. Sides held apart: joinedSides_isHeld, short of a collision. -/
theorem joined_isTheVerifier {build file givenAtHold logAtHold} {commitments : Commitment × Commitment} {oneTime links heads}
    (holds : heads ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 oneTime links build (blake false file) file)
    (setup : Setup) {kept} (keeps : setup.KeptAs build kept) (sealed) : ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ held, Reached build file heads commitments out held →
      setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ given log batch (places : Option ByteArray) veiled,
        let answer asked := verifyHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places asked veiled; let shared := { oneTime with batch }
        (∀ asked, if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then OnRequests.Answer setup tag sealed commitments (places.getD .empty) shared links asked veiled (answer asked)
          else answer asked = noToAll asked veiled) ∧
        ∀ owns sent, let asked := List.map (Entry.asked sent) owns; Entry.exit asked veiled owns (answer asked) = 0 → OnRequests.Passed setup tag sealed commitments (places.getD .empty) shared links owns sent :=
  OnRequests.joined_isTheVerifier holds setup keeps sealed
/-- **Long bf16 or short**: the texts tell which the setup runs, and so does the note of a file that is sealed, held, split or joined. -/
theorem ending_isTheSetups {pin texts certificates oneTimeNames batchNames statement tokens} : (∀ files : PublicFiles, files.Read pin texts statement tokens → Entry.farIn texts = files.ending) ∧
    ∀ {build kept sealed out}, Entry.keepNamed pin texts certificates oneTimeNames batchNames statement tokens build = some kept → Entry.sealingAll build (blake false kept) kept sealed = some out →
      ∃ setup : Setup, setup.Read pin texts statement tokens ∧ let Fits note := ∀ ending, Entry.endsAs note ending ↔ ending = setup.ending
      Fits (Entry.noteOf out) ∧ ∀ given log commitment safeguardCommitment shared links digest digest' digest'' heads,
        (∀ held ∈ Entry.holding given log commitment safeguardCommitment shared links build digest out, Fits (Entry.noteOf held 3)) ∧
        ∀ parts ∈ Entry.split build digest out, Fits (Entry.noteOf parts.2 3) ∧ ∀ joined ∈ Entry.join given commitment safeguardCommitment build digest' parts.2 digest'' heads, Fits (Entry.noteOf joined 3) :=
  ⟨fun _ => ending_onTexts, Once.ending_onSealed⟩
/-- The spec fixes it: a key runs long bf16 just if the variant that the spec proves has rounded scores. -/
theorem ending_isTheSpecs {files : PublicFiles} {text} {inputs : Dsl.Inputs} (tie : inputs.Ties files.schedules files.layout text) :
    files.ending ↔ ∃ model, inputs.read.families = [model] ∧ model.scheme = .bf16 ∧ (model.field "softmax").isWord "rounded_scores" := specFixesTheEnding tie
/-- **A key carries its whole spec.** Its proofs speak of all but a Judge and a flag that reads it, which have a key and a proof of their own. klv keeps files only with a spec (a test in Main, without a theorem). Behind keep and seal the note names the key's text, each call with a batch takes just a text with this digest, and the relation is that of spec and files on the requests of the key's length. That all members of the spec are admitted asks the plans' check too (admittedWeights; klq or klr, Derive's whole check). -/
theorem key_carriesItsSpec {pin texts certificates oneTimeNames batchNames text tokens build spec parameters kept sealed out}
    (keeps : Entry.keepSpecified pin texts certificates oneTimeNames batchNames text tokens build spec parameters = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    (∀ given, Entry.fits (some given) build (Entry.noteOf out) → Says.digest text.toUTF8.toList = Says.digest given.toUTF8.toList) ∧
    ∃ inputs : Dsl.Inputs, inputs.Prepared spec parameters ∧ ∀ setup : Setup, setup.Read pin texts (some text) tokens → ∃ tie : inputs.Ties setup.schedules setup.layout text, type_of% (ending_isTheSpecs tie) ∧
      ∀ weights (safeguard : setup.Safeguard) (request : OnRequest.Request), setup.Holds weights safeguard request ↔
        inputs.own.Takes (inputs.key.field "length").number request.prompt request.reply ∧ inputs.Holds weights.tensors (safeguard.tensors weights) request.prompt request.reply request.bits := by
  obtain ⟨k, inputs, made, ties⟩ := keptWithSpec keeps
  refine ⟨fun _ => noteNamesTheSpec (Once.sealed_namesTheStatement k seals).1, inputs, made, fun setup read => ⟨ties setup read, ending_isTheSpecs (text := text) (ties setup read), fun w s x => ?_⟩⟩
  have same (fit : setup.WellFormed x.prompt x.reply) := (Final.theSpecsRelation setup read inputs (ties setup read) w).2 s _ _ x.bits fit fun e => by simpa [e, Ends.request] using fit.2.2.1
  rw [← wellFormed_iff setup inputs (ties setup read)]; exact ⟨fun h => ⟨h.2.1.1, (same h.2.1.1).1 h⟩, fun h => (same h.1).2 h.2⟩
/-- **One digest, one spec.** Keys whose texts have one digest of the spec without parameters (klv prints it, and whole= asks it) have one spec, relation and ending, short of a collision of the two texts or of two files. -/
theorem oneDigest_oneSpec {files other : PublicFiles} {text text'} {inputs inputs' : Dsl.Inputs} (tie : inputs.Ties files.schedules files.layout text) (tie' : inputs'.Ties other.schedules other.layout text')
    {digest} (named : Klp.Rooms.specIn text = some digest ∧ Klp.Rooms.specIn text' = some digest) (texts : ∀ a ∈ inputs.spec.text.toOption, ∀ b ∈ inputs'.spec.text.toOption, ¬Dsl.FilesCollide ("spec 3 whole\n" ++ a) ("spec 3 whole\n" ++ b))
    (apart : ¬FilesCollide inputs inputs') : inputs.spec = inputs'.spec ∧ inputs.Holds = inputs'.Holds ∧ (files.ending ↔ other.ending) := by
  have told {text} {s : Dsl.Spec} {p k} (a : Dsl.readKey text = .ok (s, p, k)) (h : Klp.Rooms.specIn (some text) = some digest) : s.digest = .ok digest := by
    rw [Klp.Rooms.specIn, Option.bind_some, a] at h; exact Dsl.ok_of h
  obtain ⟨_, _, a⟩ := Proof.key tie; obtain ⟨_, _, b⟩ := Proof.key tie'
  have one := (Dsl.Spec.digest_names (told a named.1) (told b named.2)).resolve_right fun ⟨x, y, u, v, k⟩ => texts x (by rw [u]; rfl) y (by rw [v]; rfl) k
  have k := oneSpecOneRelation tie tie' one apart
  exact ⟨one, k.2, by rw [ending_isTheSpecs tie, ending_isTheSpecs tie', k.1]⟩
/-- **whole= names the spec.** A call with spec= compares whole= with the digest in this text, which fits the note. So behind keep and seal the digest is that of the tied spec, short of a collision of the two key texts, and oneDigest_oneSpec applies.
Calls without spec= read the digest, and the word judged, from the note; no theorem speaks of that copy. -/
theorem whole_namesTheSpec {pin texts certificates oneTimeNames batchNames text tokens build spec parameters kept sealed out given told}
    (keeps : Entry.keepSpecified pin texts certificates oneTimeNames batchNames text tokens build spec parameters = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out)
    (fits : Entry.fits (some given) build (Entry.noteOf out)) (whole : Entry.wholeOf given = told ∧ told ≠ "none") (apart : Says.digest text.toUTF8.toList = Says.digest given.toUTF8.toList → text = given) :
    Klp.Rooms.specIn text = some told ∧ ∃ inputs : Dsl.Inputs, inputs.Prepared spec parameters ∧ ∀ setup : Setup, setup.Read pin texts (some text) tokens → inputs.Ties setup.schedules setup.layout text ∧ inputs.spec.digest = .ok told := by
  obtain ⟨same, inputs, made, ties⟩ := key_carriesItsSpec keeps seals; obtain rfl := apart (same _ fits)
  have named : Klp.Rooms.specIn (some text) = some told := by
    rw [Klp.Rooms.specIn, Option.bind_some]; rw [Entry.wholeOf] at whole; revert whole; generalize Except.toOption _ = x; cases x; exacts [fun k => absurd k.1.symm k.2, fun k => congrArg some k.1]
  refine ⟨named, inputs, made, fun setup read => ?_⟩; obtain ⟨tie, -⟩ := ties setup read; obtain ⟨_, _, a⟩ := Proof.key tie
  rw [Klp.Rooms.specIn, Option.bind_some, a] at named; exact ⟨tie, Dsl.ok_of named⟩

/-! ## The single theorem. One verifier key serves a length. A request carries its score and bits, and the verifier refuses a score or temperature that the key's files don't list. A proof names its places, which follow key, request and a draw by a public law (such laws exist: Arch.Top.placingsExist); no program is tied to that law.
These schemes (KL/ArchRequestScheme) stand on steps below (Keyed.Once.OneSetup.isPreprocessingArgument and its kin), whose keys name places and score and whose requests may lack bits. Further forms: a definition with seven steps and a provider that counts, with the rule on commit keys and several runs over one commitment (KL/ArchTop), fillers and keys (Arch.Top.asRun); for the steps below alone, digests told one at a time (KL/KeyedGStagedTop). -/

section
open KL.Keyed
variable [Lifetime]
/-- **From spec and parameters.** Derive runs any generator and checks what it writes (KL/Derive); there are keys just where it gives no error. One key for each length, N from the parameters; limits as for a set, below.
In seven steps, in batches, with picks after queries, and the rule on commit keys: KL/DeriveTop; several specs on one commitment: DeriveShared, DeriveRooted. Behind the programs' yeses, klr keys among them, short of a collision, some generator derives just these files: Derive.derived_ofPrograms. -/
theorem isPreprocessingArgument_derived (G : Derive.Generator) (rule : Keyed.Rooms.Rule) (placings) : let named := Arch.Rooms.named rule placings
    (Arch.Rooms.scheme G.planner rule placings).IsSecure G.Accepts (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  G.accepts_eq ▸ Arch.Top.isPreprocessingArgument_forRooms G.planner rule placings
/-- **A preprocessing commit-and-prove argument with zero knowledge and links**, for every planner and all rules. The indexer commits to the batch's index and to that of each commit program that has one; a commit key has root and rounds under its seal, and the provider makes the index again; no size is stated. One request in a proof.
Keys only where Passes holds: tie, files, plans, budget, form. The relation is the files' (Keyed.Top.overTheSpec). Completeness and privacy hold under the indexer's seals, which the simulator makes too; under other seals only soundness is stated.
Hiding grows with the square of the turns; nothing here counts them. The commitments serve these keys alone: no twin, root or second set. -/
theorem isPreprocessingArgument (planner : Keyed.OneSetup.Planner) (rules : Keyed.OneSetup.Rules) (placings) : let scheme := Arch.OneSetup.scheme planner rules placings; let named := Arch.OneSetup.named rules placings
    scheme.IsSecure (fun spec par => Keyed.Once.OneSetup.Passes (scheme.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Top.isPreprocessingArgument planner rules placings
/-- **The same for a set**: several lengths on one pair of commitments, with an index for each, and one for each commit proof.
First programs take no request: their proofs are sound, but completeness and hiding cover no provider that runs or tries one, so not long bf16 as served, nor sets beside it. A prover that tries them, in part and not as served: forSharedCommitments. -/
theorem isPreprocessingArgument_forRooms (planner : Keyed.Rooms.Planner) (rule : Keyed.Rooms.Rule) (placings) : let named := Arch.Rooms.named rule placings
    (Arch.Rooms.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Rooms.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Top.isPreprocessingArgument_forRooms planner rule placings
/-- **The same for several sets** on one commitment to the weights, of one function or several. Up to 16 commitments to safeguards and 32 length keys; the limits of KL/KeyedTopKits hold.
N counts all sets' requests, one number of links serves all, and a link renews all. The turns are requests and links times the sets, and the copies are sets × (links + 1): 2^-128 to 112 copies, 2^-127 at 219.
The verifier checks the commit files of all sets, each under its set's keys; on each side all sets have an index or none has. Under other seals: Arch.Top.soundUnderAnySeals_forKits. Its ties: Arch.Top.acceptsAll_eq_onceVerifier_forKits, acceptsAll_eq_program_forKits; no tie under other seals, klv pair reads one set, and AllPass is a premise. -/
theorem isPreprocessingArgument_forKits {copies : ℕ} (planner : Keyed.SeveralKits.Planner) (rule : Keyed.SeveralKits.Rule copies) (placings) : let named := Arch.Kits.named rule placings
    (Arch.Kits.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Kits.Passes copies (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 else 1 :=
  Arch.Top.isPreprocessingArgument_forKits planner rule placings
/-- **For sets that share a commitment**, without a root: all are begun together in one unbroken state. Commitments are digests, a verifier reads its own set's files, and each set has its own N and links; asker or provider counts.
The prover tries first programs in a public order, draws tables and slot, fills its batch, and hashes its draws from PRF keys, but for the slot's, which is fresh. One request of the verifier in a proof; the slot's law is public.
Zero knowledge is weaker by one bit a request: whether the try was kept. It may follow weights, safeguards and request, and the asker can steer it; it follows neither draws, nor the hash function, nor earlier requests. Neither draw, places nor fillers may flip it (Arch.Top.bitsExist).
Each proof brings its set's commit files. Where no set finds a safeguard under a digest the extractor puts any; only the games on digests extract the key's own.
Completeness and hiding speak of a provider's own commitment under secret keys and of the indexer's seals. For commitments under a published PRF key, and for programs, the games on digests and their ties hold (soundOnDigests_forSharedCommitments).
It ends in the notion with links and counts by set (KL/KeyedGByKey; byKey_iff isn't applied) and with a provider that counts. Ties: Arch.Top.acceptsAll_eq_program_forSharedCommitments, underSeals_eq_program_underAPinnedRoot; not empty: notEmpty_forSharedCommitments, notEmpty_underAPinnedRoot, triesAreKept.
The service sends whole batches, and lost ones, to the total program, runs trials and withholds batches; this prover doesn't, and no program is tied to it or checks the try. Further ties, notEmpty and limits: KL/KeyedGJoinedTop, KeyedGJoinedMet, KeyedGRunKitsKeysJoined. -/
theorem isPreprocessingArgument_forSharedCommitments {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.WithKeys.Provider copies seatings order kept) (planner : Keyed.OwnCounts.Planner) (placings : Arch.Shared.Placings copies) (bit : Arch.Shared.Bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Shared.relation pp).showing (bit pp)) (kept pp)) :
    let scheme := Arch.Shared.scheme provider planner placings bit; let named := Arch.Shared.named provider placings
    let Admits spec par := Keyed.InOrder.OwnCounts.Passes copies order (planner.derive spec par); let E pp := (named pp).extractor; let S pp := (named pp).simulator; let ε a b := indexedError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + copies ^ 2 / 2 ^ 155 + Lifetime.square / 2 ^ 195 else 1
    scheme.IsSecure Admits E S 0 ε ε ζ ∧ scheme.IsSecureCounting Admits E S 0 ε ε ζ :=
  Arch.Top.isPreprocessingArgument_forSharedCommitments provider planner placings bit even
/-- **The same under a pinned root**, at about twice the error: clients pin the root's digest and their safeguard's, and read one set and its twin.
One schedule of PRF keys, in one unbroken state, serves sets, root and twins; it is tied to no program. One commit text, a root that lists all tensors, sets and twins begun together, a link checked only with a request. For a root of rows alone no program tests commit text or list. The bit may tell of the root's rows. Not empty: Joined.UnderRoot.passes_ofPrograms, notEmpty. Ties and limits: KL/KeyedRootJoinedTop, KeyedRootKeysTop. -/
theorem isPreprocessingArgument_underAPinnedRoot {copies : ℕ} {seatings order kept} (provider : Keyed.Joined.UnderRoot.WithKeys.Provider copies seatings order kept) (planner : Keyed.OwnRoot.Planner) (placings : Arch.Rooted.Placings copies) (bit : Arch.Rooted.Bit)
    (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Rooted.relation pp).showing (bit pp)) (kept pp)) :
    let scheme := Arch.Rooted.scheme provider planner placings bit; let named := Arch.Rooted.named provider placings
    let Admits spec par := Keyed.Joined.UnderRoot.Passes copies order (planner.derive spec par); let E pp := (named pp).extractor; let S pp := (named pp).simulator; let ε a b := Keyed.UnderRoot.Pinned.rootError (a + b)
    let ζ queries : ℝ≥0∞ := if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1
    scheme.IsSecure Admits E S 0 ε ε ζ ∧ scheme.IsSecureCounting Admits E S 0 ε ε ζ :=
  Arch.Top.isPreprocessingArgument_underAPinnedRoot provider planner placings bit even
/-- **The same with no bound of 32 keys.** All keys, texts and plans are fixed before the hash function and must all pass; the environment names any key in each turn. The indexer commits to the indexes of the commit proofs alone. The prover indexes for each request, and the proof brings tag and seal, which the verifier checks.
All four hold under the indexer's seals of these indexes alone; the tie asks these seals, and no program shows that a seal is that one. Under other seals: Keyed.Once.Any.soundOnDigests_onRequests. No program checks that keys of different rosters are apart. Its ties: Arch.Top.acceptsAll_eq_program_forAnyKeys, notEmpty_forAnyKeys; below, Keyed.Once.Any.notEmpty, oneSimulator, provider_isTheService; Late.Any.requestsExist, overTheSpec. -/
theorem isPreprocessingArgument_forAnyKeys (planner : Keyed.Any.Planner) (rule : Keyed.Any.Rule) (placings) : let named := Arch.Any.named rule placings
    (Arch.Any.scheme planner rule placings).IsSecure (fun spec par => Keyed.Once.Any.Passes (planner.derive spec par)) (fun pp => (named pp).extractor) (fun pp => (named pp).simulator) 0
      (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Top.isPreprocessingArgument_forAnyKeys planner rule placings
/-- **The first where spec and parameters, then the secrets, are picked after queries** (after Chiesa and Yogev 2024, 32.4; KL/PickedNotion tells what differs). Step 2 hashes by the oracle, and its queries count as the adversary's. The simulator reads all earlier queries, also those of the pick of secrets. Under the indexer's seals, so no client of klv rests on it. Planner, rules, turns, copies and the names of matrices stay fixed ahead, completeness is a mean over the oracle, and no running time is stated.
Binding and soundness cost (q + asks + 144)/2^128 + 2^-119 and four terms for collisions; with our digests q/2^128 + 2^-118 (a set 3/2^116; Picked.pickedError_le). Keys only for admitted sealers; tie and not-empty are shown for the steps below (Picked.OneSetup.atTheProgram, Picked.Rooms.atTheProgram; not-empty for several sets and roots: KL/PickedKitsMet, PickedRootedMet). For several sets and roots there is no tie to klv.
A simulator that reads no query, but asks the oracle and sets answers: hidesBySetting in Arch.Picked.OneSetup and its kin. -/
theorem isPreprocessingArgument_picked (planner : Keyed.OneSetup.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.OneSetup.Sealer asks) (rules : Keyed.OneSetup.Rules) (placings) : let X := Arch.Picked.OneSetup.scheme planner sealer rules placings; let ε a b := KL.Picked.pickedError (asks + 144) (a + b)
    X.IsSecure (fun pp d => (Arch.Picked.OneSetup.named rules placings pp d).simulator) (fun spec par => KL.Picked.OneSetup.Admitted sealer (X.derive spec par)) (fun pp d => (Arch.Picked.OneSetup.named rules placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Picked.OneSetup.isPreprocessingArgument planner few sealer rules placings
/-- The same for a set. -/
theorem isPreprocessingArgument_pickedForRooms (planner : Keyed.Rooms.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Rooms.Sealer asks) (rule : Keyed.Rooms.Rule) (placings) : let ε a b := KL.Picked.pickedError (asks + 4484) (a + b)
    (Arch.Picked.Rooms.scheme planner sealer rule placings).IsSecure (fun pp d => (Arch.Picked.Rooms.named rule placings pp d).simulator) (fun spec par => KL.Picked.Rooms.Admitted sealer (planner.derive spec par)) (fun pp d => (Arch.Picked.Rooms.named rule placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Picked.Rooms.isPreprocessingArgument planner few sealer rule placings
/-- The same for several sets, in the form whose verifier reads them all. -/
theorem isPreprocessingArgument_pickedForKits {copies : ℕ} (planner : Keyed.SeveralKits.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Kits.Sealer asks) (rule : Keyed.SeveralKits.Rule copies) (placings) : let ε a b := KL.Picked.Kits.kitsError (asks + 4608) (a + b)
    (Arch.Picked.Kits.scheme planner sealer rule placings).IsSecure (fun pp d => (Arch.Picked.Kits.named rule placings pp d).simulator) (fun spec par => KL.Picked.Kits.Admitted copies sealer (planner.derive spec par)) (fun pp d => (Arch.Picked.Kits.named rule placings pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 else 1 :=
  Arch.Picked.Kits.isPreprocessingArgument planner few sealer rule placings
/-- The same for any keys whose numbers lie below a bound. The floor grows with the bound, to 2^-88. -/
theorem isPreprocessingArgument_pickedForAnyKeys {most : ℕ} (planner : Keyed.Any.Planner) {asks} (few : asks + 138 * most ≤ 2 ^ 40) (sealer : KL.Picked.Any.Sealer asks) (rule : Keyed.Any.Rule) (placings) :
    let named := Arch.Picked.Any.named most rule placings; let ε a b := KL.Picked.pickedError (asks + 138 * most + 4) (a + b)
    (Arch.Picked.Any.scheme most planner sealer rule placings).IsSecure (fun pp d => (named pp d).simulator) (fun spec par => KL.Picked.Any.Admitted most sealer (planner.derive spec par)) (fun pp d => (named pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 :=
  Arch.Picked.Any.isPreprocessingArgument planner few sealer rule placings
/-- The same for sets that share a commitment, up to one bit a request. -/
theorem isPreprocessingArgument_pickedForSharedCommitments {copies : ℕ} {seatings order kept} (tries : KL.Picked.Shared.Tries copies order seatings kept) (planner : OwnCounts.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Shared.Sealer asks)
    (placings : Arch.Shared.Placings copies) (bit : Arch.Shared.Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Shared.relation pp).showing (bit pp)) (kept pp)) :
    let named := Arch.Picked.Shared.named tries placings; let ε a b := KL.Picked.Kits.kitsError (asks + 4608) (a + b)
    (Arch.Picked.Shared.scheme tries planner sealer placings bit).IsSecure (fun pp d => (named pp d).simulator) (fun spec par => KL.Picked.Shared.Admitted copies order sealer (planner.derive spec par)) (fun pp d => (named pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * (9 * Lifetime.turns) / 2 ^ 160 + Lifetime.square / 2 ^ 181 + Lifetime.square / 2 ^ 195 else 1 :=
  Arch.Picked.Shared.isPreprocessingArgument tries planner few sealer placings bit even
/-- The same under a pinned root. -/
theorem isPreprocessingArgument_pickedUnderAPinnedRoot {copies : ℕ} {seatings order kept} (papers : KL.Picked.Root.Papers) (tries : KL.Picked.Root.Tries copies order seatings kept) (planner : OwnRoot.Planner) {asks} (few : asks ≤ 2 ^ 32) (sealer : KL.Picked.Root.Sealer copies asks)
    (placings : Arch.Rooted.Placings copies) (bit : Arch.Rooted.Bit) (even : ∀ pp (passes : pp.Passes copies), (placings pp passes).Even ((Arch.Rooted.relation pp).showing (bit pp)) (kept pp)) :
    let named := Arch.Picked.Rooted.named papers tries placings; let ε a b := KL.Picked.Root.rootedError (asks + 10784) (a + b)
    (Arch.Picked.Rooted.scheme papers tries planner sealer placings bit).IsSecure (fun pp d => (named pp d).simulator) (fun spec par => KL.Picked.Root.Admitted order papers sealer (planner.derive spec par)) (fun pp d => (named pp d).extractor) 0 ε ε
      fun queries => if queries ≤ 2 ^ 64 then (copies + 1) * Lifetime.turns / 2 ^ 156 + Lifetime.square / 2 ^ 182 + Lifetime.square / 2 ^ 195 else 1 :=
  Arch.Picked.Rooted.isPreprocessingArgument papers tries planner few sealer placings bit even
/-- **The verifier of the first is that of 1.** With BLAKE2b for the oracle, steps 5 and 7 say yes just if the files list score and temperature, are cut at their heads, and OnceAccepts holds at the proof's places under the indexer's seals.
On a proof with one opening this is the verifier of 1 (Arch.Top.onceAccepts_iff), and klv pair's answer (Arch.Top.acceptsAll_eq_program). The relation is that of 1 (Arch.Top.right_iff). -/
theorem acceptsAll_eq_onceVerifier {pp} (passes : Keyed.Once.OneSetup.Passes pp) (rules : Keyed.OneSetup.Rules) (placings : Arch.OneSetup.Placings Arch.OneSetup.alone) : let own := Arch.OneSetup.keyed (rules pp passes.toPasses) (placings pp passes.toPasses); let A := own.linking.argument
    let made := (pp.files.sealing.make passes.toPasses.first).evaluate (endRule.on blake2b); let once := pp.files.outer.make.evaluate (endRule.on blake2b)
    Arch.OneSetup.named rules placings pp = own ∧ ∃ keys, A.index.run blake2b = .pure (some keys) ∧ ∀ (places : pp.files.Places) (model safeguard : Keyed.Sealed × Bytes) link (x : Arch.Request) proof,
      (A.acceptsAll keys model.1 safeguard.1 ((), (model.2, safeguard.2), some x, .inr (link, places, proof))).run blake2b =
        PMF.pure (decide (pp.files.allows x.text ∧ Keyed.Top.CutAtHeads pp.files model safeguard link ∧ Keyed.Once.OnceAccepts pp.files places made.tag (pp.files.outer.pack places made.sealed once) x.score model safeguard link x.below proof)) :=
  Arch.Top.acceptsAll_eq_onceVerifier passes rules placings
/-- **Soundness under any seals that pass their checks**, not only the indexer's. The cheater sees the keys and names tag, seals and places last. -/
theorem soundUnderAnySeals {pp} (passes : Keyed.Once.OneSetup.Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) (placing) : let own := Arch.OneSetup.keyed rule placing
    Preprocessing.CheatsAtMost own.argument own.extractor (fun _ => Arch.underSeals (fun _ => pp.files.allows) (Keyed.Once.OneSetup.underSeals passes rule))
      (fun found found' x => ¬∃ weights ∈ found, ∃ safeguard ∈ found', (Arch.OneSetup.relation Arch.OneSetup.alone pp).holds () weights safeguard x.2.2.1) fun a b => indexedError (a + b) :=
  Arch.Top.soundUnderAnySeals passes rule placing
/-- **That verifier is the program's.** With both links or none, on the cut files it says what klv pair says behind klv seal to a well-formed request with its bits.
The game fixes the heads of both commit files first. Programs pin digests alone; for them soundness is soundOnDigests, or 1. -/
theorem underSeals_eq_program {pp} (passes : Keyed.Once.OneSetup.Passes pp) (rule : Keyed.OneSetup.Rule passes.toPasses) {tag sealed commitment safeguardCommitment bytes shared} {links : Option (ByteArray × ByteArray)} {asked veiled answer}
    (answers : OnRequests.Answer pp.files tag sealed (commitment, safeguardCommitment) bytes shared (links.map (·.1), links.map (·.2)) asked veiled answer) {places} (placed : pp.files.readPlaces bytes = some places)
    {i : ℕ} {x : Arch.Request} {file opening} (asks : asked[i]? = some (x.given file opening)) (wellFormed : pp.files.WellFormed x.text x.reply) :
    let (model, safeguard, link) := Keyed.Top.cutAtHeads pp.files commitment safeguardCommitment shared links
    (Arch.underSeals (fun _ => pp.files.allows) (Keyed.Once.OneSetup.underSeals passes rule) model.1 safeguard.1 ((tag, L sealed), (model.2, safeguard.2), x, link, places, Arch.proofWith shared file (L opening))).run blake2b = PMF.pure (answer.1.getD i false) :=
  Arch.Top.underSeals_eq_program passes rule answers placed asks wellFormed
/-- **The game on digests.** After the indexer the cheater names two digests, then brings all files, with heads, tags and seals. If commit files pass, their part is extracted; if the verifier accepts a request, it holds. Its chance is measurable in the hash function (Paths.Outer.wrongRequest_isMeasurable). For a set: Keyed.Once.Rooms.soundOnDigests_onRequests. -/
theorem soundOnDigests {pp} (passes : Keyed.Once.OneSetup.Passes pp) : AnyFiles.After (Keyed.Once.both (Indexed.OneSetup.index passes.toPasses) pp.files.outer.make)
    (pp.files.outer.WrongRequest (fun _ => pp.files.allows) (Paths.takeBoth (pp.files.kernel.takeOnce pp.files.onceFrame)) pp.files.safeguardPart pp.files.extractor pp.files.safeguardExtractor fun _ => pp.files.Holds) indexedError :=
  Keyed.Once.OneSetup.soundOnDigests_onRequests passes
/-- **The games on digests for sets that share a commitment**: the cheater names the digests, and then brings one set's files at any length key, first or total, under any seals. A yes is right, and both digests bind, at the error of one set.
The check asks all sets; its yeses and the premises that no program gives: Joined.notEmpty. For klv commit: Joined.commit_isInTheGame. -/
theorem soundOnDigests_forSharedCommitments {copies : ℕ} {order} {pp : OwnCounts.PublicParameters} (passes : InOrder.OwnCounts.Passes copies order pp) :
    let J := passes.once.beside; let indexers := Keyed.Once.both (Joined.index passes.once) (Keyed.Beside.outers J).make
    OnDigests indexers (Keyed.Beside.WrongRequest J) indexedError ∧ OnDigests indexers (Keyed.Beside.OpensOtherModel J) indexedError ∧ OnDigests indexers (Keyed.Beside.OpensOtherSafeguard J) indexedError := Joined.soundOnDigests_onRequests passes
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll verifyHeld blake Entry.noteOf Keyed.Beside.WrongRequest in
/-- **klv pair plays this game**, behind keep, seal and hold on the files of the key that ran, with split and join or without; with join, short of two bases under one note.
After its yes the score is listed at the key that ran, and reply and bits are right at the key asked; or its files win the game at BLAKE2b. On any seals, places and links. No program reads the order or the bit. -/
theorem pair_isInTheGame {copies : ℕ} {order} {pp : OwnCounts.PublicParameters} (passes : InOrder.OwnCounts.Passes copies order pp) (c : Commitment × (Fin pp.guards → Commitment)) (kit : pp.Kit) (asked : (pp.kit kit).Mode) (bit : Bool)
    {build keptFile sealed out file givenAtHold logAtHold oneTime links heads held} : let room := (if bit then order pp kit asked else asked).1; let told := c.2 (pp.guardOf kit); let J := passes.once.beside
    ((passes.once.each kit).rooms.setup room).KeptAs build keptFile → Entry.sealingAll build (blake false keptFile) keptFile sealed = some out →
    heads ∈ Entry.holding givenAtHold logAtHold c.1 told oneTime links build (blake false file) file → Reached build file heads (c.1, told) out held →
    ∃ tag, ((pp.kit kit).room room).OnceTags (L sealed) tag ∧ ∀ given log batch (bytes : Option ByteArray) requests veiled,
      ∀ x, (x, true) ∈ List.zip requests (verifyHeld log (Entry.held given c.1 told build (blake false held) held) batch bytes requests veiled).1 → ∃ places ∈ ((pp.kit kit).room room).readPlaces (bytes.getD .empty), ∀ trace,
        (((pp.kit kit).room room).allows x.client.1 ∧ ∃ weights ∈ Sets.extractor J.sets c.1 trace, ∃ safeguard ∈ (J.sets kit).safeguardExtractor told trace, let files := (J.sets kit).setup asked.1; let own := Final.Rooms.Weights.at (weights.1 kit) asked.1
          files.ValidOutput own x.client.1 x.client.2.1 ∧ files.IsVerdict own (Final.Rooms.Safeguard.at safeguard asked.1) x.client.1 x.client.2.1 x.bits) ∨
        Keyed.Beside.WrongRequest J (endRule.on blake2b) c trace ⟨kit, .inr (x.request, ((⟨room, places⟩, tag), L sealed, Shared.files { oneTime with batch } told x.client.2.2, Links.files links), L x.opening)⟩ :=
  Joined.pair_playsOnRequests passes c kit asked bit
/-- **Not empty.** Rules exist. Behind klv's keep with the spec's files and par=, its seal and klq's yes, weights and safeguards exist, the indexer's check passes for all numbers within the printed ones,
and the key takes every well-formed request that the files allow. At each allowed temperature each listed score has a right request and one with wrong bits, and a score that allows no gap a wrong reply (Arch.Met). A score is listed (Arch.Top.aScoreIsListed). The other forms: KL/ArchRequestMet. -/
theorem notEmpty : Nonempty Keyed.OneSetup.Rules ∧ ∀ {pin texts statement tokens certificates oneTimeNames batchNames build kept sealed out plans veil report inputs} (spec : Dsl.Files) (parameters : String),
    Dsl.tiedKey pin texts statement spec parameters = some inputs → Entry.keep pin texts certificates oneTimeNames batchNames (some statement) tokens build = some kept → Entry.sealingAll build (blake false kept) kept sealed = some out →
    Klp.checks certificates oneTimeNames batchNames plans veil (some statement) tokens pin texts = some report → report.yes →
    ∃ setup : Setup, setup.KeptAs build kept ∧ setup.Beside certificates oneTimeNames batchNames ∧ Nonempty setup.Weights ∧
      (2 ^ 13 ≤ report.serves ∧ 1 ≤ report.links ∧ Nonempty setup.Safeguard ∧ ∀ requests links,
      let pp : Keyed.OneSetup.PublicParameters := ⟨⟨⟨pin, texts, statement, tokens⟩, setup, plans⟩, spec, parameters, requests, links⟩
      (1 ≤ requests → requests ≤ min report.serves Lifetime.turns → links ≤ min report.links (2 ^ 15) → Keyed.Once.OneSetup.Passes pp) ∧
      Arch.Met (Arch.OneSetup.relation Arch.OneSetup.alone pp) () True setup ∧ Arch.Met (Arch.OneSetup.relation Arch.OneSetup.among pp) () True setup) :=
  ⟨Arch.Top.notEmpty.1.1, Arch.Top.notEmpty.2⟩
/-- **Not empty, for a set**: behind the tie, a seal on each key's kept file and klr's yeses on each key and on all, short of a collision among the digests of their indexes.
Each key has a total one on its terms. A total key takes every well-formed request that its files allow, and at each key each listed score has a right request and one with wrong bits. -/
theorem notEmpty_forRooms : Nonempty Keyed.Rooms.Rule ∧ ∀ {kinds} (rooms : Final.Rooms kinds) (pinned : rooms.Room → Keyed.OneSetup.Pinned) (spec : Dsl.Files) (parameters : String),
    (∀ i, let own := pinned i; (rooms.setup i).Read own.pin own.texts (some own.statement) own.tokens ∧ (Dsl.tiedKey own.pin own.texts own.statement spec parameters).isSome) → ∀ {build : rooms.Room → String}, (∀ i, (rooms.setup i).SealedAllAs (build i)) →
    (∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) →
    ∀ {plans : _ → Option Scrolls} {first : _ → Bool} {lines : _ → Klp.Rooms.Line}, (∀ i, let files := rooms.files i; let own := pinned i
      Klp.Rooms.room files.certificates files.oneTimeNames files.batchNames (plans i) (first i) (some own.statement) own.tokens own.pin own.texts = some (lines i)) →
    Klp.Rooms.alike (List.ofFn lines) ∧ Klp.Rooms.fit (List.ofFn lines) →
    ∃ checked, (∀ i, (plans i).map Klp.Rooms.wide = some (checked i)) ∧ (2 ^ 13 ≤ (lines 0).serves ∧ 1 ≤ (lines 0).links) ∧ (Nonempty rooms.Weights ∧ Nonempty rooms.Safeguard) ∧
      ∀ requests links, 1 ≤ requests → requests ≤ min (lines 0).serves Lifetime.turns → links ≤ min (lines 0).links (2 ^ 15) →
        let pp : Keyed.Rooms.PublicParameters := ⟨⟨rooms.last, kinds, pinned, rooms.files, rooms.further, checked, first⟩, spec, parameters, requests, links⟩
        Keyed.Once.Rooms.Passes pp ∧ ∀ i, (∃ total, ¬first total ∧ (rooms.files total).schedules.terms = (rooms.files i).schedules.terms) ∧
          Arch.Met (Arch.Rooms.relation Arch.Rooms.alone pp) i (¬first i) (pp.room i) ∧ Arch.Met (Arch.Rooms.relation Arch.Rooms.among pp) i (¬first i) (pp.room i) :=
  ⟨Keyed.Once.Rooms.notEmpty.1, Arch.Top.notEmpty_forRooms.2⟩
/-- **The simulator follows the law of the places, and no rule**, for one setup and for a set. -/
theorem oneSimulator : let Same {Key W S} (own other : Preprocessing.Named 256 Key W S Arch.Request Unit) := let S := own.simulator; let S' := other.simulator
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew
    (∀ (pp : Keyed.OneSetup.PublicParameters) (passes : pp.Passes) (rule other : Keyed.OneSetup.Rule passes) placing, Same (Arch.OneSetup.keyed rule placing) (Arch.OneSetup.keyed other placing)) ∧
    ∀ (pp : Keyed.Rooms.PublicParameters) (passes : pp.Passes) (rule other : passes.Rule) placing, Same (Arch.Rooms.keyed rule placing) (Arch.Rooms.keyed other placing) :=
  ⟨Arch.Top.oneSimulator.1, Arch.Top.oneSimulator.2.1⟩
end

/-! ## The compiler. For a set: KL/FinalOnceIndexedRooms. Binding, 4 and 5 for sets, judges, roots, picked files and the single theorem don't go by it. -/

section
open KL.Paths
/-- **Under the batch's seal these are the compiler's output**: protocols and sealing, commitments and extractors, and what a provider or a simulator adds. -/
theorem keyed_isCompiled (setup : Setup) : let modes := setup.indexedLayout.modes setup.kernel.bareKinds id; let kinds := setup.indexedLayout.kinds setup.kernel.bareKinds id
    (modes = setup.tagged ∧ setup.compiled = setup.sealing) ∧
    ((modes.model, modes.safeguard) = (setup.protocols.model, setup.protocols.safeguard) ∧
      setup.extractor = Iop.Family.extractor (T := kinds) setup.indexedIop.direct setup.indexedLayout.toFamilyLayout ∧ setup.safeguardExtractor = Iop.Family.safeguardExtractor (T := kinds) setup.indexedIop.direct setup.indexedLayout.toFamilyLayout) ∧
    setup.adding = setup.compiled.recast ⟨_, setup.indexedLayout.make (Final.Proof.facts setup).2.1.some, fun made _ => made⟩ (.refl _) ℕ :=
  have k := Final.keyed_isCompiled setup; ⟨k.1, k.2.2.2⟩
/-- **And so is the verifier of requests under all keys.** -/
theorem once_isCompiled (setup : Setup) : setup.compiledOnce = setup.outer ∧ setup.requestVerifier = (setup.compiledOnce.verifier fun _ => setup.allows).underRule endRule :=
  OnRequests.verifier_isCompiled setup
/-- **The oracle proof has the properties that the compiler asks**, if the schedules have the form: each keyed verifier is the direct one at the true word, all is sound round by round, with 2^-140 for each of three samples, and the layout is regular. -/
theorem onceIop_isSound (setup : Setup) (formed : setup.FormedOnce) : (setup.indexedIop.Inlines ∧ setup.indexedLayout.OneIndex) ∧ (setup.onceIop.Inlines ∧ setup.onceIop.Plain setup.indexedLayout setup.onceLayout) ∧
    ∃ errors, ∃ sound : setup.indexedIop.RoundByRound (fun _ => setup.ValidOutput) (fun _ => setup.IsVerdict) errors, ∃ _ : setup.onceIop.RoundByRound sound, (errors.string = setupError ∧ errors.index = 1 / 2 ^ 140) ∧
      setup.onceIop.Regular setup.indexedLayout setup.onceLayout setup.kernel.bareKinds id sound (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) (setup.kernel.calls + 2 * (47 + 2 ^ 45) + 2 ^ 47 + 9) 1 :=
  Final.onceIop_isSound setup formed
/-- **1 over many proofs, from the general theorem** (IndexedIop.Onces.compiled_soundOnRequests), at the error of soundnessForManyProofs. -/
theorem once_soundAsCompiled (setup : Setup) (formed : setup.FormedOnce) (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany :=
  OnRequests.soundAsCompiled setup formed variants few
/-- **The step to 4** (IndexedIop.Onces.honest): what the verifier that holds the words of these indexes takes, the compiled verifier takes, pasted, with the packed seals. 4 and 5 below scores and the end rule: Final.once_servesAsCompiledWithBits, once_servesFromTheOracleProofWithBits. -/
theorem once_bridgedAsCompiled (setup : Setup) (formed : setup.FormedOnce) (hash) : let Y := setup.compiledOnce; let made := Y.make.evaluate hash
    Y.Bridges (Y.inner.held (Y.direct made)) (Y.stamp made) hash :=
  Final.once_bridgedAsCompiled setup formed hash
end

/-! ## One setup. In 1, 2 and 6 a cheating prover picks seals, places and links with each proof. -/

section
variable (setup : Setup) (formed : setup.FormedOnce)
include formed
/-- **1.** After a yes the request holds at the extracted weights and safeguard: its score is listed, the reply is within it (score 20 takes all well-formed replies), and the bits are the shown part of the safeguard's verdict. Both commitments bind.
«Listed» means by the key's files. It is the spec's list only behind keep with the spec's files; where files are brought, the provider picks it. -/
theorem soundness : setup.requestVerifier.Sound setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) keyedError ∧
    Binds setup.commit setup.extractor keyedError ∧ Binds setup.commitSafeguard setup.safeguardExtractor keyedError := OnRequests.soundness setup formed
/-- **1 over many proofs.** The provider sees each decision, at up to 42 variants of the prompt. -/
theorem soundnessForManyProofs (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) :
    setup.requestVerifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany := OnRequests.soundnessForManyProofs setup formed variants few
omit formed in
/-- **A request that is given by its slot in the batch**, with bits and without texts. A request passes in full just if its slot and bits pass, its score is listed and its own check passes, under the told safeguard, with a file that names this slot. -/
theorem committedRequest (commitments request) (proof : setup.KeyedProof) (opening) : verifies setup commitments request proof opening ↔ setup.allows request.prompt ∧
    (onceVerifier setup commitments.1 request.prompt request.reply proof ∧ proof.2.2.1.safeguardCommitment = commitments.2) ∧ verifiesCommitted setup commitments (setup.outer.slot proof) request.bits proof opening :=
  verifies_iff_committed ..
/-- **Bits that pass at a slot, without texts, are right for any request whose own check passes at this slot of the same proof**, at a listed score and under the told safeguard. They say nothing if there is none: at such a slot the prover picks the bits. Checks without texts give the provider nothing (OnRequests.soundnessBesideCommitted). -/
theorem committedBits : let verifier := (setup.outer.pairedVerifier fun _ => setup.allows).underRule endRule
    verifier.Sound setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) keyedError ∧
    ∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → verifier.SoundForMany setup.extractor setup.safeguardExtractor (fun _ => setup.Holds) variants keyedErrorForMany := OnRequests.committedBits setup formed
/-- **The same by name.** The two checks may run on any places, seals, commit files and links. If both pass with one name of the batch and one slot, the reply is valid and the bits are right for these texts. Each is one check.
The name is the end of the batch's hash chain, if nothing is sent after the last hash. klv prints no name, and that the Rust verifiers' name is this one has no theorem. For a set: Rooms.OnRequests.bitsByName. By the digest that klv prints: OnRequests.pairedByDigest. -/
theorem bitsByName (variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (setup.outer.verifierByName.underRule endRule).Always variants
    (ByName.PairsHold setup.extractor setup.safeguardExtractor fun _ weights safeguard request => setup.ValidOutput weights request.prompt request.reply ∧ setup.IsVerdict weights safeguard request.prompt request.reply request.bits) keyedErrorForMany :=
  OnRequests.bitsByName setup formed variants few
/-- **A slot binds.** Two requests that pass at one slot of one batch have the same words after the score, the same reply and the same bits, but for collisions. -/
theorem slotBinds (queries) (provider : RandomizedOracleAlgorithm ((Commitment × Commitment) × (OnRequest.Request × setup.KeyedProof × Bytes) × OnRequest.Request × Bytes × Bytes)) (few : provider.QueryBound queries) :
    Prob (do
        let (told, (request, proof, opening), other, file, opening') ← provider
        let first ← (setup.requestVerifier.verify told request (proof, opening)).asExperimentStep
        let second ← (setup.requestVerifier.verify told other (setup.outer.withFile proof file, opening')).asExperimentStep
        pure ((first ∧ second ∧ setup.outer.slot proof = setup.outer.slot (setup.outer.withFile proof file)) ∧ ¬(request.prompt.tail = other.prompt.tail ∧ request.reply = other.reply ∧ request.bits = other.bits))) {won | won} ≤
      collisionError (queries + 2 ^ 49) + 1 / 2 ^ 250 := OnRequests.slotBinds setup formed queries provider few
/-- **2.** At a score that allows no gap (G = 0), each token of an accepted reply is the one that the committed function draws.
In the definition of FlashProve 0.16.0, for the check of the texts, which is part of each yes (committedRequest). On requests: Setup.holds_atExactScore. -/
theorem soundAndBinding (prover : setup.KeyedProver) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) : SoundAndBinding (setup.onceSystemAtClass prover scoreClass) keyedError :=
  Once.soundAndBinding setup formed prover scoreClass exact
/-- **1 over the spec.** The extracted weights are a member of the spec, and the request is in the relation that the spec and its files define on the extracted tensors (theSpecsRelation). -/
theorem soundnessOverTheSpec {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    setup.requestVerifier.Sound setup.extractor setup.safeguardExtractor (fun _ weights safeguard request => (setup.RunsAs weights inputs ∧ setup.Holds weights safeguard request) ∧
      inputs.Holds weights.tensors (safeguard.tensors weights) request.prompt request.reply request.bits) keyedError :=
  (OnRequests.soundnessOverTheSpec setup formed read inputs tie).1
omit formed in
/-- **The spec fixes what is proved.** On requests for which the key has room, the setup's relation is the spec's, without a Judge and a flag that reads it. That one reads neither parameters, key nor plans, and is the same for all files that are tied to one spec, short of two files with one digest. All weights and safeguards hold members, and the logits are the member's. One model block: oneModelOneMember; not empty: Arch.specHasRequests.
Nothing ties a source to fp lower's output. A judge has a key of its own (theSpecsJudge). -/
theorem theSpecsRelation {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    (∀ weights (safeguard : setup.Safeguard) (request : OnRequest.Request), setup.WellFormed request.prompt request.reply → request.prompt ≠ [] →
      (setup.Holds weights safeguard request ↔ inputs.Holds weights.tensors (safeguard.tensors weights) request.prompt request.reply request.bits)) ∧
    (∀ {schedules layout text'} (inputs' : Dsl.Inputs), inputs'.Ties schedules layout text' → inputs.spec = inputs'.spec → ¬FilesCollide inputs inputs' → inputs.Holds = inputs'.Holds) ∧
    ∀ weights, type_of% (logitsAreTheMembers setup read inputs tie weights) ∧ ∀ safeguard, type_of% (blocksAreMembers setup read inputs tie weights safeguard) :=
  ⟨fun w s _ => (Final.theSpecsRelation setup read inputs tie w).2 s _ _ _, fun _ tie' one apart => (oneSpecOneRelation tie tie' one apart).2, fun w => ⟨logitsAreTheMembers setup read inputs tie w, blocksAreMembers setup read inputs tie w⟩⟩
omit formed in
/-- **The admitted weights are the members.** All weights in the format hold a member and, behind klq's yes, each member runs as one that some weights hold. So two such keys of one spec admit the same models, up to equal runs. Members of the blocks are held alike. -/
theorem admittedWeights (provider : Provider setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text) :
    (∀ weights : setup.Weights, inputs.read.Commits weights.tensors) ∧ MembersAreCommitted setup inputs.read ∧
    ∀ blocks, List.Forall₂ (Eval.ConstraintSet.IsMember inputs.read) blocks inputs.read.blocks →
      ∃ safeguard : setup.Safeguard, List.Forall₂ (Eval.ConstraintSet.Alike inputs.read.vocab inputs.read.width) (inputs.read.blocksIn safeguard.alone) blocks :=
  ⟨fun w => (Final.overTheSpec setup read inputs tie w).1, everyMemberIsCommitted provider read inputs tie, fun _ => membersOfBlocksAreCommitted setup read tie provider.accepted⟩
variable {setup}
/-- **6.** One request with its bits in a proof, on one copy. The index is weights and safeguard, the key is both commitments, and a proof is the client's files with the opening of its slot. The routine may follow the secrets. Privacy to 2^64 queries and the copy's count; plans and places are public.
On linked copies: OnRequests.isCommitAndProveArgument_onCopies; in a shared batch: OnRequests.isCommitAndProveArgumentInBatch. -/
theorem isCommitAndProveArgument (standIn provider : Provider setup) (samePlans : standIn.plans = provider.plans) (routines : provider.RoutinesForAll) : let alone := Paths.Placing.alone (fun _ => provider.somePlaces) id fun _ => 0
    IsZKCPArgWith setup.requestRelation (provider.argumentOn alone routines fun _ => True) (bothExtracted setup.extractor setup.safeguardExtractor fun _ => ()) (standIn.simulatorOn setup.stamping alone formed.1) 0
      (fun committerQueries proverQueries => keyedError (committerQueries + proverQueries)) (withOpenings (keyedHidingError setup) provider.batchLimit) :=
  OnRequests.isCommitAndProveArgument formed standIn provider samePlans routines
end
/-- **4 to 6 aren't empty** behind klv's keep and seal and klq's yes on the plans, if the setup has weights. At each listed score a request holds, and fails with other bits; that a score is listed isn't in the type. -/
theorem providersExist (setup : Setup) {build} (sealed : setup.SealedAllAs build) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {plans veil report}
    (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) (yes : report.yes) (some : Nonempty setup.Weights) :
    setup.FormedOnce ∧ ∃ provider : Provider setup, provider.plans = plans ∧ 2 ^ 13 ≤ provider.batchLimit ∧ (∃ budget, provider.Renews budget ∧ 1 ≤ budget.links ∧ budget.batches = report.serves ∧ 2 ^ 13 ≤ budget.batches) ∧
      Nonempty provider.Routines ∧ (∀ safeguard weights, Nonempty (Routine setup provider.plans safeguard weights)) ∧
      (∀ weights, (∃ text, setup.relation.rel weights text ()) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.relation.rel weights text ()) ∧ Nonempty provider.RoutinesForAll ∧
      ∀ secrets : setup.Index, ∀ score < 42, setup.allows [score] → ∃ request : OnRequest.Request, request.prompt.head? = Option.some score ∧ setup.requestRelation.rel secrets request () ∧ ¬setup.requestRelation.rel secrets { request with bits := request.bits + 1 } () :=
  let ⟨provider, a, b, c, d, e, f⟩ := Direct.providersExist setup read runs yes some
  ⟨sealed.formed.1, provider, a, b, c, d, e, f, (routinesForAll_exist.1 provider).1, fun secrets => Six.inAndOut (Six.roomy read runs yes) secrets⟩

/-! ## A set: several length keys on one pair of commitments. The key shows.
In one set or several, where a routine's batch tables miss the rules, the defined prover takes others. On linked copies the number is told, and privacy is less than the definition asks. -/

/-- Length keys that klv kept and sealed have the form that is asked below, unless the digests of two indexes collide. -/
theorem formed_forRooms {kinds} (rooms : Rooms kinds) {build : rooms.Room → String} (sealed : ∀ room, (rooms.setup room).SealedAllAs (build room))
    (noCollision : ∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) : rooms.FormedOnce := rooms.sealedAreFormedOnce sealed noCollision
section
variable {kinds : ℕ → Bool} (rooms : Rooms kinds) (formed : rooms.FormedOnce)
include formed
/-- **1 and 2 for a set**, at the error of one setup. The reply is valid under every length key that takes the request; score and bits are those of the proof's key, whose verifier this is (Rooms.OnRequests.verify_eq_room). Keys may list different scores unless they are kept under one spec (Arch.Top.roomsAllowAlike). -/
theorem soundness_forRooms : (rooms.requestVerifier.Sound rooms.extractor rooms.safeguardExtractor rooms.Holds keyedError ∧ Binds rooms.commit rooms.extractor keyedError ∧ Binds rooms.commitSafeguard rooms.safeguardExtractor keyedError) ∧
    (∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → rooms.requestVerifier.SoundForMany rooms.extractor rooms.safeguardExtractor rooms.Holds variants keyedErrorForMany) ∧
    ∀ prover scoreClass, scoreClass % 7 = 0 → SoundAndBinding (rooms.onceSystemAtClass prover scoreClass) keyedError :=
  ⟨Rooms.OnRequests.soundness rooms formed, Rooms.OnRequests.soundnessForManyProofs rooms formed, Rooms.Once.soundAndBinding rooms formed⟩
variable {rooms}
/-- **6 for a set.** An instance names a total key that takes the request and has places for it, which the verifier tests; score and bits are those of this key, and the proof must name it: the caller's choice of kept key. No program makes this test. On linked copies privacy is asked only of environments that take the copies in turn and keep the budget.
Where the text picks the key: Rooms.OnRequests.isCommitAndProveArgument and _onCopies. With first programs: _keyTold. -/
theorem isCommitAndProveArgument_forRooms (staff : rooms.Staff) (routines : staff.RoutinesForAll) :
    let error committerQueries proverQueries := keyedError (committerQueries + proverQueries)
    (∀ count, 0 < count ∧ count ≤ staff.serves → let named : Paths.Placing _ (rooms.Places × OnRequest.Request) _ := .alone (·.1) (·.2) fun _ => 0
      IsZKCPArgWith (staff.totalRelation named.key named.request) (Rooms.argumentOn named ⟨0, count⟩ routines fun x => staff.Total x.1 x.2) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping named ⟨0, count⟩ formed.1) 0
        error (withOpenings (1 / 2 ^ 146) (min count (2 ^ 15)))) ∧
    ∀ [Lifetime] budget, staff.Renews budget → 0 < budget.batches → let named : Paths.Placing _ ((rooms.Places × OnRequest.Request) × ℕ) _ := .alone (·.1.1) (·.1.2) (·.2)
      IsZKCPArgUnderQuota (staff.totalRelation named.key named.request) (Rooms.argumentOn named budget routines fun x => staff.Total x.1.1 x.1.2) (bothExtracted rooms.extractor rooms.safeguardExtractor fun _ => ()) (staff.simulatorOn rooms.stamping named budget formed.1)
        (·.2) budget 0 error (withOpeningsOnCopies (Lifetime.error (2 ^ 51 + 5 * 2 ^ 47)) budget.links) :=
  Rooms.OnRequests.isCommitAndProveArgument_atTotalKeys formed staff routines
end

/-! ## Several sets on one commitment to the weights.
All begin together; no twins; coins aren't PRF keys. Unfixed is void; pinned public values stand in the line-up. Which sets share a safeguard's commitment is given and shows; there the routines must load equal rows, which no program checks (no premise if no set's safeguard has further rows, which is read, not tested: Beside.servesOnOneTableWithBits). Kept and Masters hold premises on collisions. -/

/-- Sets whose keys klv kept and sealed have the form that is asked below, if on each side all commit programs have an index or none has (klr beside and copy compare it: Sets.indexedAlike_ofLines), and no digests of indexes collide. -/
theorem formed_forKits {last} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Sets.Kept sets)
    (alike : ∀ kit guard, ((sets kit).setup 0).kernel.hasIndex guard = ((sets 0).setup 0).kernel.hasIndex guard) (noCollision : Set.InjOn Bridge.hexDigest {x | ∃ kit room, x ∈ ((sets kit).setup room).onceDigested})
    (sealed : ∀ kit room, ∃ build, ((sets kit).setup room).SealedAllAs build) : Sets.AllFormedOnce sets := kept.formedOnce alike noCollision sealed
/-- **1 and 2 for kept sets**, of one function or several. All commitments bind. After a yes the request holds in the proof's set, and the reply is valid in all sets with its function; up to 16 sets the error is that of one. The prover names the set, and with it the function: compare the spec, which fixes the ending (on the texts: Sets.Once.soundnessByName).
2 holds for a named function, and with one function for all. -/
theorem soundness_forKits {last} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (kept : Sets.Kept sets) (formed : Sets.AllFormedOnce sets) :
    (Binds (Sets.commit sets) (Sets.extractor sets) keyedError ∧ ∀ kit, Binds (sets kit).commitSafeguard (sets kit).safeguardExtractor keyedError) ∧ (Sets.OneFrame sets → let verifier := Sets.requestVerifier sets
      verifier.Sound (Sets.extractor sets) (Sets.safeguardExtractor sets) (Sets.Holds sets) (errorForKits last · 1) ∧
      (∀ variants, (∀ prompt, (variants prompt).length ≤ 42) → verifier.SoundForMany (Sets.extractor sets) (Sets.safeguardExtractor sets) (Sets.Holds sets) variants (errorForKits last)) ∧
      ∀ prover scoreClass, scoreClass % 7 = 0 → (∀ meant : Fin (last + 1), SoundAndBinding (behind (Sets.onceSystemByName sets prover) [meant, scoreClass] fun weights => (sets meant).nextToken (weights.1 meant)) keyedError) ∧
        (Sets.OneModel sets → SoundAndBinding (behind (Sets.onceSystem sets prover) [scoreClass] (Sets.nextToken sets)) keyedError)) :=
  ⟨Sets.OnRequests.commitmentsBind sets, fun one => ⟨(Sets.OnRequests.soundness kept formed one).1, Sets.OnRequests.soundnessForManyProofs kept formed one, fun prover scoreClass exact =>
    ⟨((Sets.Once.soundnessByName kept formed one prover).2 · scoreClass exact), fun all => (Sets.Once.soundnessForManyProofs kept formed all prover).2.2 scoreClass exact⟩⟩⟩
section
open Beside Klp.Rooms
variable [Lifetime] {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit)) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  (budget : Fin (last + 1) → LinkBudget) (batches : ∀ kit, (budget kit).batches ≤ min (lines kit 0).serves (2 ^ 15)) (yes : beside (List.ofFn fun kit => (lines kit 0, (budget kit).links)))
  (free : ∀ kit branch, ((sets kit).setup 0).Unfixed branch) (kept : Sets.Kept sets) (masters : Masters sets (lines · 0))
include lined fit batches yes free kept
/-- **6 for several sets**, of one function or several (short and long bf16), behind klv's keep of each key, klr's yeses on each set and klr beside, short of a collision among the kept files. An instance names set, length key and places. The index has one vector, and the argument's key one commitment, for each safeguard's first table.
At total keys, which the verifier tests (set and key, not the proof's places; no program makes this test), the definition holds in full on first copies, for as many proofs in all as the smallest budget; on linked copies privacy is asked only of environments that take the copies in turn and keep the budget.
In the last part an instance may name first programs too, however they were picked; completeness and privacy are then for the instances that the team's tables can prove. -/
theorem isCommitAndProveArgument_forKits (formed : Sets.AllFormedOnce sets) (serves : ∀ kit, 0 < (budget kit).batches) :
    ∃ (staff : ∀ kit, (sets kit).Staff) (alike : _), (∀ kit room, (plans kit room).map Klp.Rooms.wide = some ((staff kit).plans room) ∧ (staff kit).first room = first kit room) ∧
    let J : Beside := ⟨last, masters.count, fun kit => ⟨sets kit, (staff kit).asAsked, budget kit⟩, masters.of, masters.keeper, masters.keeps, alike⟩
    let error committerQueries proverQueries := errorForKits last (committerQueries + proverQueries) 1
    ((∀ kit, ∃ seat : J.Seat, SeatsAs kit seat) ∧ Nonempty J.Weights ∧ Nonempty J.TeamsForAll ∧ J.HasTeams ∧ ∃ teams : J.Teams, teams.Cover) ∧ ∃ standIn : J.StandIn,
      let once : Paths.Placing _ (Sets.Places sets × OnRequest.Request) Unit := .alone (·.1) (·.2) fun _ => 0; let linked : Paths.Placing _ ((Sets.Places sets × OnRequest.Request) × ℕ) Unit := .alone (·.1.1) (·.1.2) (·.2)
      (∀ teams : J.TeamsForAll, let simulator {X : Type} (P : Paths.Placing (Sets.Places sets) X Unit) := StandIn.simulatorByMasters (J := J) (X := X) P J.making.asExperimentStep (stamped J.own) J.ownStamps standIn (Beside.Proof.formedOfOnce formed.2.1)
        IsZKCPArgWith (J.totalRelation once) (teams.argumentOn once) (bothExtracted (Sets.extractor sets) (Keyed.Beside.someSafeguards J) fun _ => ()) (simulator once) 0 error (onFirstCopies J J.onceError) ∧
        IsZKCPArgUnderQuotas (J.totalRelation linked) (teams.argumentOn linked) (bothExtracted (Sets.extractor sets) (Keyed.Beside.someSafeguards J) fun _ => ()) (simulator linked) (·.1.1.1) (·.2) budget 0 error (withOpeningsOnCopies J.onceError J.links)) ∧
      ∀ teams : J.Teams, IsZKCPArgWhereTaken (requestRelation (J := J) linked.key linked.request) (teams.Takes linked) (teams.argumentOn linked) (bothExtracted (Sets.extractor sets) (Sets.safeguardExtractor sets) fun _ => ())
        (standIn.simulatorOn J.making.asExperimentStep (stamped J.own) J.ownStamps linked (Beside.Proof.formedOfOnce formed.2.1)) (InTurns (·.1.1.1) (·.2) budget) 0 error (withOpeningsOnCopies J.onceError J.links) := by
  obtain ⟨staff, alike, planned, ⟨one, room, seats, ⟨standIn⟩, some⟩, teams, -⟩ := checkedOnMasters sets lined fit budget batches yes free kept masters
  refine ⟨staff, alike, planned, ?_⟩
  intro J error
  choose seat seats using seats
  have common : J.Common := masters.alike.elim (common_ofOwn (J := J)) fun y => common_ofLines (J := J) y.1 (first := (first · 0)) (fun kit => ⟨lined kit 0, (planned kit 0).1⟩) y.2.1 y.2.2
  exact ⟨⟨seatsForEachFunction (J := J) seat seats, some, HasTeams.forAll (J := J) teams, teams, teams_exist (J := J) some teams⟩, standIn,
    fun teams => isCommitAndProveArgument_atTotalKeys (J := J) one common room serves standIn teams kept formed, fun teams => (isCommitAndProveArgumentOnRequests (J := J) one kept formed room serves standIn teams).2⟩
end
/-! ## A spec with a judge. The served key's text has the whole spec, and the judge has a key of its own. All four commitments are told ahead. -/

open OnRequests in
/-- **1 over the whole spec.** The provider brings proofs of the served model and of judges, with any files and seals. Each claim that they show is valid for its spec, judge and flag included, on the secrets that the queries up to the telling hold; up to 42 variants a prompt, at errorForTheText. No one program checks Shown whole. -/
theorem soundnessWithJudges (judges variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (verifierOfTheText judges).Always variants
    (fun told log accepted => ∀ claim : OnRequests.Claim, claim.Shown told accepted → claim.Valid (servedUnder (told.1, told.2.safeguard) log) (namedUnder told.2 log)) (Keyed.errorForTheText judges) :=
  (soundnessOfTheWholeSpec judges variants few).imp fun _ _ _ all claim shown => (all claim shown).valid shown
/-- **The spec fixes a judge's bit.** A tied key gives the bit of member, prompt and question at the written capacity, two keys of one item give one bit (equal tensors, prompt and question, two tokens or more, short of collisions), and the digest in the item fixes the model. Behind klq's yes each member can be committed. -/
theorem theSpecsJudge {judge : Judge} {x : Dsl.Inputs} {name own} (tie : x.Judges judge.schedules judge.layout judge.statement) (judging : x.spec.judging = some (name, own)) :
    (∀ weights safeguard, type_of% (Judge.theSpecsBit tie judging weights safeguard)) ∧
    (∀ {other : Judge} {y : Dsl.Inputs}, y.Judges other.schedules other.layout other.statement → y.spec.judging = some (name, own) → ¬Judge.ModelsCollide x y ∧ ¬FilesCollide x y →
      ∀ {weights safeguard weights' safeguard'}, judge.tensors weights = other.tensors weights' ∧ judge.asks weights safeguard = other.asks weights' safeguard' →
        ∀ start (r : Eval.Request), 2 ≤ r.text.length → (Judge.Bit weights safeguard start r.text ↔ Judge.Bit weights' safeguard' start r.text)) ∧
    type_of% @Judge.namesFixTheModel ∧ ∀ plans (planned : judge.Planned plans), type_of% (@Judge.everyMemberIsCommitted _ _ tie _ planned) :=
  ⟨Judge.theSpecsBit tie judging, fun tie' is apart _ _ _ _ => Judge.oneJudgeOneBit tie tie' ⟨judging, is⟩ apart, @Judge.namesFixTheModel, fun _ planned => @Judge.everyMemberIsCommitted _ _ tie _ planned⟩

end KL.Final.Top
