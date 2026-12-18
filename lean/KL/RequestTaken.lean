-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestTaken.lean: lemmas in the older game of a service (KL/FinalOlder). klv pair says yes to the requests, bits and openings of the defined prover. After KL/FinalOnceTaken. -/
import KL.FinalBits
import KL.FinalOnceTaken
import KL.FinalRequest
import KL.RequestRun
noncomputable section
namespace KL.Final.OnRequests
open KL.Klv KL.Hash KL.Main KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Bits VerifiableInference
open Quick.Run (L)
/-- On the bytes of a batch's files and of what a served client holds, at a listed score: hold= passes, and klv pair says yes to the request with the named bits, which are right, on the sealed file and on what is held of it. -/
def PairTakes (setup : Setup) (score : ClientRequest → Option ℕ) (safeguard : setup.Safeguard) (weights : setup.Weights) (build : String) (out : ByteArray) (log : Bool) (commitment : Commitment) (published : List ProofFiles)
    (places : setup.Places) (files : ProofFiles) (member : ClientRequest) (client : Bytes) (opening : SlotOpening) : Prop :=
  ∃ first ∈ published.head?, ∃ scoreClass ∈ score member, ∃ bits ∈ opening.2, let prompt := scoreClass :: member.prompt; let ids := (commitment, first.safeguardCommitment)
    setup.IsVerdict weights safeguard prompt member.output bits ∧ (setup.allows prompt → ∀ bytes : Option ByteArray, setup.shared = bytes.isSome → setup.readPlaces (bytes.getD .empty) = some places →
      ∀ (shared : Shared) (links : Links), (shared.files ids.2 .empty, links.files) = besideSetup (first.weights, first.safeguardWeights) { files with client := [] } → ∀ own given, L own = client → L given = opening.1 →
        let asked : List Asked := [⟨(prompt, member.output, own), bits, given⟩]
        verifyKept log (Entry.opening none log ids.1 ids.2 shared links build (blake false out) out) shared.batch bytes asked [] = ([true], []) ∧ Once.HoldTakes build out log ids shared links ∧
        ∀ held ∈ Entry.holding none log ids.1 ids.2 shared links build (blake false out) out, verifyHeld log (Entry.held none ids.1 ids.2 build (blake false held) held) shared.batch bytes asked [] = ([true], []))
namespace Proof
attribute [local irreducible] Entry.opening Entry.held Entry.noteOf Entry.fits blake readThin writeThin verifyHeld verifies in
theorem taken {setup : Setup} {build kept sealed out log c places chosen tag client opening} {first files : ProofFiles} {request : OnRequest.Request} (keeps : setup.KeptAs build kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out)
    (took : Check.at (endRule.on blake2b) (setup.sealing.take (places, tag) (setup.outer.own places (L sealed))) = .some ())
    (yes : verifies setup (c, ProofFiles.safeguardCommitment first) request (setup.sealing.proofOf first chosen (tag, L sealed) { files with client }) opening) (bytes : Option ByteArray) (kind : setup.shared = bytes.isSome) (read : setup.readPlaces (bytes.getD .empty) = some chosen)
    (shared : Shared) (links : Links) (laid : (shared.files first.safeguardCommitment .empty, links.files) = besideSetup (first.weights, first.safeguardWeights) { files with client := [] }) (own given) (a : L own = client) (b : L given = opening) :
    let asked : List Asked := [⟨(request.prompt, request.reply, own), request.bits, given⟩]; let ids := (c, first.safeguardCommitment)
    verifyKept log (Entry.opening none log ids.1 ids.2 shared links build (blake false out) out) shared.batch bytes asked [] = ([true], []) ∧ Once.HoldTakes build out log ids shared links ∧
    ∀ held ∈ Entry.holding none log ids.1 ids.2 shared links build (blake false out) out, verifyHeld log (Entry.held none ids.1 ids.2 build (blake false held) held) shared.batch bytes asked [] = ([true], []) := by
  intro asked ids; subst a b
  obtain ⟨_, _, _, _, r, keeps⟩ := keeps
  obtain ⟨other, r', beside, formed, tag', named, all⟩ := program_isTheVerifier keeps seals
  cases (Final.Proof.sameSetup r r' beside).symm
  have fit : Entry.fits none build (Entry.noteOf out) := let ⟨_, _, _, _, _, _, _, _, _, k⟩ := Entry.sealingAll_some seals; k
  obtain rfl : tag = tag' := Subtype.ext <| by
    simp only [PublicFiles.sealing, Guarded.sealing, Guarded.unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at took
    obtain ⟨_, -, _, ⟨⟨x, -⟩, -⟩, ⟨y, -⟩, -⟩ := took
    exact ((List.take_append_drop 32 _).symm.trans (congrArg₂ _ x.symm y)).trans (show tag'.1 = _ from named).symm
  have same : setup.sealing.proofOf first chosen (tag, L sealed) { files with client := L own } = ((chosen, tag), L sealed, shared.files ids.2 own, links.files) := by
    have k := Paths.Sealing.beside_batch (first.weights, first.safeguardWeights) { files with client := [] } files.batch (L own)
    have b : L shared.batch = files.batch := (congrArg (·.1.batch) laid).trans (by unfold besideSetup; split <;> rfl)
    rw [← laid] at k
    exact congrArg (fun y => ((chosen, tag), L sealed, y)) (k.trans (congrArg (fun z => ({ shared.files ids.2 own with batch := z }, links.files)) b.symm))
  rw [same] at yes
  have said {s} (k : Answer setup tag sealed ids (bytes.getD .empty) shared links asked [] s) : s = ([true], []) := by
    unfold Answer at k; rw [read] at k; exact (show s = _ from k).trans (congrArg (fun y => ([y], [])) yes)
  have a := all log ids shared links
  have one := said ((if_pos ⟨fit, kind⟩).mp (a.1 none shared.batch bytes asked []))
  dsimp only at one; refine ⟨one, ?_, fun held m => said ((if_pos ⟨fit, kind⟩).mp (a.2 none log held m none shared.batch bytes asked []))⟩
  unfold Once.HoldTakes Entry.holding
  generalize Entry.opening none log ids.1 ids.2 shared links build (blake false out) out = o at one ⊢
  obtain _ | ⟨kept, _ | heads⟩ := o
  · cases one
  · rw [verifyKept, show ((shutAll (some (kept, none))).bind fun q => q.2.bind _) = none by
      cases e : shutAll (some (kept, none)); rfl
      cases (Option.filter_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1).1; rfl] at one
    cases one
  exact ⟨_, _, rfl, fun a b => by simp only [hold, Option.bind_some, a, if_true, Option.filter_some, b, decide_true]⟩
theorem moved {M P F K Z : Type} {file : K → Option (ℕ × Bytes)} {pick : M → F → Option Z} {T T' : Z → ClientRequest → Bytes → SlotOpening → Prop} {S seat view} {below : ServiceView (proving M P F K)} (k : Accepted (P := P) file pick T S view) (shows : Bits.Shows () openingAt seat below view)
    (imp : ∀ shown ∈ below.batches, ∀ batch ∈ pick shown.1 shown.2.1, ∀ member client opening, T batch member client opening → T' batch member client opening) : Accepted file pick T' (fun _ _ _ => True) view := fun turn mode shared packages e batch p => by
  refine ⟨fun member package opening m own o => ((k turn _ _ _ e batch p).1 member package opening m own o).imp fun _ => .imp_right ?_, fun _ _ _ => trivial⟩
  obtain ⟨-, all, -, made, -⟩ := shows
  rw [made, List.getElem?_zipWith] at e
  split at e; swap; · cases e
  rename_i s a u v; cases e
  exact imp s (List.mem_of_getElem? u) batch p _ _ _
end Proof
open Bits.Proof
variable [Lifetime]
/-- **4 at the programs.** Behind keep and the seal of the indexers' seals, klv pair says yes to what the defined prover hands each served client, at BLAKE2b, on one copy and with renewals. -/
theorem pairSaysYes {setup : Setup} {build kept sealed out} (keeps : setup.KeptAs build kept) (provider : Provider setup) (safeguard weights) (routine : Routine setup provider.plans safeguard weights) {places}
    (made : L sealed = (setup.ownSeals blake2b places).2) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) (log : Bool) :
    let Takes commitment published (batch : setup.Places × (keyedBatches setup.Places).BatchFile) := PairTakes setup (provider.score weights) safeguard weights build out log commitment published batch.1 batch.2.2.1
    (HoldsInEveryRun ((provider.onceService routine).withBits () openingAt seatOf) provider.limits fun hash view => hash = blake2b →
      Accepted fileOf (fun places file => some (places, file)) (Takes view.commitment view.published) (fun _ _ _ => True) view) ∧
    ∀ budget, provider.Renews budget → HoldsInEveryRun ((provider.onceServiceWithLinks routine budget).withBits () openingAt seatInTurn) provider.limitsWithLinks fun hash view => hash = blake2b →
      Accepted fileInTurn batchIn (Takes view.commitment view.published) (fun _ _ _ => True) view := by
  intro Takes
  have formed := (Setup.SealedAllAs.formed ⟨_, _, _, keeps, seals⟩).1
  have k := Once.completeness formed provider safeguard weights routine; have o := Once.sealsAreTheIndexers provider routine
  have step c published (batch : setup.Places × (keyedBatches setup.Places).BatchFile) (own : batch.2.1 = setup.ownSeals blake2b batch.1) member client opening
      (t : provider.TakenBy safeguard weights setup.outer blake2b c published batch member client opening) : Takes c published batch member client opening := by
    obtain ⟨first, m, score, s, bits, told, right, yes⟩ := t
    have mine : batch.2.1 = ((setup.ownSeals blake2b places).1, L sealed) := own.trans (Prod.ext rfl made.symm)
    rw [mine] at yes
    exact ⟨first, m, score, s, bits, told, right, fun a => Proof.taken (request := ⟨_, _, bits⟩) keeps seals (by rw [made]; exact (Once.Proof.ownTaken formed blake2b places).1) (yes a)⟩
  refine ⟨fun run h view seen e => ?_, fun budget renews run h view seen e => ?_⟩ <;> subst e
  · obtain ⟨below, ⟨a, b⟩, shows⟩ := holds (Q := fun h v => _ ∧ _) ((fewAlone provider).1.trans (fewAlone provider).2.2) (fun run h v s => ⟨k.1 run h v s, o.1 run h v s⟩) provider.limits.parts run _ view seen
    refine Proof.moved (takenAlone _ _ _ a shows) shows ?_
    rintro shown m _ ⟨⟩; exact step _ _ _ (b _ m)
  obtain ⟨below, ⟨a, b⟩, shows⟩ := holds (Q := fun h v => _ ∧ _) (turns.1.trans turns.2.2) (fun run h v s => ⟨k.2 budget renews run h v s, o.2 budget run h v s⟩) provider.limitsWithLinks.parts run _ view seen
  refine Proof.moved (takenLinked _ _ _ a shows) shows ?_
  rintro ⟨_ | n, _ | g | _, p⟩ m _ ⟨⟩
  obtain ⟨_, ⟨⟩, e⟩ := b _ m g rfl; exact step _ _ _ e
/-- **The same for rooms**, on the file of the room that ran. -/
theorem pairSaysYes_forRooms {kinds} {rooms : Rooms kinds} (formed : rooms.FormedOnce) {build : rooms.Room → String} {kept sealed out : rooms.Room → ByteArray} (provider : rooms.Provider) {safeguard weights}
    (routine : Rooms.Routine provider.toStaff safeguard weights) (picks : provider.PicksBy routine) (budget) (log : Bool)
    (keeps : ∀ room, (rooms.setup room).KeptAs (build room) (kept room)) (made : ∀ m : rooms.Places, L (sealed m.1) = (rooms.ownSeals blake2b m).2)
    (seals : ∀ room, Entry.sealingAll (build room) (blake false (kept room)) (kept room) (sealed room) = some (out room)) :
    HoldsInEveryRun ((provider.onceService routine budget).withBits () openingAt seatInTurn) provider.limits fun hash view => hash = blake2b →
      Accepted fileInTurn (fun _ file => batchIn file.1 file.2) (fun batch => let room := batch.1.1
        PairTakes (rooms.setup room) (provider.score weights room) (safeguard.at room) (weights.at room) (build room) (out room) log view.commitment view.published batch.1.2 batch.2.2.1) (fun _ _ _ => True) view := by
  rintro run _ view seen rfl
  obtain ⟨below, ⟨a, b⟩, shows⟩ := holds (Q := fun h v => _ ∧ _) (turns.1.trans turns.2.2)
    (fun run h v s => ⟨Compiler.Proof.underRule_of_found (Rooms.Once.Proof.serves formed provider routine picks) (fun _ _ _ => id) run h v s h rfl, Rooms.Once.sealsAreTheIndexers provider routine picks budget run h v s⟩) provider.limits.parts run _ view seen
  refine Proof.moved (takenRooms _ _ _ a shows) shows ?_
  rintro ⟨asked, ⟨_ | n, _ | g | _⟩, p⟩ m _ ⟨⟩ member client opening ⟨first, u, score, s, bits, told, right, yes⟩
  obtain ⟨_, ⟨⟩, e⟩ := b (some n, some (.inl g), p) (by obtain ⟨i, e⟩ := List.mem_iff_getElem?.1 m; exact List.mem_iff_getElem?.2 ⟨i, by simp only [KL.asRun, List.getElem?_map]; erw [e]; rfl⟩) g rfl
  rw [show g.1 = ((rooms.ownSeals blake2b n).1, L (sealed n.1)) from e.trans (Prod.ext rfl (made _).symm)] at yes
  exact ⟨first, u, score, s, bits, told, right, fun a => Proof.taken (request := ⟨_, _, bits⟩) (keeps _) (seals _) (by rw [made n]; exact (Rooms.Once.Proof.ownTaken formed blake2b n).1)
    ((congrArg (·.evaluate blake2b) (Rooms.OnRequests.verify_eq_room rooms formed ..)).symm.trans (yes a))⟩
end KL.Final.OnRequests
