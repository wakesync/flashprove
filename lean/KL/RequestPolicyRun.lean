-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestPolicyRun.lean: klv pair and klv judge play the game of KL/FinalWholeSpec under BLAKE2b. -/
import KL.FinalWholeSpec
import KL.FinalOncePolicyRun
import KL.RequestJudge
noncomputable section
namespace KL.Final.OnRequests
open KL.Klv KL.Hash KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Dsl (Inputs)
open Quick.Run (L)
variable {judges : ℕ} (told : Commitment × ToldAhead judges) (claim : Claim) (own : Entry.Own)
/-- The files with proofs that the calls on one key read. A line has a receipt and an opening. -/
structure Read where
  texts : Sources
  sealed : ByteArray
  shared : Shared
  links : Links
  batches : List (ByteArray × List Entry.Sent)
/-- The proof lies in these files. -/
def Read.Has (read : Read) : (verifierOfTheText judges).Proof → Prop :=
  let line {Place} (c) (π : (Place × Bytes × ProofFiles × LinkFiles) × Bytes) := ∃ b ∈ read.batches, ∃ line ∈ b.2, (π.1.2, π.2) = ((L read.sealed, Shared.files { read.shared with batch := b.1 } c line.receipt, read.links.files), L line.opening)
  fun | .inl (.inl π) => π.1.1.texts = read.texts ∧ line told.2.safeguard π.2
      | .inl (.inr (j, π)) => π.1.1.texts = read.texts ∧ line (told.2.judge j).2 π.2
      | .inr ((j, x), π) => x.1.texts = read.texts ∧ π = ((x.1.kernel.stampAt x.1.kernel.ownLength · (L read.sealed)), read.shared.files (told.2.judge j).2 .empty, read.links.files)
/-- klv judge says yes to the bit for this request, behind keep, seal and hold. The model block is read with the files that keep was given. -/
def RanJudge (read : Read) (x : String × Dsl.Judge) : Prop := ∃ j, told.2.name j = x.1 ∧ let ids := told.2.judge j; ∃ pin certificates oneTimeNames batchNames statement build data given atHold mark,
  (∀ y : Inputs, Dsl.readKey statement = .ok (y.spec, y.parameters, y.key) → y.data = data ∧ y.given = none → claim.named x.2.model = y.read) ∧
  ∃ kept ∈ Entry.Judge.keepSpecified pin read.texts certificates oneTimeNames batchNames statement build data, ∃ out ∈ Entry.sealingAll mark (blake false kept) kept read.sealed, ∃ held ∈ Entry.holding given atHold ids.1 ids.2 read.shared read.links mark (blake false out) out,
    ∃ file ∈ Entry.held (some statement) ids.1 ids.2 mark (blake false held) held, ∃ start ∈ Entry.Judge.names claim.spec statement x.1, ∃ log, ∃ owns : List Entry.Own,
      (own, some (claim.others x.1)) ∈ owns.zip (Entry.Judge.verify (Entry.Judge.within file.papers.terms statement) (Says.Judging.ofText statement).length start (read.batches.map fun b => (verifyHeld log (some file) b.1 none, b.2)) owns)
abbrev Sent (judges : ℕ) : Type := OnRequest.Request × (verifierOfTheText judges).Proof
/-- What the game's verifier accepts of these proofs under BLAKE2b. -/
def Accepted (sent : List (Sent judges)) (key : (verifierOfTheText judges).Key) (request : OnRequest.Request) : Prop :=
  ∃ proof, (request, proof) ∈ sent ∧ (verifierOfTheText judges).key proof = key ∧ ((verifierOfTheText judges).verify told request proof).evaluate blake2b = true
variable {told claim own}
attribute [local irreducible] Entry.opening Entry.holding Entry.held Entry.keep Entry.Judge.keep Entry.sealingAll blake Entry.fits Entry.noteOf verifyHeld in
set_option maxHeartbeats 2000000 in
theorem Proof.judged {read z} (i : z ∈ claim.spec.judges) (text : claim.asked.text = own.prompt ++ own.reply) (ran : RanJudge told claim own read z) :
    ∃ x y : Sent judges, (read.Has told x.2 ∧ read.Has told y.2) ∧ ∀ sent, x ∈ sent → y ∈ sent → claim.Judged told (Accepted told sent) z := by
  obtain ⟨texts, sealed, shared, links, batches⟩ := read
  obtain ⟨j, seat, _, _, _, _, _, _, _, _, _, _, named, _, keeps, _, seals, _, holds, _, opens, start, m, log, owns, yes⟩ := ran
  obtain ⟨tied, keeps⟩ := Option.ite_none_right_eq_some.1 keeps
  obtain ⟨J, read, rfl, formed, tag, all⟩ := judge_isTheVerifier keeps seals
  have passes := Once.Proof.holdPasses keeps seals holds read.2
  obtain ⟨⟨fine, y, i', name, found⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
  obtain rfl : y = z := List.inj_on_of_nodup_map (Dsl.Spec.outerBits_apart fine) i' i name
  obtain ⟨u, ⟨rfl, plain⟩, tie⟩ := Dsl.judges_of tied read.2.1; rw [read.2.2.1] at tie
  let T := J.schedules; let P : PickedJudge := ⟨J, _, read.2, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
  have F : P.FormedOnce := have k := formed.1; ⟨⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8⟩, ⟨fun g => by have := formed.2.1.1 g; cases g <;> exact this, formed.2.1.2⟩,
    fun a => formed.2.2.1 fun g => by have := a g; cases g <;> exact this, fun g a => by have := formed.2.2.2 g; cases g <;> exact this a⟩
  have k := Judge.Proof.naming J
  have t : P.onceTie.evaluate blake2b = true := Tie.onceTie_blake (Tie.tie_blake (T := T) (by simpa [Entry.hashed] using read.2.2.2.1) (Judge.Proof.named J).2.2.2 J.listed.2.1 nofun k.1 k.2.1 k.2.2 Tie.index_blake) J.listed.2.1
  let x : Sent judges := (⟨[], [], 0⟩, .inr ((j, ⟨P, F⟩), (P.kernel.stampAt P.kernel.ownLength · (L sealed)), shared.files (told.2.judge j).2 .empty, Links.files links))
  have held sent (i : x ∈ sent) : Accepted told sent (.inr (j, ⟨P, F⟩)) ⟨[], [], 0⟩ := ⟨_, i, rfl, by
    simp only [verifierOfTheText, PickedJudge.onceHold, evaluate_bind, evaluate_pure, t, Bool.true_and, evaluate_underRule]; exact congrArg Option.isSome passes⟩
  have ties := And.intro found (⟨u, plain, tie, named u tie.whole ⟨rfl, plain⟩⟩ : ∃ u : Inputs, u.given = none ∧ u.Judges J.schedules J.layout J.statement ∧ claim.named y.2.model = u.read)
  unfold Claim.Judged; rw [text]
  obtain ⟨two, no | ⟨room, r, ⟨b, mb, s, ms, u⟩, e⟩⟩ := (all _ _ _ _ _ _ _ holds _ _ opens).2 log _ batches owns own _ yes
  · exact ⟨x, x, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, fun sent i _ => ⟨j, seat, ⟨P, F⟩, ties, ⟨_, held _ i⟩, two, .inl no⟩⟩
  refine ⟨x, (_, .inl (.inr (j, ⟨⟨P, F⟩, J.proofIn tag sealed _ shared links b.1 s⟩))), ⟨⟨rfl, rfl⟩, rfl, b, mb, s, ms, rfl⟩, fun sent i i' => ⟨j, seat, ⟨P, F⟩, ties, ⟨_, held _ i⟩, two, .inr ⟨room, r, ⟨_, i', rfl, ?_⟩, e⟩⟩⟩
  simp only [verifierOfTheText, Sum.elim_inr, evaluate_bind, evaluate_pure, t, Bool.true_and]; exact u
attribute [local irreducible] Entry.opening Entry.holding Entry.held Entry.keep Entry.Judge.keep Entry.sealingAll blake Entry.fits Entry.noteOf verifyKept verifyHeld in
/-- **The programs play this game.** klv pair says yes to a request with its bits, behind keep and seal under the key's text, which is tied to the served spec and holds the whole spec (readServed), with or without a hold; klv judge says yes to each judge's bit. Then the claim is shown, by proofs in the files that these calls read: one, and two more for each judge. -/
theorem shown_byThePrograms {pin texts certificates oneTimeNames batchNames text tokens build kept sealed out spec parameters} (keeps : Entry.keep pin texts certificates oneTimeNames batchNames (some text) tokens build = some kept)
    (tied : Dsl.tiedKey pin texts text spec parameters = some claim.served) (whole : Dsl.readServed text = .ok claim.spec)
    (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) (shared links batch places) {asked veiled answer sent} (read : String → Read) :
    let Said (answer : Verdicts) := ∃ log second, answer = verifyKept log (Entry.opening second log told.1 told.2.safeguard shared links build (blake false out) out) batch places asked veiled ∨
      ∃ atHold log', ∃ held ∈ Entry.holding atHold log' told.1 told.2.safeguard shared links build (blake false out) out, answer = verifyHeld log (Entry.held second told.1 told.2.safeguard build (blake false held) held) batch places asked veiled
    let x := Entry.asked sent own
    Said answer → (x, true) ∈ List.zip asked answer.1 → claim.request = x.request → (∀ y ∈ claim.spec.judges, RanJudge told claim own (read y.1) y) →
    ∃ proofs : List (Sent judges), proofs.length = 1 + 2 * claim.spec.judges.length ∧
      (∀ y ∈ proofs, Read.Has told ⟨texts, sealed, shared, links, [(batch, sent)]⟩ y.2 ∨ ∃ name, (read name).Has told y.2) ∧ claim.Shown told (Accepted told proofs) := by
  intro Said x a yes same judged
  obtain ⟨setup, kept', -, formed, tag, -, k⟩ := program_isTheVerifier keeps seals
  have answers : Answer setup tag sealed (told.1, told.2.safeguard) (places.getD .empty) { shared with batch } links asked veiled answer ∨ answer = noToAll asked veiled := by
    obtain ⟨log, second, rfl | ⟨_, _, _, m, rfl⟩⟩ := a
    · have := (k log (told.1, told.2.safeguard) shared links).1 second batch places asked veiled; split at this; exacts [.inl this, .inr this]
    · have := (k log (told.1, told.2.safeguard) shared links).2 _ _ _ m second batch places asked veiled; split at this; exacts [.inl this, .inr this]
  have no (e : answer = noToAll asked veiled) : False := by rw [e] at yes; exact absurd (Final.Proof.zipped (f := fun _ => false) yes) nofun
  obtain ⟨P, alike, st, ⟨rfl, own'⟩, tie⟩ := Once.anyFiles_atTheProgram setup kept' ⟨formed, Once.sealed_isUnlisted keeps seals kept'⟩
  replace a := answers.resolve_right no; rw [← alike] at a; unfold Answer at a
  cases e : P.1.files.readPlaces (places.getD .empty) <;> rw [e] at a; · exact (no a).elim
  rename_i m; rw [show answer = _ from a] at yes; replace yes := Final.Proof.zipped yes
  have asks : claim.asked.text = own.prompt ++ own.reply := by rw [Claim.asked, same]; exact Entry.asked_text ((verifies_iff ..).1 yes).1
  choose u v has shown using fun t : {t // t ∈ claim.spec.judges} => Proof.judged t.2 asks (judged t t.2)
  have ties := (tiedKey_ties _ kept' tied).1
  refine ⟨(x.request, .inl (.inl ⟨P, ((m, tag), L sealed, Shared.files { shared with batch } told.2.safeguard x.client.2.2, Links.files links), L x.opening⟩)) :: (claim.spec.judges.attach.map u ++ claim.spec.judges.attach.map v), by simp; omega, ?_,
    ⟨?_, ⟨P, m⟩, ⟨_, by rw [same]; exact .head _, rfl, ?_⟩, text, st, ties⟩, fun t i => shown ⟨t, i⟩ _ (by simp [List.mem_map_of_mem (f := u) (List.mem_attach _ ⟨t, i⟩)]) (by simp [List.mem_map_of_mem (f := v) (List.mem_attach _ ⟨t, i⟩)])⟩
  · simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    refine ⟨.inl ⟨own', _, .head _, ?_⟩, fun t _ => .inr ⟨_, (has t).1⟩, fun t _ => .inr ⟨_, (has t).2⟩⟩
    have a := ((verifies_iff ..).1 yes).1; unfold x Entry.asked Entry.client at a ⊢
    cases f : sent.find? (·.number = own.number) <;> simp only [f] at a ⊢; · cases a
    exact ⟨_, List.mem_of_find?_eq_some f, rfl⟩
  · rw [Dsl.readServed, Dsl.readKey_keyText (Dsl.ok_of ties.whole.1)] at whole; obtain ⟨_, e, whole⟩ := Dsl.bind_ok whole; obtain rfl := Except.ok.inj e; obtain ⟨_, -, whole⟩ := Dsl.bind_ok whole; split at whole; exacts [(nomatch whole), Except.ok.inj whole]
  rw [same]; simp only [verifierOfTheText, evaluate_bind, evaluate_pure, tie, Bool.true_and]; exact yes
end KL.Final.OnRequests
