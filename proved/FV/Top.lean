-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The guarantee: whenever the Rust verifier accepts, so does the Lean verifier, for each request with its bits.

   Names under fv are the translation of src by Charon and Aeneas; "= .ok x" says that the Rust function returns x, without a panic.
   Given.lean reads the Rust's arguments as Lean's. Names under KL are the Lean verifier's. "verifies" is the verifier of
   KL.Final.OnRequests.soundness under BLAKE2b, which proves it sound at a Setup, for reply and bits, in the random oracle model.
   The definition of FV.lower needn't be read: the theorem holds of whatever it writes.

   What is not claimed
   * A refusal proves nothing. That the Rust accepts honest proofs is only tested.
   * An accepted reply has a score that its prover chose among the plan's. At the highest scores, if they are listed, any reply is valid. See passes_bar, at the end.
   * "fv hold" alone claims nothing. Its one-time proofs count once a batch is accepted behind them (steps_sound).
   * Judges that a statement names have bits and proofs of their own (TopJudge.lean). A policy's bit on them isn't checked.
   * Bits without texts are right for texts whose own check passes at that slot of the same proof, and say nothing if there are none
     (KL.Final.OnRequests.committedBits). No theorem speaks of the commitment that is printed for a slot, or of slots that aren't given.
   * Nothing here ties the statement and the listed scores to the spec's files. "klv keep" does that if it is given them, and main prints their digests from its note.

   What is trusted, beside Lean's kernel and what KL's theorems assume
   * That the translation means what the binary does: Charon, Aeneas with its models of Rust's library, rustc (Charon reads by one nightly, build.sh builds by another), and
     the processor or browser. The binary has to be built with the file flags. All of the crate (src, and ../third_party/*/proved_*.rs) is safe Rust, and all but its tests and kind.rs is translated.
   * For all builds but the plain ones, fast/: that its files compute the same as those of src that they stand in for (par.rs on threads), and the heap.
   * That the three premises hold when "klv keep", "klv seal" and Exe/Lower.lean have run: Lean's compiler and runtime, and the C compiler that Lake calls.
     check.sh checks that nothing in FV makes the compiled lower differ from the theorem's.
   * That Lean's opaque constants may be read as what is run. The theorem holds whatever they are, but its premises are seen only on that
     reading. They include the size of a word (32 or 64 bits), the functions of src/kind.rs, which say what the target lacks, and the partial defs under keep, seal and lower, such as KL's parsers.
   * That klv, Lower and main are built from the sources that are proved. Each of the last two tests a checksum that the one before it wrote.
   * bin/main.rs, which reads the files, compares spec= with the plan's note,
     puts together each client's words, takes the bits from the prover's line, and prints them, with a slot's commitment.
     It takes an empty ID from the proof, prints names and what the programs bind, and tells a refusal from its own fault.
   * In a browser, the page (web, where narrow.rs rewrites the binary for a 32-bit memory), Rust's library as build.sh builds it, and whoever serves them. That must not be the prover.
   * Whoever ran those programs, if the kept or sealed file, the programs or the heads come from somebody else. That must not be the prover. -/
import FV.Proof.Guarantee
import FV.Proof.OnceId
import FV.Proof.Reading
import KL.FinalRequest
import KL.RequestCommitted
namespace FV
open KL.Final (Setup verifies verifiesCommitted)
open KL (Tag)
open Quick.Run (L)
open fv.files (Committed Batch Client)

/-- The files that a request is checked on, under these seals of the indexes. -/
def proofOf (setup : Setup) (places : setup.Places) (seals : ByteArray) (tag : Tag) (weights safeguard : Committed) (batch : Batch) (receipt : ByteArray) : setup.KeyedProof :=
  ((places, tag), L seals, (batch.shared weights safeguard).files safeguard.commitment receipt, KL.Final.Links.files (weights.link.map file, safeguard.link.map file))

/-- There is a request, and the Lean verifier accepts each, with its bits, under both commitments.
Of one that is given without its texts, it accepts the bits at its slot. -/
def LeanAccepts (setup : Setup) (seals : ByteArray) (tag : Tag) (weights safeguard : Committed) (batch : Batch) : Prop :=
  (batch.clients.val ≠ [] ∨ batch.veiled.val ≠ []) ∧ ∃ places ∈ setup.readPlaces batch.places,
    let ids := (weights.commitment, safeguard.commitment); let proof := proofOf setup places seals tag weights safeguard batch
    (∀ c ∈ batch.clients.val, verifies setup ids c.request (proof (file c.receipt)) (L (file c.opening)) = true) ∧
    ∀ x ∈ batch.veiled.val, verifiesCommitted setup ids x.slot.val x.bits.val (proof .empty) (L (file x.opening)) = true

example := @KL.Final.OnRequests.soundness
example := @KL.Final.OnRequests.committedBits

variable {pin kept seals sealed : ByteArray} {texts : KL.Main.Sources} {certificates : KL.Run.Proofs} {oneTimeNames batchNames : List KL.Bridge.Named}
  {statement : Option String} {tokens build build' : String} {programs : fv.files.Programs}

/-- **The guarantee.** Suppose that "klv keep" has accepted a plan's files, that "klv seal" has accepted the seals of its indexes and written the
file sealed, and that lower has made the programs from that. Then the plan's files are a setup of the form that KL's theorems ask for, the seals
have a tag, and whatever the Rust verifier accepts under these programs, the Lean verifier accepts there.
The two commands make further tests, so their success gives the first two premises (Sound/Note.lean), but for a judge's files, whose plans Lower marks. -/
theorem verify_sound (keeps : KL.Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept)
    (takes : KL.Entry.sealingAll build' (KL.Hash.blake false kept) kept seals = some sealed)
    (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) :
    ∃ (setup : Setup) (tag : Tag), (setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.OnceTags (L seals) tag) ∧
      setup.FormedOnce ∧ ∀ weights safeguard batch,
        fv.verifier.verify programs weights safeguard batch = .ok () → LeanAccepts setup seals tag weights safeguard batch :=
  let ⟨setup, tag, read, formed, h⟩ := Guarantee.sound keeps takes lowers
  ⟨setup, tag, read, formed, fun _ _ _ yes => let ⟨_, _, _, a, b, c⟩ := Guarantee.verify_steps yes; h _ _ _ _ _ _ a b c⟩

/-- The same for a caller who checks a provider's one-time proofs once, and keeps the two heads for its batches. Nothing is claimed of last, the batch's name. -/
theorem steps_sound (keeps : KL.Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept)
    (takes : KL.Entry.sealingAll build' (KL.Hash.blake false kept) kept seals = some sealed)
    (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩) :
    ∃ (setup : Setup) (tag : Tag), (setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.OnceTags (L seals) tag) ∧
      setup.FormedOnce ∧ ∀ weights safeguard head head' batch last,
        fv.once.check programs.weights.deref weights = .ok head → fv.once.check programs.safeguard.deref safeguard = .ok head' →
        fv.batch.check programs.batch.deref head.deref head'.deref batch = .ok last → LeanAccepts setup seals tag weights safeguard batch :=
  Guarantee.sound keeps takes lowers

open KL.Entry KL.Klv in
/-- **The same for the program klv.** Whatever the Rust verifier accepts, the function that "klv pair" runs on the sealed file (KL/Main.lean)
accepts, if the file's note is of klv's build and fits the statement that klv is given. -/
theorem klv_agrees {weights safeguard batch} (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (noted : fits statement build (noteOf sealed) = true) (yes : fv.verifier.verify programs weights safeguard batch = .ok ()) :
    ∃ content ∈ readKept sealed, let asked := batch.clients.val.map (·.asked); let veiled := batch.veiled.val.map (·.asked)
      AllYes asked veiled (verifyKept false (opening statement false weights.commitment safeguard.commitment (batch.shared weights safeguard)
        (weights.link.map file, safeguard.link.map file) build (KL.Hash.blake false sealed) sealed) (file batch.proof)
        (batch.layout.map file <|> if content.papers.spans = 0 then some .empty else none) asked veiled) :=
  Guarantee.agrees lowers noted yes

/-- A one-time proof that "fv commit" accepts alone, "klv commit" accepts, at the id that the call is given or prints, if the plan is no judge's. Nothing is claimed of a link alone. -/
theorem commit_agrees {x : Committed} {front} (lowers : lower sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (noted : KL.Entry.fits statement build (KL.Entry.noteOf sealed) = true) (guard : Bool)
    (yes : fv.once_proof.first (if guard then programs.safeguard else programs.weights).deref 0#u8 x.id x.proof = .ok front) :
    KL.Entry.committing guard statement false x.commitment build (KL.Hash.blake false sealed) sealed (file x.proof) = true :=
  Guarantee.commits lowers noted guard x yes

/-- A head begins with its commitment's id, which is how "fv check" matches kept heads to the ids that it is given. -/
theorem head_id {program given head} (h : fv.once.check program given = .ok head) : given.id.val <+: head.val := Once.id_spec _ _ _ h

/-- There is only one such setup, and one such tag. -/
theorem setup_unique {a b : Setup} {s t : Tag} (ha : a.Read pin texts statement tokens ∧ a.Beside certificates oneTimeNames batchNames ∧ a.OnceTags (L seals) s)
    (hb : b.Read pin texts statement tokens ∧ b.Beside certificates oneTimeNames batchNames ∧ b.OnceTags (L seals) t) : a = b ∧ s = t := by
  obtain rfl := Kept.unique ha.1 hb.1 ha.2.1 hb.2.1
  exact ⟨rfl, Subtype.ext (Eq.trans ha.2.2 (Eq.symm hb.2.2))⟩

/-- The Rust's test of a reply is klv's rule (KL.Reading.reply, as in KL.Entry.exit_zero), on a line of the client's that says the same. -/
theorem passes_eq {client : Client} {own answer} {line : KL.Entry.Own} (told : Reading.Told own line.ending line.limit line.cut line.beyond)
    (temperature : line.temperature = client.request.prompt.getD 9 0) (prompt : line.prompt = client.request.prompt.drop 10)
    (answers : fv.reading.passes client own = .ok answer) :
    answer = (KL.Reading.reply (KL.Entry.seen line client.asked.client true)).2 :=
  Reading.passes_spec client _ told temperature prompt _ answers

/-- **Exit code 0.** "fv verify" and "fv check" give it only if the verifier accepts and every reply passes this test; if one doesn't, or a request has no texts, they give 2.
A reply that passes has a score under klv's bar. KL.Entry.Bar.mean says what that means. -/
theorem passes_bar {client own} (passes : fv.reading.passes client own = .ok true) :
    KL.Entry.Bar (KL.Ends.request client.request.prompt client.request.reply) :=
  Reading.passes_bar client own _ passes rfl
end FV
