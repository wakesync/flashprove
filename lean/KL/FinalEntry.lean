-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalEntry.lean: klv pair on pinned texts, on a kept file and on a held file is the executable verifier, and each of its yeses comes from a setup. -/
import KL.Door
import KL.Final
import KL.EntrySplit
namespace KL.Final
open KL.Klv KL.Main KL.Hash FlashProve.Compiler
open Quick.Run (L)
/-- How texts give programs and a layout: by the parser, or behind an open door by any map. -/
class Intake where
  door : Door
  parse : Sources → Option (Papers × Bridge.Setup)
  plain : ¬door.lets True → parse = fun texts => match papers texts with | .ok (T, true) => some (T, Bridge.laidBy (laidOf texts)) | _ => none
instance fromTexts : Intake := ⟨.shut, fun texts => match papers texts with | .ok (T, true) => some (T, Bridge.laidBy (laidOf texts)) | _ => none, fun _ => rfl⟩
theorem Intake.either (s : Intake) : s.door.lets True ∨ s = fromTexts := (em _).imp_right fun k => by
  obtain ⟨⟨d, _⟩, _, e⟩ := s; cases e k; obtain rfl : d = fun _ => false := funext (Door.not_lets k); rfl
theorem shut_cond {α} {a b : α} : (bif fromTexts.door.lets True then a else b) = b := rfl
theorem parse_iff {texts T Y} : fromTexts.parse texts = some (T, Y) ↔ papers texts = .ok (T, true) ∧ Bridge.laidBy (laidOf texts) = Y := by
  show (match papers texts with | .ok (T, true) => _ | _ => _) = _ ↔ _; split <;> simp_all
/-- The texts have the pin's digest, are read as these files and pass the checks of the closed lists and the first bytes. The statement, or its absence, decides on the further settings. -/
structure PublicFiles.Read [source : Intake] (files : PublicFiles) (pin : ByteArray) (texts : Sources) (statement : Option String) (tokens : String) : Prop where
  pinned : L (pinOf texts) = L pin
  parsed : source.parse texts = some (files.schedules, files.layout)
  lists : source.door.lets True ∨ Entry.listed files.certificates files.schedules files.layout ∧ Entry.hashed texts files.schedules
  stated : if Entry.stated statement files.schedules files.layout then files.further = none else files.further ≠ none ∧ files.further = Entry.further statement tokens files.schedules files.layout
  kind : files.shared = !files.schedules.lists.isEmpty
theorem PublicFiles.Read.read {files : PublicFiles} {pin texts statement tokens} (r : files.Read pin texts statement tokens) : papers texts = .ok (files.schedules, true) ∧ Bridge.laidBy (laidOf texts) = files.layout := parse_iff.1 r.parsed
theorem PublicFiles.Read.listed {files : PublicFiles} {pin texts statement tokens} (r : files.Read pin texts statement tokens) :
    Entry.listed files.certificates files.schedules files.layout ∧ Entry.hashed texts files.schedules := r.lists.resolve_left nofun
/-- The side files, which aren't pinned. -/
def PublicFiles.Beside (files : PublicFiles) (certificates : Run.Proofs) (oneTimeNames batchNames : List Bridge.Named) : Prop :=
  files.certificates = certificates ∧ files.oneTimeNames = oneTimeNames ∧ files.batchNames = batchNames

theorem Proof.listedNamed (files : PublicFiles) (listed : Entry.listed files.certificates files.schedules files.layout) : files.Listed (Bridge.indexTied files.schedules) := by
  simp only [Entry.listed, told, dbgTrace, Bool.and_eq_true, List.isEmpty_iff, Option.isSome_iff_exists, Option.filter_eq_some_iff] at listed
  obtain ⟨⟨⟨⟨_, -, d⟩, _, -, a⟩, _, -, b⟩, c⟩ := listed
  exact ⟨a, b, c, (of_decide_eq_true d).1⟩
theorem Proof.listed (files : PublicFiles) (listed : Entry.listed files.certificates files.schedules files.layout) : files.Listed := (Proof.listedNamed _ listed).imp_right (.imp_left fun k => ⟨Bridge.tied_few k, .inr k⟩)
theorem PublicFiles.Read.named {files : PublicFiles} {pin texts statement tokens} (r : files.Read pin texts statement tokens) : Bridge.indexTied files.schedules := (Proof.listedNamed _ r.listed.1).2.1
theorem Proof.found {pin texts statement tokens T} (files : Files) (pinned : L (pinOf texts) = L pin) (read : papers texts = .ok (T, true))
    (e : files.schedules = T ∧ files.layout = Bridge.laidBy (laidOf texts)) (listed : Entry.listed files.certificates files.schedules files.layout ∧ Entry.hashed texts files.schedules)
    (some : ¬Entry.stated statement files.schedules files.layout → Entry.further statement tokens files.schedules files.layout ≠ none) :
    PublicFiles.Read ⟨files, if Entry.stated statement files.schedules files.layout then none else Entry.further statement tokens files.schedules files.layout, !files.schedules.lists.isEmpty⟩ pin texts statement tokens :=
  ⟨pinned, parse_iff.2 ⟨e.1 ▸ read, e.2.symm⟩, .inr listed, by dsimp only; split_ifs with y; exacts [rfl, ⟨some y, rfl⟩], rfl⟩

/-- **On the texts.** -/
theorem pair_eq_executableVerifier [SlotsRead] {files : PublicFiles} {pin texts statement tokens} (read : files.Read pin texts statement tokens) (places : Option ByteArray) (kind : files.shared = places.isSome)
    (log commitment safeguardCommitment shared links clients evidence) :
    Entry.onTexts clients evidence pin texts files.certificates files.oneTimeNames files.batchNames statement tokens log commitment safeguardCommitment shared places links =
      executableVerifier files log commitment safeguardCommitment (places.getD .empty) shared links clients evidence := by
  have same : ¬files.schedules.lists.isEmpty ≠ places.isNone := by have := kind.symm.trans read.kind; revert this; cases places <;> cases files.schedules.lists.isEmpty <;> simp
  obtain ⟨_, X, _⟩ := files; cases kind; have k := read.stated
  simp only [Entry.onTexts, Main.pinned, if_pos read.pinned, read.read.1, read.read.2, if_pos read.listed, Entry.onPapers, if_neg same]
  split <;> rename_i y
  · obtain rfl : X = none := by rwa [if_pos y] at k
    simp only [Entry.program]
    cases places; swap; rfl
    exact (apply_ite (fun g : List Client → List ByteArray → Entry.Said => g clients evidence) ..).symm
  · rw [if_neg y] at k; rw [← k.2]; obtain _ | X := X; exact absurd rfl k.1
    cases places; swap; rfl
    exact (apply_ite (fun g : List Client → List ByteArray → Entry.Said => g clients evidence) ..).symm
/-- **Every answer but "no to all" is the executable's at a setup.** -/
theorem yes_givesSetup [SlotsRead] (pin texts certificates oneTimeNames batchNames statement tokens) (log commitment safeguardCommitment shared places links clients evidence) :
    let answer := Entry.onTexts clients evidence pin texts certificates oneTimeNames batchNames statement tokens log commitment safeguardCommitment shared places links
    answer = Entry.no clients ∨ ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧ setup.shared = places.isSome ∧
      answer = executableVerifier setup log commitment safeguardCommitment (places.getD .empty) shared links clients evidence := by
  refine or_iff_not_imp_left.2 fun some => ?_
  obtain ⟨p, T, r, z, y, k⟩ := (Entry.onTexts_eq ..).resolve_left some
  have read := Proof.found (tokens := tokens) (statement := statement) ⟨T, certificates, Bridge.laidBy (laidOf texts), oneTimeNames, batchNames⟩ p r ⟨rfl, rfl⟩ z fun n => by
    obtain ⟨a, m, i, t, -⟩ := k.resolve_left (n ·.1); cases m; exact (if_pos ⟨i, t⟩).trans_ne nofun
  replace y : (!T.lists.isEmpty) = places.isSome := by rw [y]; cases places <;> rfl
  have e := pair_eq_executableVerifier read places y log commitment safeguardCommitment shared links clients evidence
  exact ⟨⟨_, by_contra fun n => some (e.trans (Proof.refuses _ n ..)), Proof.listed _ read.listed.1⟩, read, ⟨rfl, rfl, rfl⟩, y, e⟩
theorem Proof.quiet (given log log') : Entry.holding given log = Entry.holding given log' := by
  have say {β} (l s) (x : Unit → β) : Act.say l s x = x () := by cases l <;> rfl
  have r {α} : Act.rounds (α := α) log = Act.rounds log' := by funext mk works tree out a; induction a <;> funext h i j <;> simp only [Act.rounds, Act.Held.check, *]
  have t (T) : Klv.tied T log = Klv.tied T log' := by funext; simp only [Klv.tied, r]
  have o (T) : Klv.once T log = Klv.once T log' := by funext; simp only [Klv.once, t]
  have h : Kept.heads log = Kept.heads log' := by funext; simp only [Kept.heads, t, o]
  have p : Klv.opened log = Klv.opened log' := by unfold Klv.opened; rw [h]
  have q : Entry.opening given log = Entry.opening given log' := by unfold Entry.opening; rw [p]
  unfold Entry.holding; rw [q]
attribute [local irreducible] keepOn onKept Klv.opened hold unheld Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept in
/-- **Behind one's own keep and hold, klv pair is the executable at the setup that keep read**, if the file is this build's, a statement given a second time has the same label, and places come just with shared slots.
It says no to all in the other cases, on files with other digests, and on a held file under other commitments. -/
theorem keptAndHeld_eq_executableVerifier [SlotsRead] {pin texts certificates oneTimeNames batchNames statement tokens build kept}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) :
    ∃ setup : Setup, setup.Read pin texts statement tokens ∧ setup.Beside certificates oneTimeNames batchNames ∧
      Entry.checked (Entry.noteOf kept) = Entry.label statement ∧ ∀ log commitment safeguardCommitment shared links,
      let answer given batchProof (places : Option ByteArray) clients evidence := if Entry.fits given build (Entry.noteOf kept) ∧ setup.shared = places.isSome then
        executableVerifier setup log commitment safeguardCommitment (places.getD .empty) { shared with batch := batchProof } links clients evidence else Entry.no clients
      let onKept file given := onOpened log (Entry.opening given log commitment safeguardCommitment shared links build (blake false kept) file)
      onKept kept = answer ∧ (∀ other, L (blake false other) ≠ L (blake false kept) → onKept other = fun _ _ _ clients _ => Entry.no clients) ∧
      ∀ given logAtHold, ∀ held ∈ Entry.holding given logAtHold commitment safeguardCommitment shared links build (blake false kept) kept,
        let onHeld file ids given := onHeld log (Entry.held given (Prod.fst ids) (Prod.snd ids) build (blake false held) file)
        onHeld held (commitment, safeguardCommitment) = answer ∧ ∀ other ids, L (blake false other) ≠ L (blake false held) ∨
          other = held ∧ ids.map digestBytes digestBytes ≠ (digestBytes commitment, digestBytes safeguardCommitment) → onHeld other ids = fun _ _ _ clients _ => Entry.no clients := by
  obtain ⟨h, n⟩ := Option.filter_eq_some_iff.1 keeps
  obtain ⟨p, T, r, e⟩ := (pinned_eq ..).resolve_left (h.trans_ne nofun)
  replace h := e.symm.trans h; dsimp only at h; generalize l : Bridge.laidBy (laidOf texts) = laid at h
  obtain ⟨z, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold Entry.keepPapers at h; extract_lets note at h; clear_value note
  have read := Proof.found (tokens := tokens) (statement := statement) ⟨T, certificates, laid, oneTimeNames, batchNames⟩ p r ⟨rfl, l.symm⟩ z fun n e => by
    rw [if_neg n, e] at h; cases h
  generalize q : PublicFiles.mk _ _ _ = path at read
  obtain ⟨⟨write, h⟩, sh, rfl⟩ : (∃ write, keepOn write readKept T.thin (path.ahead ()) = some kept) ∧ (path.shared = !T.lists.isEmpty) ∧ T = path.schedules := by
    subst q; refine ⟨?_, rfl, rfl⟩; dsimp only; split at h
    · rw [keepThin] at h; rw [if_pos ‹_›]; refine ⟨_, .trans (congrArg _ ?_) h⟩
      cases T.lists <;> rfl
    · obtain ⟨q, m, h⟩ := Option.bind_eq_some_iff.1 h; rw [if_neg ‹_›, m]; exact ⟨_, h⟩
  refine ⟨⟨path, by unfold keepOn at h; exact Option.isSome_iff_exists.2 ((Option.bind_eq_some_iff.1 h).imp fun _ => And.left), Proof.listed _ read.listed.1⟩, read, (q ▸ ⟨rfl, rfl, rfl⟩ : path.Beside _ _ _), of_decide_eq_true n, ?_⟩
  intro log c c' f links answer onKept'
  have first : onKept' kept = answer := by
    funext given proof places all evidence
    simp only [onKept', answer, Entry.opening]
    by_cases fit : Entry.fits given build (Entry.noteOf kept); swap; · rw [if_neg fit, if_neg (fit ·.1)]; rfl
    rw [if_pos fit, onOpened_eq]
    have k := onKept_on log c c' { f with batch := proof } write readKept h links all evidence
    by_cases kind : path.shared = places.isSome; swap
    · rw [if_neg (kind ·.2)]; exact Entry.other_layout all evidence log c c' _ places links h fun e => kind (by rw [sh, show path.schedules.lists.isEmpty = _ from e]; cases places <;> rfl)
    rw [if_pos ⟨fit, kind⟩, executableVerifier, kind]; rw [sh] at kind
    cases places; swap; · exact k.2.1 (by simpa using kind) _
    have := k.1 (by simpa using kind)
    rw [if_neg (by simp)]; split <;> rename_i g; exacts [g ▸ this.1, this.2 g]
  refine ⟨first, fun other ne => ?_, fun given log' held m => ?_⟩
  · funext given proof places all evidence
    simp only [onKept', Entry.opening]; split; swap; rfl
    rw [onOpened_eq]; exact (onKept_on log c c' _ write readKept h links all evidence).2.2 other places ne
  rw [Proof.quiet _ log' log] at m
  obtain ⟨m, n⟩ := Option.filter_eq_some_iff.1 m; replace n := of_decide_eq_true n
  have fit : Entry.fits given build (Entry.noteOf kept) := by_contra fun y => by rw [Entry.opening, if_neg y] at m; unfold hold at m; cases m
  refine ⟨?_, fun other ids ne => ?_⟩ <;> funext given' proof places all evidence <;> have e := onThin_eq log c c' _ _ m proof places all evidence <;> unfold onThin at e <;> simp only [Entry.held]
  · rw [n, ← first]; simp only [onKept', Entry.opening, if_pos fit] at e ⊢; split; exacts [e.1, rfl]
  · split; exacts [e.2 other _ _ ne, rfl]
/-- **Behind one's own split and join** the file is one that hold gives on the room's kept file, so the theorem above speaks of it, unless two shared parts have one digest. The shared part may be another room's.
The parts alone, and what is held of the shared one, say no to all. -/
theorem joined_isHeld [SlotsRead] {build kept otherKept part own otherPart otherOwn} (room : Entry.split build (blake false kept) kept = some (part, own)) (other : Entry.split build (blake false otherKept) otherKept = some (otherPart, otherOwn))
    (noCollision : Entry.noteOf part = Entry.noteOf otherPart → part = otherPart) (given log commitment safeguardCommitment shared links) :
    let holding given file := Entry.holding given log commitment safeguardCommitment shared links build (blake false file) file
    let onHeld file := onHeld log (Entry.held given commitment safeguardCommitment build (blake false file) file); let refuses := fun _ _ clients _ => Entry.no clients
    (∀ heads ∈ holding none otherPart, ∀ joined ∈ Entry.join given commitment safeguardCommitment build (blake false own) own (blake false heads) heads, joined ∈ holding given kept) ∧
    onOpened log (Entry.opening given log commitment safeguardCommitment shared links build (blake false part) part) = refuses ∧ onHeld own = refuses ∧ ∀ atHold, ∀ heads ∈ holding atHold part, onHeld heads = refuses := by
  have k := Entry.parts_refuse (text := given) (log := log) (c := commitment) (c' := safeguardCommitment) (f := shared) (later := links) room
  refine ⟨fun _ a _ b => Entry.join_eq room other a b noCollision, ?_, ?_, fun t h m => ?_⟩ <;> funext p l a e
  exacts [(k p l a e).1, congrArg (onHeld log · p l a e) (k p l a e).2.1, (k p l a e).2.2 t h m]
end KL.Final
