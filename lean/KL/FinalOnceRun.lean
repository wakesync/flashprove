-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceRun.lean: what klv's yeses give under the keys of batch and one-time programs: form, frames, texts, spec, endings, split and join. After KL/FinalKeyedFrames, Plain, Program, Parts. -/
import KL.FinalIndexFixed
import KL.FinalKeyedPlain
import KL.FinalRootExit
import KL.FinalSpec
namespace KL.Final.Once
open KL.Klv KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open Dsl (Inputs)
theorem Proof.waits {files : PublicFiles} (indexed : ∃ guard, files.kernel.hasIndex guard) (R) : (keptOf files.schedules R).papers.openOnce = true := by
  obtain ⟨_, _, _ | _⟩ := files <;> obtain ⟨_ | _, h⟩ := indexed <;> first | exact decide_eq_true (.inl (decide_eq_true ⟨rfl, h⟩)) | exact decide_eq_true (.inr (decide_eq_true ⟨rfl, h⟩))
/-- **klv keep's last test gives the form**, before any seal. -/
theorem keptSealable_isFormed {setup : Setup} {build kept} (keeps : setup.KeptAs build kept) (yes : Entry.sealableAll kept) (indexed : ∃ guard, setup.kernel.hasIndex guard) : setup.FormedOnce ∧ setup.Unlisted := by
  obtain ⟨_, _, _, _, read, keeps⟩ := keeps
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Final.Proof.kept_ready keeps
  obtain rfl := Final.Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ read'.listed.1⟩) read read' beside
  simp only [Entry.sealableAll, r, Option.all_some, told_eq, Proof.waits indexed R, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isSome_iff_exists, Option.filter_eq_some_iff] at yes
  obtain ⟨a | ⟨_, s⟩, b, _, -, c⟩ := yes; · rw [a] at b; cases b
  obtain ⟨_, _, _, -, fit, -⟩ := sealed_some s
  exact Proof.formed ready fit c
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept Kept.heads Entry.keep Entry.sealingAll Entry.holding Entry.held in
/-- **One-time programs with an index need their seals.** Their kept files are refused without them, and pass the tests with them; what is held of a sealed file passes too. -/
theorem indexNeedsSeal [SlotsRead] {pin texts certificates oneTimeNames batchNames statement tokens build kept}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (log commitment safeguardCommitment shared links) :
    let opened given file := Entry.opening given log commitment safeguardCommitment shared links build (blake false file) file
    let read given ids file := Entry.held given (Prod.fst ids) (Prod.snd ids) build (blake false file) file
    (∀ schedules safe, papers texts = .ok (schedules, safe) → schedules.model.part.near.isSome ∨ schedules.guard.part.near.isSome →
      ∀ given, shutAll (opened given kept) = none) ∧
    ∀ sealed, ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, (∀ given, shutAll (opened given out) = opened given out ∧ shut (opened given out) = opened given out) ∧
      ∀ atHold logAtHold, ∀ held ∈ Entry.holding atHold logAtHold commitment safeguardCommitment shared links build (blake false out) out, ∀ given ids, shutHeld (read given ids held) = read given ids held := by
  obtain ⟨path, source, -, R, ready, r, -⟩ := Final.Proof.kept_ready keeps
  intro opened read
  have opens {given file k} (r : readKept file = some k) q (m : q ∈ opened given file) : q.1 = k := by
    simp only [opened, Entry.opening, Klv.opened, r, if_true] at m; split at m <;> cases m; rfl
  refine ⟨fun T safe e z => ?_, fun sealed out m => ?_⟩
  · obtain ⟨rfl, -⟩ : path.schedules = T ∧ _ := by simpa using source.read.1.symm.trans e
    intro given
    rw [shutAll, Option.filter_eq_none_iff.2 fun q u => by
        rw [opens r q u, show (keptOf path.schedules R).papers.openOnce = true from decide_eq_true (z.imp (decide_eq_true ⟨rfl, ·⟩) (decide_eq_true ⟨rfl, ·⟩))]; decide]; rfl
  obtain ⟨-, k, a, k', s, back, -⟩ := Entry.sealingAll_some m
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain ⟨-, _, s₁, -, ⟨u, _⟩, su, ⟨v, _⟩, sv, e⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  have done : k'.papers.open = false := by rw [e]; rfl
  have shut' {h h' : Half} {A B l x} (s : h.sealed A l x = some (h', B)) : ¬h'.open := fun o => by
    obtain ⟨a, b⟩ := of_decide_eq_true o; obtain ⟨_, _, _, rfl⟩ := half_shape s; obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    cases (congrArg Half.root (half_sealed (h := h) b s).2.2.2).symm.trans a
  have done' : k'.papers.openOnce = false := by rw [e]; exact decide_eq_false (not_or.2 ⟨shut' su, shut' sv⟩)
  have same {α} {p : α → Bool} (o : Option α) (h : ∀ x ∈ o, p x) : o.filter p = o := by cases o; exacts [rfl, if_pos (h _ rfl)]
  have one given : shut (opened given out) = opened given out := same _ fun q u => by rw [opens back q u, done]; rfl
  exact ⟨fun given => ⟨by rw [shutAll, same _ fun q u => by rw [opens back q u, done']; rfl, one], one _⟩, fun _ _ held m given ids => same _ fun q u => by rw [Final.Proof.open_held back m u, done]; rfl⟩
/-- **Rooms that klv kept and sealed have the form that keys ask**, unless the indexes of two rooms collide. -/
theorem _root_.KL.Final.Rooms.sealedAreFormedOnce {kinds : ℕ → Bool} (rooms : Rooms kinds) {build : rooms.Room → String} (sealed : ∀ room, (rooms.setup room).SealedAllAs (build room))
    (noCollision : ∀ room other, IndexesApart (rooms.setup room) (rooms.setup other)) : rooms.FormedOnce :=
  ⟨rooms.sealedAreFormed (fun room => .inl (sealed room)) noCollision, fun room => ⟨(sealed room).formed.1, funext fun g => by
    have k := (rooms.alike room).programs; cases g; exacts [congrArg Half.indexFrame k.1, congrArg Half.indexFrame k.2.1]⟩⟩
theorem Proof.framed {H C} {h h' : Half} {g g' q q' c w w' m m'} (a : (File.first H C (h.committed g) q c w m).isSome) (b : (File.first H C (h'.committed g') q' c w' m').isSome) :
    let text (h : Half) (w : ByteArray) := Compiler.tagged 7 (h.frame ++ Quick.Run.L (File.cut w 2 32)); File.hashL H (text h w) = File.hashL H (text h' w') ∧ (text h w = text h' w' → h.frame = h'.frame) := by
  have key {h : Half} {g q w m} (a : (File.first H C (h.committed g) q c w m).isSome) : (Quick.Run.L (File.cut w 2 32)).length = 32 ∧ File.hashL H (Compiler.tagged 7 (h.frame ++ Quick.Run.L (File.cut w 2 32))) = digestBytes c := by
    by_cases s : 2 ≤ w.size; swap; · simp [File.first, File.whole, File.takeL, show File.take w 2 0 = _ from if_neg s, bind, StateT.bind] at a
    by_cases t : 32 ≤ w.size - 2; swap; · simp [File.first, File.whole, File.takeL, show File.take w 2 0 = _ from if_pos s, show File.take w 32 2 = _ from if_neg t, bind, StateT.bind, pure, StateT.pure] at a
    refine ⟨by simp [File.L_cut, t], by_contra fun n => ?_⟩
    simp [File.first, File.whole, File.takeL, show File.take w 2 0 = _ from if_pos s, show File.take w 32 2 = _ from if_pos t, bind, StateT.bind, pure, StateT.pure, Half.committed, File.fileHashes, n, guard, failure, StateT.failure] at a
  refine ⟨(key a).2.trans (key b).2.symm, fun e => List.append_inj_left' (?_ : _ ++ _ = _ ++ _) ((key a).1.trans (key b).1.symm)⟩
  simp only [Compiler.tagged] at e
  split_ifs at e <;> first | exact List.append_cancel_right e | (have := congrArg List.getLast? e; simp at this)
/-- On the sealed file of this setup, klv pair says yes to a client or holds the one-time proofs. -/
def _root_.KL.Final.Setup.TakesUnderSeals [SlotsRead] (setup : Setup) (commitment safeguardCommitment : Commitment) (shared : Shared) : Prop :=
  ∃ build kept sealed out given log links, setup.KeptAs build kept ∧ Entry.sealingAll build (blake false kept) kept sealed = some out ∧
    ((∃ proof places clients evidence, true ∈ (onSealed log (Entry.opening given log commitment safeguardCommitment shared links build (blake false out) out) proof places clients evidence).1) ∨
      (Entry.holding given log commitment safeguardCommitment shared links build (blake false out) out).isSome)
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept readThin writeThin Kept.fused Kept.thin Kept.sealed Kept.sealedAll File.link File.linked File.batch File.first in
theorem Proof.headedUnderSeal [SlotsRead] {setup : Setup} {c c' f} (h : setup.TakesUnderSeals c c' f) :
    let Heads (h : Half) g c w := ∃ (h' : Half) (q : _) (more : _), h'.frame = h.frame ∧ (File.first (blake true) (Hash.drawn true) (h'.committed g) q c w more).isSome
    Heads setup.schedules.model false c f.weights ∧ Heads setup.schedules.guard true c' f.guardWeights := by
  obtain ⟨build, kept, sealed, out, given, log, links, ⟨_, _, _, _, read, keeps⟩, seals, h⟩ := h
  obtain ⟨path, read', beside, R, ready, r, -⟩ := Final.Proof.kept_ready keeps
  obtain ⟨-, k, a, k', s, back, -⟩ := Entry.sealingAll_some seals
  obtain rfl : keptOf path.schedules R = k := Option.some.inj (r.symm.trans a)
  obtain rfl := Final.Proof.sameSetup (b := ⟨path, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listed _ read'.listed.1⟩) read read' beside
  have heads : ∃ plain x, k'.heads log c c' f links plain = some x := by
    simp only [Entry.holding, Entry.opening, Klv.opened, back, if_true, Option.map_some] at h
    by_cases g : Entry.fits given build (Entry.noteOf out); swap
    · simp only [if_neg g] at h; rcases h with ⟨_, _, _, _, h⟩ | h; exacts [by simp [onSealed, onOpened] at h, by cases h]
    simp only [if_pos g] at h
    cases e : k'.heads log c c' f links (k'.papers.lists.isEmpty ∧ links = (none, none)); swap; · exact ⟨_, _, e⟩
    rw [e] at h; rcases h with ⟨_, places, _, _, h⟩ | h; swap; · cases h
    simp only [onSealed, onOpened, Option.map_some, Option.map_none, Option.filter_some] at h
    split at h; swap; · simp at h
    rename_i u; split at u <;> cases u; simp [clients, Task.spawn] at h
  obtain ⟨-, _, s₁, -, ⟨_, _⟩, su, ⟨_, _⟩, sv, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁
  obtain ⟨_, _, _, rfl⟩ := half_shape su; obtain ⟨_, _, _, rfl⟩ := half_shape sv
  have one {H C} {part : Committed ℕ Unit} {q c w n r m} (a : File.link H C part q c w n m = some r) : (File.first H C part q c w m).isSome := by
    unfold File.link at a; obtain ⟨_, a, _⟩ := Option.bind_eq_some_iff.1 a; exact Option.isSome_iff_exists.2 ⟨_, a⟩
  have two {H C} {part : Committed ℕ Unit} {l q q' c w x n r m} (a : File.linked H C part l q q' c w x n m = some r) : (File.first H C part q c w m).isSome := by
    unfold File.linked at a; obtain ⟨-, a⟩ := Option.ite_none_right_eq_some.1 a; cases x; exacts [one a, (Option.ite_none_right_eq_some.1 a).1.2]
  obtain ⟨_ | _, x, heads⟩ := heads <;> simp only [Kept.heads, told_eq, if_true, Bool.false_eq_true, if_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at heads <;> obtain ⟨_, a, _, b, -⟩ := heads
  exacts [⟨⟨_, _, _, by rfl, two a⟩, _, _, _, by rfl, two b⟩, ⟨⟨_, _, _, by rfl, one a⟩, _, _, _, by rfl, one b⟩]
/-- **On sealed files too each commitment fixes its frame**, short of a collision. -/
theorem commitmentsFixTheFrames [SlotsRead] (setup other : Setup) {commitment commitment' safeguardCommitment safeguardCommitment' shared shared'}
    (yes : setup.TakesUnderSeals commitment safeguardCommitment shared) (yes' : other.TakesUnderSeals commitment' safeguardCommitment' shared') :
    let Fixes (frame frame' : Bytes) (file file' : ByteArray) := let hashed frame file := tagged 7 (frame ++ L (File.cut file 2 32))
      File.hashL (blake true) (hashed frame file) = File.hashL (blake true) (hashed frame' file') ∧ (hashed frame file = hashed frame' file' → frame = frame')
    (commitment = commitment' → Fixes setup.schedules.model.frame other.schedules.model.frame shared.weights shared'.weights) ∧
    (safeguardCommitment = safeguardCommitment' → Fixes setup.schedules.guard.frame other.schedules.guard.frame shared.guardWeights shared'.guardWeights) := by
  obtain ⟨⟨_, _, _, u, a⟩, _, _, _, v, b⟩ := Proof.headedUnderSeal yes; obtain ⟨⟨_, _, _, x, c⟩, _, _, _, y, d⟩ := Proof.headedUnderSeal yes'
  rw [← u, ← v, ← x, ← y]
  exact ⟨fun e => Proof.framed a (e ▸ c), fun e => Proof.framed b (e ▸ d)⟩
/-- **The sealed file names the statement that keep checked**, so a statement that is given again has its label. -/
theorem sealed_namesTheStatement {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out}
    (keeps : Entry.keep pin texts certificates oneTimeNames batchNames statement tokens build = some kept) (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) :
    Entry.checked (Entry.noteOf out) = Entry.label statement ∧ ∀ second, Entry.fits (some second) build (Entry.noteOf out) → Entry.label (some second) = Entry.label statement := by
  obtain ⟨-, _, -, _, -, -, -, note, -⟩ := Entry.sealingAll_some seals
  replace note := note.trans (of_decide_eq_true (Option.filter_eq_some_iff.1 keeps).2)
  exact ⟨note, fun _ fit => ((of_decide_eq_true fit).2.resolve_right nofun).symm.trans note⟩
attribute [local irreducible] Entry.holding Entry.held Entry.sealingAll onSealedHeld blake Entry.noteOf Answer in
/-- **Behind keep, seal and hold, for rooms with split and join, the steps of klv pair are those of the verifier under the keys**: every answer is that of this verifier and its bit check, on the held one-time files and links and the room's seals, or no to all. -/
theorem joined_playsTheGames [SlotsRead] {build file givenAtHold logAtHold} {commitments : Commitment × Commitment} {oneTime links heads}
    (holds : heads ∈ Entry.holding givenAtHold logAtHold commitments.1 commitments.2 oneTime links build (blake false file) file)
    (setup : Setup) {kept} (keeps : setup.KeptAs build kept) (sealed) : ∀ out ∈ Entry.sealingAll build (blake false kept) kept sealed, ∀ held, Reached build file heads commitments out held →
      setup.FormedOnce ∧ ∃ tag, setup.OnceTags (L sealed) tag ∧ ∀ given log batch (places : Option ByteArray) evidence,
        let answer clients := onSealedHeld log (Entry.held given commitments.1 commitments.2 build (blake false held) held) batch places clients evidence; let shared := { oneTime with batch }
        ∀ clients, if Entry.fits given build (Entry.noteOf out) ∧ setup.shared = places.isSome then Answer setup tag sealed commitments.1 commitments.2 (places.getD .empty) shared links clients evidence (answer clients)
          else answer clients = Entry.no clients := fun out seals held road => by
  obtain ⟨_, _, _, _, r, k⟩ := keeps
  obtain ⟨t', m⟩ := Final.Proof.reached holds road
  obtain ⟨_, r', e, formed, tag, tags, y⟩ := sealedAndHeld_eq_verifier k seals; obtain rfl := Final.Proof.sameSetup r r' e
  exact ⟨formed, tag, tags, fun given log batch places evidence all => ((y log _ _ oneTime links).2.2 t' logAtHold held m).1 given batch places all evidence⟩
/-- **Behind one's own keep and seal** the notes of the files that klv reads take just the setup's ending: the sealed file, what is held of it, and what split and join make of it. -/
theorem ending_onSealed {pin texts certificates oneTimeNames batchNames statement tokens build kept sealed out} (keeps : Entry.keepNamed pin texts certificates oneTimeNames batchNames statement tokens build = some kept)
    (seals : Entry.sealingAll build (blake false kept) kept sealed = some out) : ∃ setup : Setup, setup.Read pin texts statement tokens ∧ let Fits note := ∀ ending, Entry.endsAs note ending ↔ ending = setup.ending
      Fits (Entry.noteOf out) ∧ ∀ given log commitment safeguardCommitment shared links digest digest' digest'' heads,
        (∀ held ∈ Entry.holding given log commitment safeguardCommitment shared links build digest out, Fits (Entry.noteOf held 3)) ∧
        ∀ parts ∈ Entry.split build digest out, Fits (Entry.noteOf parts.2 3) ∧ ∀ joined ∈ Entry.join given commitment safeguardCommitment build digest' parts.2 digest'' heads, Fits (Entry.noteOf joined 3) := by
  obtain ⟨-, setup, r, k⟩ := ending_onKept keeps; obtain ⟨-, _, -, _, -, -, -, -, far, -⟩ := Entry.sealingAll_some seals
  refine ⟨setup, r, ?_⟩; intro Fits
  have first : Fits (Entry.noteOf out) := fun ending => by rw [← k, Entry.endsAs, far]; rfl
  refine ⟨first, fun t l c c' f x d d' d'' h => ?_⟩
  have n d b := @Entry.notes t l c c' f x build d b d'' h
  exact ⟨fun _ m => ((n ..).1 _ m).symm ▸ first, fun _ m => have e := (n ..).2.1 _ m; ⟨e.symm ▸ first, fun _ j => (((n ..).2.2 _ j).trans e).symm ▸ first⟩⟩
/-- **A file that klv kept with a spec** is kept at a setup that is tied to these texts. -/
theorem keptWithSpec {pin texts certificates oneTimeNames batchNames text tokens build spec parameters kept}
    (keeps : Entry.keepSpecified pin texts certificates oneTimeNames batchNames text tokens build spec parameters = some kept) :
    Entry.keep pin texts certificates oneTimeNames batchNames (some text) tokens build = some kept ∧
    ∃ inputs : Inputs, inputs.Prepared spec parameters ∧
      ∀ setup : Setup, setup.Read pin texts (some text) tokens → inputs.Ties setup.schedules setup.layout text := by
  obtain ⟨⟨inputs, tied⟩, k⟩ := Entry.keepSpecified_eq keeps; replace k := (Entry.keepNamed_eq k).1
  obtain ⟨setup, read, -⟩ := keep_givesSetup k
  exact ⟨k, inputs, (tiedKey_ties setup read tied).2, fun s r => (tiedKey_ties s r tied).1⟩
end KL.Final.Once
