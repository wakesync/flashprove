-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceJudgeRun.lean: klv judge under the keys of batch and one-time programs. After KL/FinalKeyedJudge. -/
import KL.FinalOnceJudge
import KL.FinalOnceEntry
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped ENNReal NNRat Classical
namespace Judge
variable (judge : Judge)
/-- The answers are those of the client's check and of the bit check under the keys, at BLAKE2b, on all slots or on some. -/
def OnceAnswers [reads : SlotsRead] (tag : KL.Tag) (sealed : ByteArray) (ids : Commitment × Commitment) (shared : Shared) (links : Links) (run : List Client → List ByteArray → Entry.Said) : Prop := ∀ clients evidence,
  let proof file : judge.outer.Proof := (((), tag), L sealed, shared.files ids.2 file, links.files)
  (run clients evidence).1 = clients.map (fun (prompt, output, file) => (judge.onceBitCheck.check ids prompt output (proof file)).evaluate blake2b) ∧
  (fun slot => ((run clients evidence).2.bind (·.lookup slot)).map ((), ·)) =
    let all : ℕ → Option (Unit × ℕ) := (judge.onceBitCheck.read ids (judge.onceBitCheck.shared (proof .empty)) (evidence.map L)).evaluate blake2b
    let part : ℕ → Option (Unit × ℕ) := (judge.onceBitCheckSome.read ids (judge.onceBitCheckSome.shared (proof .empty)) (evidence.map L)).evaluate blake2b
    bif reads.all then all else part
end Judge
namespace Once
theorem Proof.check_at {Mode W S V} {modes : Modes (Mode × KL.Tag) W S V} (Y : Paths.Outer modes) (h cs prompt output) (π : Y.Proof) (same : π.2.2.1.safeguardCommitment = Prod.snd cs) :
    (((Y.bitCheck false).underRule endRule).check cs prompt output π).evaluate h = (Check.at (endRule.on h) (Y.check false cs.1 prompt output π)).isSome :=
  (evaluate_underRule ..).trans ((evaluate_bind ..).trans (Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (and_iff_left same))))
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept Kept.sealed Kept.sealedAll Entry.sealsPass in
/-- **Behind one's own keep, seal and hold, klv judge runs the check and the reading under the keys**, at the judge that keep read. -/
theorem keptSealedAndHeld_giveJudge [reads : SlotsRead] {pin texts certificates oneTimeNames batchNames statement build kept mark sealed out} (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (seals : Entry.sealingAll mark (blake false kept) kept sealed = some out) :
    ∃ judge : Judge, (L (pinOf texts) = L pin ∧ papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout ∧ Entry.hashed texts judge.schedules ∧ judge.schedules.lists = []) ∧ judge.statement = statement ∧ judge.FormedOnce ∧
      ∃ tag, ∀ given log (ids : Commitment × Commitment) shared links mark, ∀ held ∈ Entry.holding given log ids.1 ids.2 shared links mark (blake false out) out,
        ∀ second, ∀ file ∈ Entry.held (some second) ids.1 ids.2 mark (blake false held) held, Entry.label (some second) = Entry.label (some statement) ∧ (file.papers.terms = judge.schedules.terms ∧ file.papers.allows = judge.schedules.allows) ∧
          ∀ log batch, judge.OnceAnswers tag sealed ids { shared with batch } links (onSealedHeld log (some file) batch none) := by
  obtain ⟨h, n⟩ := Option.filter_eq_some_iff.1 keeps
  obtain ⟨p, T, r, e⟩ := (pinned_eq ..).resolve_left (h.trans_ne nofun)
  replace h := e.symm.trans h; dsimp only at h; obtain ⟨⟨⟨a, b⟩, c⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold keepOn at h; simp only [Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, ready, back, e⟩ := h; rw [e] at back
  obtain ⟨-, _, x, k, s, read, yes, note, -⟩ := Entry.sealingAll_some seals; cases back.symm.trans x
  let J : Judge := ⟨⟨T, certificates, _, oneTimeNames, batchNames⟩, statement, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listedNamed _ c⟩
  let M := J.settings.meaning T J.layout (J.settings.Asks T); have plain : T.lists = [] := (of_decide_eq_true b).2.1
  have prep := (before_ok ready).1; have g := Judge.Proof.granting J
  have fit := Proof.batch_fits s; have long := Proof.own_long s yes; have once := all_formed s
  let own := (L sealed).take (keptOf T R).ownLength
  have l : (sealId T.indexFrame own ++ (own.drop 32).take 32).length = 64 := by rw [List.length_append, sealId_length, List.length_take, List.length_drop]; unfold own; omega
  let tag : KL.Tag := ⟨_, l⟩
  have rest : (k.papers.terms = T.terms ∧ k.papers.allows = T.allows) ∧ k.papers.lists = T.lists := by
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; exact ⟨⟨rfl, rfl⟩, rfl⟩
  refine ⟨J, ⟨p, r, rfl, a, plain⟩, rfl, ?_, tag, fun given log ids f links mark held m second file x => ?_⟩
  · have a b := (Pair.ahead_ok ((prepared_safe (M := M) prep).2.2.2 b)).1
    have apart := of_decide_eq_true (of_decide_eq_true once).1.2
    have near guard : J.kernel.hasIndex guard = ((keptOf T R).half guard).part.near.isSome := by cases guard <;> rfl
    have o := formed_once (M := M) (inp := fun _ _ => none) T.describe [] 1 #[] prep once
    refine ⟨?_, ⟨fun g => by cases g <;> exact o.1 _, o.2⟩, fun a => apart.1 fun g => near g ▸ a g, fun g a => by have := apart.2 g (near g ▸ a); cases g <;> exact this⟩
    refine Guarded.formed_of_fit (checks := fun b => (pick R.batch b).checks.filter (!·.shared T.pair.config)) (by rw [show J.kernel.steps false = _ from (a false).ops.symm, show J.kernel.steps true = _ from (a true).ops.symm]; exact fit)
      (fun b => (a b).checks ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (grants_blank _ g).2 (fun _ => ⟨blank_plain _ _ g _ (by decide), blank_plain _ _ g _ (by decide)⟩) fun x m => let k := grants_words _ g x m; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  obtain ⟨m, n'⟩ := Option.filter_eq_some_iff.1 m; replace n' := of_decide_eq_true n'
  obtain ⟨fit', x⟩ := Option.ite_none_right_eq_some.1 x
  have at' : Entry.fits given mark (Entry.noteOf out) := by_contra fun y => by rw [Entry.opening, if_neg y] at m; cases m
  rw [Entry.opening, if_pos at', Klv.opened, if_pos rfl, read, Option.map_some] at m
  simp only [hold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨_, rfl, heads, found, r', rfl⟩ := m
  simp only [unheld, r', if_true, Option.filter_eq_some_iff] at x; cases x.1
  refine ⟨((of_decide_eq_true (n' ▸ fit')).2.resolve_right nofun).symm.trans (note.trans ((of_decide_eq_true n).2.resolve_right nofun)), rest.1, fun log' batch all evidence => ?_⟩
  have lists : k.papers.lists = [] := rest.2.trans plain
  replace found : k.heads log' ids.1 ids.2 { f with batch } links false = some heads := by
    have say {β} (l s) (x : Unit → β) : Act.say l s x = x () := by cases l <;> rfl
    have r {α} : Act.rounds (α := α) log = Act.rounds log' := by funext mk works tree out a; induction a <;> funext h i j <;> simp only [Act.rounds, Act.Held.check, *]
    have t (T) : Klv.tied T log = Klv.tied T log' := by funext; simp only [Klv.tied, r]
    have o (T) : Klv.once T log = Klv.once T log' := by funext; simp only [Klv.once, t]
    rw [← found]; by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; · simp only [decide_eq_false p, Kept.heads, t, o]
    rw [decide_eq_true p, p.2]; simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, t, o, Cards.Packed.unlinked (q := Klv.once _ log' _ _ _) fun _ k => if_neg k]
  have := Proof.laid_answers (M := M) T.describe [] 1 #[] one_span prep s (tag := tag) rfl (fun _ _ => rfl) yes J.kernel.bareKinds id (b := []) ⟨(List.append_nil _).symm, (List.append_nil _).symm⟩ log' ids.1 ids.2 { f with batch } links all evidence
  rw [Final.Proof.held_sealed]
  simp only [onSealed, onOpened, Option.map_some, Option.filter_some, lists, List.isEmpty_nil, Option.isNone_none, decide_true, if_true, told_eq, Option.all_none, found] at this ⊢
  let π x : J.outer.Proof := (((), tag), L sealed, Shared.files { f with batch } ids.2 x, Links.files links)
  have c (x : Client) := Proof.check_at J.outer blake2b ids x.1 x.2.1 (π x.2.2) rfl
  have d := Proof.read_at J.outer blake2b ids (π .empty) (evidence.map L)
  refine ⟨this.1.trans (List.map_congr_left fun x _ => (c x).symm), (congrArg (fun (v : Option (List (ℕ × ℕ))) slot => (v.bind (·.lookup slot)).map ((), ·)) this.2).trans ?_⟩
  obtain ⟨_ | _⟩ := reads <;> dsimp only [cond]; exacts [d.2.symm, d.1.symm]
attribute [local irreducible] Entry.noteOf Entry.fits blake readKept readThin writeThin writeKept hold Klv.opened in
/-- **klv pair takes no sealed file of a judge's**, nor what is held of it. -/
theorem sealedJudgesFilesAreRefused {build digest kept sealed out mark} (seals : Entry.sealingAll (Entry.Judge.marked build) digest kept sealed = some out) (plain : mark.toList.head? ≠ some 'J') (given log commitment safeguardCommitment shared links digest') :
    Entry.opening given log commitment safeguardCommitment shared links mark digest' out = none ∧
    ∀ atHold, ∀ held ∈ Entry.holding atHold log commitment safeguardCommitment shared links (Entry.Judge.marked build) digest' out, ∀ c c' digest, Entry.held given c c' mark digest held = none := by
  obtain ⟨-, _, -, _, -, -, -, -, -, fit⟩ := Entry.sealingAll_some seals
  have k b := ne_true_of_eq_false (Entry.Judge.apart (b := b) fit plain)
  unfold Entry.holding
  exact ⟨if_neg (k _), fun _ _ m _ _ _ => by simp only [Entry.held, of_decide_eq_true (Option.filter_eq_some_iff.1 m).2]; exact if_neg (k _)⟩
end Once
end KL.Final
