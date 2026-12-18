-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceJudgeRun

/-! What the program stores of a judge's files. -/

namespace KL.Final
open KL.Klv KL.Hash KL.Main KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
theorem _root_.Proofs.Judges.only_shut {T : Papers} {read : ℕ → Bool} {a l rest} (e : T.data = (indexZ, a) :: (indexWord, .pick l) :: rest) (w : read indexWord = true) :
    (T.only read).open = false := by
  have found : (T.only read).data.lookup indexWord = some (.pick l) := by
    have d : (T.only read).data = T.data.filter (read ·.1) := rfl
    have n : (indexWord == indexZ) = false := by decide
    rw [d, e, List.filter_cons, List.filter_cons_of_pos (p := fun x : ℕ × _ => read x.1) (a := (indexWord, _)) w]
    split
    · rw [List.lookup_cons, n]; exact List.lookup_cons_self
    · exact List.lookup_cons_self
  refine decide_eq_false fun h => ?_
  have := h.1; rw [Papers.root, found] at this; cases this
theorem _root_.Proofs.Judges.thin_shut {k : Kept} {a l rest} (e : k.papers.data = (indexZ, a) :: (indexWord, .pick l) :: rest) (c c' h) : (k.fused.thin c c' h).papers.open = false :=
  Proofs.Judges.only_shut (T := k.papers) e (decide_eq_true (by first | exact .head _ | exact .tail _ (.head _)))
open Final.Once in
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept readThin writeThin writeKept Kept.sealed Kept.sealedAll Entry.sealsPass in
/-- The implementation's keptSealedAndHeld_giveJudge, which here also names the hints and says that the seals pass. -/
theorem _root_.Proofs.Judges.kept_judge {pin texts certificates oneTimeNames batchNames statement build kept mark sealed out} (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (seals : Entry.sealingAll mark (blake false kept) kept sealed = some out) :
    ∃ judge : Judge, (L (pinOf texts) = L pin ∧ papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout ∧ Entry.hashed texts judge.schedules ∧ judge.schedules.lists = []) ∧ judge.statement = statement ∧ judge.FormedOnce ∧
      (judge.certificates = certificates ∧ judge.oneTimeNames = oneTimeNames ∧ judge.batchNames = batchNames) ∧ judge.schedules.scores.testBit 20 ∧
      ∃ tag : KL.Tag, (Check.at (hashBy true) (judge.outer.inner.take ((), tag) (judge.outer.own () (L sealed))) = some () ∧ Check.at (hashBy true) (judge.outer.take () (L sealed)) = some ()) ∧ ∀ given log (ids : Commitment × Commitment) shared links mark, ∀ held ∈ Entry.holding given log ids.1 ids.2 shared links mark (blake false out) out,
        ∀ second, ∀ file ∈ Entry.held (some second) ids.1 ids.2 mark (blake false held) held, Entry.label (some second) = Entry.label (some statement) ∧ (file.papers.terms = judge.schedules.terms ∧ file.papers.allows = judge.schedules.allows ∧ file.papers.open = false) ∧
          ∀ log batch [SlotsRead], judge.OnceAnswers tag sealed ids { shared with batch } links (onSealedHeld log (some file) batch none) := by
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
  have rest : (k.papers.terms = T.terms ∧ k.papers.allows = T.allows ∧ ∀ c c' h, (k.fused.thin c c' h).papers.open = false) ∧ k.papers.lists = T.lists := by
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; exact ⟨⟨rfl, rfl, Proofs.Judges.thin_shut rfl⟩, rfl⟩
  refine ⟨J, ⟨p, r, rfl, a, plain⟩, rfl, ?_, ⟨rfl, rfl, rfl⟩, (of_decide_eq_true b).2.2.2, tag, ⟨?_, all_taken (M := M) (inp := J.kernel.inputs ()) T.describe [] 1 #[] prep s yes⟩, fun given log ids f links mark held m second file x => ?_⟩
  · have a b := (Pair.ahead_ok ((prepared_safe (M := M) prep).2.2.2 b)).1
    have apart := of_decide_eq_true (of_decide_eq_true once).1.2
    have near guard : J.kernel.hasIndex guard = ((keptOf T R).half guard).part.near.isSome := by cases guard <;> rfl
    have o := formed_once (M := M) (inp := fun _ _ => none) T.describe [] 1 #[] prep once
    refine ⟨?_, ⟨fun g => by cases g <;> exact o.1 _, o.2⟩, fun a => apart.1 fun g => near g ▸ a g, fun g a => by have := apart.2 g (near g ▸ a); cases g <;> exact this⟩
    refine Guarded.formed_of_fit (checks := fun b => (pick R.batch b).checks.filter (!·.shared T.pair.config)) (by rw [show J.kernel.steps false = _ from (a false).ops.symm, show J.kernel.steps true = _ from (a true).ops.symm]; exact fit)
      (fun b => (a b).checks ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (grants_blank _ g).2 (fun _ => ⟨blank_plain _ _ g _ (by decide), blank_plain _ _ g _ (by decide)⟩) fun x m => let k := grants_words _ g x m; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  · obtain ⟨-, _, s₁, -⟩ := all_some s
    have := (Proof.own_taken (M := M) (inp := J.kernel.inputs ()) T.describe [] 1 #[] prep s₁ (tag := tag) rfl (fun _ _ => rfl) yes J.kernel.bareKinds id).2
    rw [← (stamps_eq (M := M) (inp := J.kernel.inputs ()) T.describe [] 1 #[] prep s).1] at this; exact this
  obtain ⟨m, n'⟩ := Option.filter_eq_some_iff.1 m; replace n' := of_decide_eq_true n'
  obtain ⟨fit', x⟩ := Option.ite_none_right_eq_some.1 x
  have at' : Entry.fits given mark (Entry.noteOf out) := by_contra fun y => by rw [Entry.opening, if_neg y] at m; cases m
  rw [Entry.opening, if_pos at', Klv.opened, if_pos rfl, read, Option.map_some] at m
  simp only [hold, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨_, rfl, heads, found, r', rfl⟩ := m
  simp only [unheld, r', if_true, Option.filter_eq_some_iff] at x; cases x.1
  refine ⟨((of_decide_eq_true (n' ▸ fit')).2.resolve_right nofun).symm.trans (note.trans ((of_decide_eq_true n).2.resolve_right nofun)), ⟨rest.1.1, rest.1.2.1, rest.1.2.2 ..⟩, fun log' batch reads all evidence => ?_⟩
  have lists : k.papers.lists = [] := rest.2.trans plain
  replace found : k.heads log' ids.1 ids.2 { f with batch } links false = some heads := by
    have say {β} (l s) (x : Unit → β) : Act.say l s x = x () := by cases l <;> rfl
    have r {α} : Act.rounds (α := α) log = Act.rounds log' := by funext mk works tree out a; induction a <;> funext h i j <;> simp only [Act.rounds, Act.Held.check, *]
    have t (T) : Klv.tied T log = Klv.tied T log' := by funext; simp only [Klv.tied, r]
    have o (T) : Klv.once T log = Klv.once T log' := by funext; simp only [Klv.once, t]
    rw [← found]; by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; · simp only [decide_eq_false p, Kept.heads, t, o]
    rw [decide_eq_true p, p.2]; simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, t, o, Cards.Packed.unlinked (q := Klv.once _ log' _ _ _) fun _ k => if_neg k]
  have := Final.Once.Proof.laid_answers (M := M) T.describe [] 1 #[] one_span prep s (tag := tag) rfl (fun _ _ => rfl) yes J.kernel.bareKinds id (b := []) ⟨(List.append_nil _).symm, (List.append_nil _).symm⟩ log' ids.1 ids.2 { f with batch } links all evidence
  rw [Final.Proof.held_sealed]
  simp only [onSealed, onOpened, Option.map_some, Option.filter_some, lists, List.isEmpty_nil, Option.isNone_none, decide_true, if_true, told_eq, Option.all_none, found] at this ⊢
  let π x : J.outer.Proof := (((), tag), L sealed, Shared.files { f with batch } ids.2 x, Links.files links)
  have c (x : Client) := Proof.check_at J.outer blake2b ids x.1 x.2.1 (π x.2.2) rfl
  have d := Proof.read_at J.outer blake2b ids (π .empty) (evidence.map L)
  refine ⟨this.1.trans (List.map_congr_left fun x _ => (c x).symm), (congrArg (fun (v : Option (List (ℕ × ℕ))) slot => (v.bind (·.lookup slot)).map ((), ·)) this.2).trans ?_⟩
  obtain ⟨_ | _⟩ := reads <;> dsimp only [cond]; exacts [d.2.symm, d.1.symm]

attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept hold Klv.opened pinned unheld in
theorem _root_.Proofs.Judges.not_joined {build digest₁ kept sealed out mark} (seals : Entry.sealingAll (Entry.Judge.marked build) digest₁ kept sealed = some out)
    (plain : mark.toList.head? ≠ some 'J') {atHold log c₀ c₀' shared links digest₀ held}
    (m : held ∈ Entry.holding atHold log c₀ c₀' shared links (Entry.Judge.marked build) digest₀ out) (given c c' digest digest' other) :
    Entry.join given c c' mark digest held digest' other = none ∧ Entry.join given c c' mark digest' other digest held = none := by
  obtain ⟨-, _, -, _, -, -, -, -, -, fit⟩ := Entry.sealingAll_some seals
  unfold Entry.holding at m
  have k := ne_true_of_eq_false (Entry.Judge.apart (b := none) fit plain)
  have n := of_decide_eq_true (Option.filter_eq_some_iff.1 m).2
  refine ⟨?_, ?_⟩ <;> simp only [Entry.join, Option.bind_eq_none_iff]
  · exact fun _ u => absurd (n ▸ (Option.ite_none_right_eq_some.1 u).1.1) (ne_true_of_eq_false (Entry.Judge.apart (b := given) fit plain))
  rw [← n] at k
  refine fun t _ u _ => if_neg fun h => k ?_
  rw [h.1]
  refine decide_eq_true ⟨String.startsWith_string_iff.2 ?_, .inr rfl⟩
  simp [Entry.baseNote, toString, String.toList_append]

attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept in
theorem _root_.Proofs.Judges.not_split {build digest₁ kept sealed out mark} (seals : Entry.sealingAll (Entry.Judge.marked build) digest₁ kept sealed = some out)
    (plain : mark.toList.head? ≠ some 'J') (digest) : Entry.split mark digest out = none := by
  obtain ⟨-, _, -, _, -, -, -, -, -, fit⟩ := Entry.sealingAll_some seals
  simp only [Entry.split, Option.bind_eq_none_iff]
  exact fun _ u => absurd (Option.ite_none_right_eq_some.1 u).1.1 (ne_true_of_eq_false (Entry.Judge.apart (b := none) fit plain))

attribute [local irreducible] Entry.noteOf blake readKept readThin writeThin writeKept Entry.headIn in
theorem _root_.Proofs.Judges.not_sides {build digest₁ kept sealed out mark} (seals : Entry.sealingAll (Entry.Judge.marked build) digest₁ kept sealed = some out)
    (plain : mark.toList.head? ≠ some 'J') (given digest c c' program h₁ x h₂ y) : Entry.joinSides given c c' mark program digest out h₁ x h₂ y = none := by
  obtain ⟨-, _, -, _, -, -, -, -, -, fit⟩ := Entry.sealingAll_some seals
  unfold Entry.joinSides
  dsimp only
  rw [if_neg fun u => ne_true_of_eq_false (Entry.Judge.apart (b := given) fit plain) u.1]; rfl
end KL.Final
