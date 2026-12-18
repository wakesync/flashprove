-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceJudgeHeads.lean: a judge's sealed file at the heads of its one-time proofs, for other verifiers of the same file. -/
import KL.FinalOncePolicyRun
import KL.FinalRequestAny
namespace KL.Final.Once.Proof
open KL.Klv KL.Bridge KL.Ends KL.Main KL.Hash FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open Quick.Run (L)
open scoped Classical
attribute [local irreducible] keepOn Entry.noteOf Entry.label Entry.checked blake readKept writeKept Kept.sealed Kept.sealedAll Entry.sealsPass in
set_option maxHeartbeats 2000000 in
theorem onSealed_judge {pin texts certificates oneTimeNames batchNames statement build build' kept seals sealed k}
    (keeps : Entry.Judge.keep pin texts certificates oneTimeNames batchNames statement build = some kept)
    (takes : Entry.sealingAll build' (blake false kept) kept seals = some sealed) (read : readKept sealed = some k) :
    ∃ picked : Once.BringsJudge, let judge := picked.1.judge; let found (ids : Commitment × Commitment) f links := k.heads false ids.1 ids.2 f links (k.papers.lists.isEmpty ∧ links = (none, none))
      (L (pinOf texts) = L pin ∧ picked.1.texts = texts ∧ judge.statement = statement ∧ picked.1.requestVerifier = judge.requestVerifier) ∧ judge.FormedOnce ∧
      (k.papers.terms = judge.schedules.terms ∧ k.papers.allows = judge.allows ∧ k.papers.lists = []) ∧
      (∀ ids shared links, (found ids shared links).isSome →
        (picked.1.onceHold ids (picked.1.kernel.stampAt picked.1.kernel.ownLength · (L seals)) (shared.files ids.2 .empty, Links.files links)).evaluate blake2b = true) ∧
      ∃ tag : KL.Tag, (let own := (L seals).take judge.kernel.ownLength; tag.1 = sealId judge.schedules.indexFrame own ++ (own.drop 32).take 32) ∧ ∀ (reading : SlotsRead) ids shared links,
        judge.OnceAnswers tag seals ids shared links (onSealed false (some (k, found ids shared links)) shared.batch none) := by
  obtain ⟨h, -⟩ := Option.filter_eq_some_iff.1 keeps
  obtain ⟨p, T, r, e⟩ := (pinned_eq ..).resolve_left (h.trans_ne nofun)
  replace h := e.symm.trans h; dsimp only at h; obtain ⟨⟨⟨a, b⟩, c⟩, h⟩ := Option.ite_none_right_eq_some.1 h
  unfold keepOn at h; simp only [Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, ready, back, e⟩ := h; rw [e] at back
  obtain ⟨-, _, x, k', s, read', yes, -⟩ := Entry.sealingAll_some takes; cases back.symm.trans x
  obtain rfl : k = k' := Option.some.inj (read.symm.trans read')
  let J : Final.Judge := ⟨⟨T, certificates, _, oneTimeNames, batchNames⟩, statement, Option.isSome_iff_exists.2 ⟨_, ready⟩, Final.Proof.listedNamed _ c⟩
  let M := J.settings.meaning T J.layout (J.settings.Asks T); have plain : T.lists = [] := (of_decide_eq_true b).2.1
  have prep := (before_ok ready).1; have g := Final.Judge.Proof.granting J
  have fit := Once.Proof.batch_fits s; have long := Once.Proof.own_long s yes; have once := all_formed s
  let own := (L seals).take (keptOf T R).ownLength
  have l : (sealId T.indexFrame own ++ (own.drop 32).take 32).length = 64 := by rw [List.length_append, sealId_length, List.length_take, List.length_drop]; unfold own; omega
  let tag : KL.Tag := ⟨_, l⟩
  have rest : k.papers.terms = T.terms ∧ k.papers.allows = T.allows ∧ k.papers.lists = T.lists := by
    obtain ⟨-, _, s₁, -, _, -, _, -, rfl⟩ := all_some s; obtain ⟨_, _, _, -, -, -, -, rfl⟩ := sealed_some s₁; exact ⟨rfl, rfl, rfl⟩
  have lists : k.papers.lists = [] := rest.2.2.trans plain
  have formed : J.FormedOnce := by
    have a b := (Pair.ahead_ok ((prepared_safe (M := M) prep).2.2.2 b)).1
    have apart := of_decide_eq_true (of_decide_eq_true once).1.2
    have near guard : J.kernel.hasIndex guard = ((keptOf T R).half guard).part.near.isSome := by cases guard <;> rfl
    have o := formed_once (M := M) (inp := fun _ _ => none) T.describe [] 1 #[] prep once
    refine ⟨?_, ⟨fun g => by cases g <;> exact o.1 _, o.2⟩, fun a => apart.1 fun g => near g ▸ a g, fun g a => by have := apart.2 g (near g ▸ a); cases g <;> exact this⟩
    refine Guarded.formed_of_fit (checks := fun b => (pick R.batch b).checks.filter (!·.shared T.pair.config))
      (by rw [show J.kernel.steps false = _ from (a false).ops.symm, show J.kernel.steps true = _ from (a true).ops.symm]; exact fit)
      (fun b => (a b).checks ▸ List.Subset.refl _) (fun _ _ _ _ => rfl) (grants_blank _ g).2 (fun _ => ⟨blank_plain _ _ g _ (by decide), blank_plain _ _ g _ (by decide)⟩)
      fun x m => let k := grants_words _ g x m; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1⟩
  let P : PickedJudge := ⟨J, texts, ⟨r, rfl, a, plain⟩, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩
  have F : P.FormedOnce := have k := formed.1; ⟨⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8⟩, ⟨fun g => by have := formed.2.1.1 g; cases g <;> exact this, formed.2.1.2⟩,
    fun a => formed.2.2.1 fun g => by have := a g; cases g <;> exact this, fun g a => by have := formed.2.2.2 g; cases g <;> exact this a⟩
  have same c c' f links : k.heads false c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)) = k.heads false c c' f links false := by
    by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; · rw [decide_eq_false p]
    rw [decide_eq_true p, p.2]; simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, Cards.Packed.unlinked (q := Klv.once _ false _ _ _) fun _ k => if_neg k]
  refine ⟨⟨P, F⟩, ⟨p, rfl, rfl, rfl⟩, formed, ⟨rest.1, rest.2.1, lists⟩, fun ids f links m => ?_, tag, ?_, fun reading ids f links all evidence => ?_⟩
  · replace m := (same ..) ▸ (show Option.isSome (k.heads ..) from m)
    have n := Final.Judge.Proof.naming J
    have t : P.onceTie.evaluate blake2b = true := Tie.onceTie_blake (Tie.tie_blake (T := T) (by simpa [Entry.hashed] using a) (Final.Judge.Proof.named J).2.2.2 J.listed.2.1 nofun n.1 n.2.1 n.2.2 Tie.index_blake) J.listed.2.1
    obtain ⟨u, a, b⟩ := Once.Proof.heads (M := J.settings.meaning J.schedules J.layout fun _ => True) prep s yes (Option.some_get m).symm
    obtain ⟨_, a⟩ := Option.isSome_iff_exists.1 a; obtain ⟨_, b⟩ := Option.isSome_iff_exists.1 b
    simp only [PickedJudge.onceHold, evaluate_bind, evaluate_pure, t, Bool.true_and, evaluate_underRule]
    refine congrArg Option.isSome (?_ : Check.at (hashBy true) (P.holdUnder ..) = some ())
    simp only [PickedJudge.holdUnder, Check.at_bind, Check.at_liftM, Option.bind_some]
    erw [u false, Option.bind_some, u true, Option.bind_some, a, Option.bind_some, b]; rfl
  · rw [show J.kernel.ownLength = _ from (stamps_eq (M := M) (inp := fun _ _ => none) T.describe [] 1 #[] prep s).1]
  have := Once.Proof.laid_answers (M := M) T.describe [] 1 #[] one_span prep s (tag := tag) rfl (fun _ _ => rfl) yes J.kernel.bareKinds id (b := [])
    ⟨(List.append_nil _).symm, (List.append_nil _).symm⟩ false ids.1 ids.2 f links all evidence
  dsimp only; rw [same]
  simp only [onSealed, onOpened, Option.map_some, Option.filter_some, lists, List.isEmpty_nil, Option.isNone_none, decide_true, if_true, told_eq, Option.all_none] at this ⊢
  let π x : J.outer.Proof := (((), tag), L seals, f.files ids.2 x, Links.files links)
  have c (x : Client) := Once.Proof.check_at J.outer blake2b ids x.1 x.2.1 (π x.2.2) rfl
  have d := Once.Proof.read_at J.outer blake2b ids (π .empty) (evidence.map L)
  refine ⟨this.1.trans (List.map_congr_left fun x _ => (c x).symm),
    (congrArg (fun (v : Option (List (ℕ × ℕ))) slot => (v.bind (·.lookup slot)).map ((), ·)) this.2).trans ?_⟩
  obtain ⟨_ | _⟩ := reading <;> dsimp only [cond]; exacts [d.2.symm, d.1.symm]
end KL.Final.Once.Proof
