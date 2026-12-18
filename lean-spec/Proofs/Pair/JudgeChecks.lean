-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Further.Judges
import Proofs.Goals.ExtraJudgeChecks
import Proofs.Pair.JudgeTold
import Proofs.Pair.Parts
import Proofs.Tools.Source

/-! What the checks of a judge model give. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
open Statements Proofs Proofs.Judges Proofs.Extra.Judged

theorem Proofs.Extra.Judged.keys_pass {d J} (a : Is d J) {v} (kept : (d.cachedJudge v).isSome) (p : J.iop.BatchLayout) :
    ∀ check ∈ [J.iop.keyPasses p ((d.raw 0).key p), J.iop.weights.keyPasses ((d.raw 0).commitKey p false), J.iop.safeguard.keyPasses ((d.raw 0).commitKey p true)], check.evaluate blake2bHash = true := by
  obtain ⟨_, u, _, -, b, c⟩ := stored_gives (Option.some_get kept).symm
  rw [Proofs.Surface.fileHash_eq] at c
  obtain ⟨judge, ⟨-, read⟩, stated, formed, hints, -, tag, taken, -⟩ := kept_judge b c
  obtain ⟨J', rfl⟩ := src_onto judge formed
  obtain rfl := a.one (is_of (J := J') read (u.trans (congrArg some stated.symm)) hints)
  exact Picked.takes_of (Picked.raw_src _ (outers J p) taken).1

theorem Proved.judgeIopMatchesSpec : delta% Statements.Goal.judgeIopMatchesSpec := by
  intro pp
  obtain ⟨J, a, k, par, kept⟩ := reads pp
  obtain ⟨J', y, a', t, -⟩ := readsTied pp
  obtain rfl := a.one a'
  have plain : KL.Bridge.plainIndexes (src J).schedules := let ⟨_, _, h⟩ := (Option.any_eq_true _ _).1 t.1.headed; (of_decide_eq_true h).2.2
  have few := (Pair.JudgeTold.made_few pp.toPublicParameters).bound
  have pass h := Pair.JudgeTold.made_pass pp h ((makeJudgeSeparators pp.description).evaluate h) (by simp only [map_eq_pure_bind, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure])
  have fixed := And.intro (Further.Judges.few pp) (Further.Judges.texts_fixed pp)
  dsimp only
  simp only [labelsPass_eq, show (pp.description.raw 0).parsedJudge = _ from a.2.1, Option.elim_some]
  rw [a.stored, SeparatedParameters.translated, a.interpret]
  refine ⟨⟨k.isModel, k.members⟩, ⟨trivial, ?_, fun _ _ => .rfl, fun l two takes => ?_⟩, fun data bound m => ?_, ⟨?_, pass, ?_, keys_pass a kept⟩, fixed⟩
  · obtain ⟨_, e⟩ := Front.chosen_some (c := fun _ : J.iop.BatchLayout => True) ⟨default, trivial⟩
    simp only [KeyedIOP.under, Judge.translated, and_self, if_true]
    exact Option.isSome_of_eq_some e
  · have same : KL.Entry.Judge.renamed J.contents.schedules.terms none l = l := by cases l; exacts [(nomatch two), rfl]
    rw [k.request]
    exact (wellFormed_class J (by decide) ..).2 (wellFormed_of_takes J two (same ▸ takes_of_room J two ((k.room none l two).1 (same.symm ▸ takes))))
  · obtain ⟨⟨setup, same⟩, serves, links, -⟩ := plans ⟨pp, data, bound, m⟩ a
    obtain ⟨⟨secrets, p⟩, ⟨total, e, all⟩, many, -⟩ := Proved.judgeWitnessesExist J setup
    exact ⟨⟨secrets⟩, ⟨_, _, ⟨total, p, e.trans same, fun x _ => all x, rfl⟩, rfl⟩, (sane setup).slots, ⟨many.trans_eq (same ▸ serves), links⟩, Further.Judges.members t setup⟩
  · rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, Pair.JudgeTold.made_src a]
    exact FlashProve.Compiler.FewAlg.queryBound (Q := FlashProve.Compiler.Any) (FlashProve.Compiler.FewAlg.bind (KL.Final.Reseal.judge_few a.1) (fun _ _ => trivial) (by norm_num))
  · change (makeJudgeSeparators pp.description).evaluate _ = judgeModelChecker.publishedSeparators pp.description
    rw [← DeterministicAlgorithm.evaluate_toSrc, Pair.JudgeTold.made_src a, Src.evaluate_bind, a.publishedSeparators, Proofs.Hash.blake2bHash_eq]
    erw [KL.Final.Reseal.judge_atBlake (judge := src J) a.1 plain]; rfl

open KL KL.Dsl in
theorem Proved.checkedSpecsAreJudged : delta% Statements.Goal.checkedSpecsAreJudged := by
  intro served judging name judge one same listed files
  obtain ⟨x, _, _, _, tie, own, -⟩ := Tie.tie_of served.passes
  obtain ⟨J, y, -, t, -⟩ := readsTied ⟨judging, judgeModelChecker.publishedSeparators judging.description⟩
  obtain ⟨⟨n, j⟩, -, is, plain, digest⟩ := t.1.judging
  rw [t.2.1] at is plain digest
  have fine : served.spec.outerFaults = [] := own ▸ tie.checked.2.1
  have regular : served.spec.IsRegular := by
    obtain ⟨-, -, ⟨-, k, -⟩, -⟩ := Front.check_gives served.passes
    obtain ⟨z, a, -⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true k).1.1
    obtain ⟨⟨e, -, r, -⟩, -⟩ := Tools.attach_ok a
    obtain ⟨_, _, _⟩ := z; cases e; exact r
  generalize served.spec = s, judging.spec = u at *
  dsimp only at *
  obtain ⟨⟩ : (n, j) = (name, judge) := by
    unfold Spec.judging at is; split at is; swap; · cases is
    rename_i B e; unfold Constraints.judge at is; split at is; swap; · cases is
    rename_i f; split at is; swap; · cases is
    cases is; rw [one, Spec.judges, e, List.flatMap_singleton, f] at same; exact List.singleton_injective same
  obtain ⟨B, e⟩ : ∃ B, s.blocks = [B] := by
    obtain e | e := (Nat.le_one_iff_eq_zero_or_eq_one.1 regular.1.1).imp List.length_eq_zero_iff.1 List.length_eq_one_iff.1
    · rw [Spec.judges, e] at one; cases one
    · exact e
  have names := regular.1.2 B (e ▸ .head _)
  have reads := Spec.outerFlag_reads fine
  simp only [Spec.outerFaults, List.append_eq_nil_iff, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not, e, List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq] at fine
  have judges : B.judges = [(name, judge)] := by rwa [Spec.judges, e, List.flatMap_singleton] at one
  obtain ⟨⟨⟨count, shown, flag⟩, -⟩, -⟩ := fine
  rw [judges] at count shown
  refine ⟨⟨⟨regular, ?_, one, ?_⟩, ⟨is, plain⟩, listed, ?_⟩, ?_⟩
  pick_goal 4; pick_goal 3; pick_goal 3
  · rw [Spec.ofKind, e, List.flatMap_singleton, ← List.countP_eq_length_filter]; simpa using count
  · rw [e]; rintro _ (_ | ⟨_, ⟨⟩⟩)
    have told : name ∈ B.reveal := by simpa using shown
    have outer : s.outerFlag = B.outerFlag := by rw [Spec.outerFlag, e]; simp
    refine ⟨told, fun rule m => ⟨flag (Option.isSome_of_mem (outer ▸ m)), fun z i => ?_⟩⟩
    have apart : (B.items.map (·.1)).Nodup := (List.nodup_cons.1 names.1).2
    have look {v} (k : (z, v) ∈ B.items) {l : List (String × Value)} (sub : l.Sublist B.items) (k' : (z, v) ∈ l) : l.lookup z = some v := by
      have := (sub.map (·.1)).nodup apart
      obtain e | ⟨w, e⟩ := Option.eq_none_or_eq_some (l.lookup z) <;> rw [e]
      · simpa using List.lookup_eq_none_iff.1 e _ k'
      · obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e
        exact congrArg some (congrArg Prod.snd (List.inj_on_of_nodup_map this (List.mem_append_right _ (.head _)) k' rfl))
    have within' : z ∈ s.inner.blocks.flatMap (·.shown) ++ s.outerBits := List.count_pos_iff.1 (by rw [reads rule m z i]; exact one_pos)
    rw [Spec.inner, Spec.outerBits, one, e] at within'
    obtain a | a := List.mem_append.1 within'
    · simp only [List.map_singleton, List.flatMap_singleton, Constraints.shown, List.mem_filter] at a
      obtain ⟨⟨r, q⟩, c⟩ : (z ∈ B.reveal ∧ z ∉ B.judgeNames ∧ ¬(B.outerFlag.isSome ∧ z = "flag")) ∧ _ := ⟨by have := a.1; simp only [Constraints.inner, List.mem_filter, decide_eq_true_eq] at this; exact this, a.2⟩
      obtain w | w := names.2.2.1 z r; swap; · exact (q.2 ⟨Option.isSome_of_mem (outer ▸ m), w.1⟩).elim
      obtain ⟨v, w⟩ : ∃ v, (z, v) ∈ B.items := let ⟨⟨_, v⟩, w, e⟩ := List.mem_map.1 w; ⟨v, e ▸ w⟩
      have free : Judge.read v = none := Option.eq_none_iff_forall_ne_some.2 fun g f => q.1 (List.mem_map.2 ⟨(_, g), List.mem_filterMap.2 ⟨(_, v), w, by dsimp only; rw [f]; rfl⟩, rfl⟩)
      rw [show B.inner.items.lookup _ = some v from look w List.filter_sublist (List.mem_filter.2 ⟨w, by simpa using free⟩)] at c
      exact ⟨r, v, look w (.refl _) w, by simpa using c⟩
    · obtain rfl : z = name := by simpa using a
      obtain ⟨⟨_, v⟩, w, f⟩ := List.mem_filterMap.1 (judges ▸ .head _ : (z, judge) ∈ B.judges)
      obtain ⟨g, f, ⟨⟩⟩ := Option.map_eq_some_iff.1 f
      refine ⟨told, v, look w (.refl _) w, fun no => ?_⟩
      have : v.isNode "Judge" := by
        by_contra k; unfold Judge.read at f; dsimp only at f; split at f <;> simp [k, guard, failure] at f
      cases v <;> simp_all [Value.isNode]
  · obtain ⟨text, a, b⟩ : ∃ text, u.modelAlone.text = .ok text ∧ hexOf (digestOf text) = judge.model := by
      unfold Spec.modelDigest at digest; cases z : u.modelAlone.text <;> rw [z] at digest; · cases digest
      exact ⟨_, rfl, Option.some.inj digest⟩
    exact ⟨text, by rw [Statements.printText, a]; rfl, (Tools.digest_eq _).trans b⟩
  · rw [Statements.Spec.judgeModel, listed, List.lookup_cons_self, Option.getD_some]
    have k : u.families.map (·.filled u.contents) = u.families.map (·.filled s.contents) := List.map_congr_left fun f m => by
      have key (y) (o : y ∈ f.fields) (d) (c : .atom (.file d) ∈ y.2.parts) : u.contents.lookup d = s.contents.lookup d :=
        (Pair.part_lookup files c (.inl ⟨f, m, y, List.mem_append_left _ o, rfl⟩)).symm
      unfold Model.filled; dsimp only; congr 1; refine List.map_congr_left fun x y => ?_
      rw [Value.stacked_congr _ (key x (List.mem_filter.1 y).1), Value.filled_congr _ (key x (List.mem_filter.1 y).1)]
    simp only [Statements.Spec.resolvedText, Eval.resolve, Spec.filled, Spec.inner, Spec.modelAlone, plain, Option.elim_none, k, List.map_nil]
