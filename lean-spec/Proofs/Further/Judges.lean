-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalJudgeMember
import Proofs.Extra.JudgeReads
import Proofs.Extra.LabelFacts
import Proofs.Pair.JudgeGames

/-! Judge models: each member has secrets, and domain separators fix the text. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical
namespace Proofs.Further.Judges
open Statements Proofs.Judges Proofs.Extra.Judged Proofs.Extra.Labels KL.Bridge

theorem members {s J x} (tied : Tied s J x) (setup : JudgeProverSetup J) : let T := s.onTensors tensorReaders
    ∀ own ∈ T.judge, ∀ M (A : KL.Eval.JudgeModelValues), KL.Eval.IsMember T.text M → A.IsMember own T.text →
      ∃ w g, (T.run (Extra.Judged.weightsOf J w)).Equivalent (KL.Eval.eval T.text M) ∧ T.judgeValues (Extra.Judged.safeguardOf J g) = A := by
  intro T own is M A u v
  obtain ⟨⟨name, _⟩, found, judging, -⟩ := tied.1.judging
  obtain ⟨_, e, ⟨⟩⟩ := Option.map_eq_some_iff.1 is; cases (tied.2.1 ▸ judging : _ = _).symm.trans e
  have text : T.text = x.read := tied.read
  rw [text] at u v ⊢
  obtain ⟨w, g, N, m, same, asks, -⟩ := KL.Final.Judge.everyMemberIsCommitted (judge := src J) tied.1 (plans := setup.description) setup.accepted found M u A v
  obtain ⟨w, rfl⟩ := (weightsEquiv J).surjective w; obtain ⟨g, rfl⟩ := (safeguardEquiv J).surjective g
  have model : tensorReaders.model x.read (Extra.Judged.weightsOf J w) = N := by rw [Extra.Judged.weights_eq]; exact congrArg (Option.getD · _) m
  have values : tensorReaders.judge s.toSpec (Extra.Judged.safeguardOf J g) = (src J).asks (Judges.weightsOf J w) (Judges.safeguardOf J g) := by
    rw [Extra.Judged.safeguard_eq, ← tied.2.1, KL.Final.Judge.asks_eq _ _ tied.1, KL.Bridge.Layout.at, show (src J).layout.branch _ = 0 from branch_zero J _]; rfl
  refine ⟨w, g, ?_, values.trans asks⟩
  rw [SpecOnTensors.run, SpecOnTensors.model, text]; erw [model]; exact same

open FlashProve.Compiler in
theorem named {x : KL.Final.PickedJudge} {h H} (logged : Logged h H (asks h x.onceTie)) (yes : x.onceTie.evaluate h = true) : let tells (t : String) := Tie.Names H (FlashProve.Compiler.tagged 9 t.toUTF8.toList)
    Tie.Known x.texts x.schedules x.judge.layout none H ∧ tells x.judge.part (Tie.statedIn x.safeguardFrame) ∧ tells x.judge.modelPart (Tie.statedIn x.frame) ∧ tells x.judge.statement x.states := by
  have o := Tie.onceOpens logged yes; have d := Tie.deepOpens o.1.1 o.1.2
  refine ⟨d.1.1 _, d.1.2.2.1 _ rfl, d.1.2.2.2 _ rfl, ?_⟩
  obtain ⟨⟨logged, yes⟩, -⟩ := o
  simp only [Tie.tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.map_map, Function.comp_def, evaluate_hash', asks_bind, asks_mapM, asks_hash, asks_pure, logged_append] at logged yes
  exact ⟨_, logged.2.2.2.2.1 _ (.head _), yes.1.2.1.trans (List.append_nil _)⟩

theorem tie_or {d J} (a : Is d J) (x) : checkJudgeSeparators d x 0 = pure false ∨ ∃ apart, (checkJudgeSeparators d x 0).toSrc = (picked (a.pick x apart)).onceTie := by
  rw [a.labels]; split; swap; · exact .inl rfl
  rename_i apart; refine .inr ⟨apart, ?_⟩; generalize a.pick x apart = P
  rw [PickedJudge.validateDigests]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _ | _, _⟩ := P <;> exact Picked.run_toSrc _
theorem as_tie {d J} (a : Is d J) (x) {h} (yes : (checkJudgeSeparators d x 0).evaluate h = true) : ∃ apart, (checkJudgeSeparators d x 0).toSrc = (picked (a.pick x apart)).onceTie :=
  (tie_or a x).resolve_left fun e => by rw [e] at yes; cases yes
theorem few (pp : Params) : (checkJudgeSeparators pp.description pp.separators 0).toRandomized.QueryBound 138 := by
  obtain ⟨J, a, -⟩ := reads pp
  obtain e | ⟨_, e⟩ := tie_or a pp.separators
  · rw [e]; exact trivial
  rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, e]
  exact FlashProve.Compiler.FewAlg.queryBound (Proofs.Pair.JudgeGames.tie_short _)

attribute [local irreducible] KL.Dsl.readKey KL.Dsl.Spec.text in
theorem title {x : KL.Dsl.Inputs} {T L text} (tie : x.Judges T L text) : ∃ a, KL.Dsl.modelText text = "spec 3\n" ++ a ∧ KL.Dsl.readModel a = .ok x.spec.modelAlone := by
  obtain ⟨_, -, -, -, digest⟩ := tie.judging
  unfold KL.Dsl.Spec.modelDigest at digest; cases z : x.spec.modelAlone.text <;> rw [z] at digest; · cases digest
  exact ⟨_, (KL.Dsl.modelText_key tie.whole).trans (congrArg KL.Dsl.tagged z), KL.Dsl.Spec.read_text z⟩

theorem texts_fixed (pp pp' : Params) (h) (pass : PassWithoutCollision h pp pp' 0 0) :
    (pp.separators.label = pp'.separators.label → pp.spec.modelAlone = pp'.spec.modelAlone) ∧ (pp.separators.label' = pp'.separators.label' → pp.spec.judging = pp'.spec.judging) ∧
      (pp.separators.batchLabel 0 = pp'.separators.batchLabel 0 → pp.spec.toSpec = pp'.spec.toSpec) := by
  obtain ⟨u, v, inj⟩ := pass
  obtain ⟨H, inj, p, q⟩ := log_of inj
  obtain ⟨J, x, a, t, -⟩ := readsTied pp; obtain ⟨J', y, b, t', -⟩ := readsTied pp'
  obtain ⟨c, e⟩ := as_tie a _ u; obtain ⟨c', e'⟩ := as_tie b _ v
  rw [← DeterministicAlgorithm.evaluate_toSrc] at u v
  erw [e] at u p; erw [e'] at v q
  obtain ⟨k, g, m, w⟩ := named p u; obtain ⟨k', g', m', w'⟩ := named q v
  rw [← t.2.1, ← t'.2.1]
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨_, r, s⟩ := title t.1; obtain ⟨_, r', s'⟩ := title t'.1
    have z : KL.Dsl.modelText J.description = KL.Dsl.modelText J'.description := text_only inj m (Eq.mpr (congrArg (Tie.Names H _) (congrArg Tie.statedIn e)) m')
    cases (String.append_right_inj _).1 (r.symm.trans (z.trans r')); exact Except.ok.inj (s.symm.trans s')
  · obtain ⟨_, r, s, -⟩ := t.1.judging; obtain ⟨_, r', s', -⟩ := t'.1.judging
    have z : KL.Says.Judging.part J.description = KL.Says.Judging.part J'.description := text_only inj g (Eq.mpr (congrArg (Tie.Names H _) (congrArg Tie.statedIn e)) g')
    rw [z] at r; rw [s, s', Option.mem_unique r r']
  · have states := (List.cons.inj (k.2.1.only inj k'.2.1 e).2.2.2).1
    have z : J.description = J'.description := text_only inj w (Eq.mpr (congrArg (Tie.Names H _) states) w')
    exact (Prod.mk.inj (Except.ok.inj (t.1.whole.symm.trans (z ▸ t'.1.whole)))).1
end Proofs.Further.Judges
