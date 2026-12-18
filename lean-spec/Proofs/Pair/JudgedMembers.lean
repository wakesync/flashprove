-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalJudgeMember
import Proofs.Extra.JudgeReads
import Proofs.Pair.Headline
import Proofs.Pair.JudgedFit

/-! Each member of a judge's part can be committed. -/

noncomputable section
open scoped Classical
namespace Proofs.Pair.Judged
open Statements Proofs.Judges Proofs.Extra.Judged

theorem judge_committed (pp : SeparatedProverParameters judgeModelChecker judgeModelTranslator) {s : Statements.Spec} {name own} (k : s.IsJudgedBy pp.spec (name, own)) (X : KL.Eval.JudgeModels) (member : X.IsMember s.toSpec s.judgeModel) :
    let I := judgeModelTranslator.translate pp.description
    ∃ z : I.iop.Secrets, (I.provers pp.proverDescription {z}).Nonempty ∧ ∀ r : KL.Eval.Request, r.prompt ≠ [] → X.bits s.toSpec s.judgeModel r =
      KL.Eval.JudgeModels.bits [(tensorReaders.model pp.spec.resolvedText (I.weights z.1), tensorReaders.judge pp.spec.toSpec (I.safeguard z.2))] s.toSpec s.judgeModel r := by
  obtain ⟨J, x, a, tied, -⟩ := readsTied pp.toSeparatedParameters
  obtain ⟨⟨setup, described⟩, -⟩ := plans pp a
  obtain ⟨⟨-, p⟩, ⟨total, e, all⟩, -⟩ := Proved.judgeWitnessesExist J setup
  obtain ⟨_, found, judging, -⟩ := tied.1.judging; cases (tied.2.1 ▸ judging : _ = _).symm.trans k.2.1.1
  rw [KL.Eval.JudgeModels.IsMember, k.1.2.2.1] at member
  obtain ⟨⟨M, A⟩, _, ⟨u, v⟩, ⟨⟩, rfl⟩ := List.forall₂_cons_left_iff.1 member
  have alone (M) : (KL.Eval.IsMember x.read M ↔ KL.Eval.IsMember x.read.modelAlone M) ∧ KL.Eval.eval x.read.modelAlone M = KL.Eval.eval x.read M := by cases M <;> exact ⟨.rfl, rfl⟩
  have same : s.judgeModel own.model = x.read.modelAlone := tied.read ▸ k.2.2.2.symm
  rw [same] at u v
  obtain ⟨w, g, N, m, -, asks, bits⟩ := KL.Final.Judge.everyMemberIsCommitted (judge := src J) tied.1 (plans := setup.description) setup.accepted found M ((alone M).1.2 u) A v
  obtain ⟨w, rfl⟩ := (weightsEquiv J).surjective w; obtain ⟨g, rfl⟩ := (safeguardEquiv J).surjective g
  rw [a.interpret]
  refine ⟨(w, g), ⟨_, total, p, e.trans described, fun z _ => all z, rfl⟩, fun r some => ?_⟩
  have model : tensorReaders.model pp.spec.resolvedText (Extra.Judged.weightsOf J w) = N := by rw [Extra.Judged.weights_eq, tied.read]; exact congrArg (Option.getD · _) m
  have values : tensorReaders.judge pp.spec.toSpec (Extra.Judged.safeguardOf J g) = (src J).asks (Judges.weightsOf J w) (Judges.safeguardOf J g) := by
    rw [Extra.Judged.safeguard_eq, ← tied.2.1, KL.Final.Judge.asks_eq _ _ tied.1, KL.Bridge.Layout.at, show (src J).layout.branch _ = 0 from branch_zero J _]; rfl
  simp only [KL.Eval.JudgeModels.bits, k.1.2.2.1, List.zipWith_cons_cons, same, (alone _).2]
  erw [model, values]; exact congrArg (fun b => [(name, b)]) (bits _ r fun z => some (List.append_eq_nil_iff.1 z).1).symm

/-- **A valid request gives its two parts**, as Pair.Parts has them. -/
theorem split_valid (pp : JudgedParameters flashProveChecker judgeModelChecker) (W G r) (u v) : let s := pp.served.spec; let t := pp.judge.spec; let I := judgeModelTranslator.translate pp.judge.description; let y := pp.split r
    specRelation.IsValid s (tensorReaders.model s.resolvedText W) ⟨tensorReaders.constraints s.resolvedText G, [(tensorReaders.model t.resolvedText (I.weights u), tensorReaders.judge t.toSpec (I.safeguard v))]⟩ r →
    (s.onTensors tensorReaders).IsValid W G (encode s.resolvedText y.1) ∧ r.bits = KL.Eval.inOrder s.toSpec (KL.Eval.withOuterFlag s.toSpec ⊥ (y.1.bits ++ [(pp.name, y.2.2)])) ∧
      ((t.onTensors tensorReaders).Takes y.2.1 → (t.onTensors tensorReaders).IsJudged (I.weights u) (I.safeguard v) ((t.onTensors tensorReaders).judgeRequest y.2.1 y.2.2.toNat)) ∧ (¬ (t.onTensors tensorReaders).Takes y.2.1 → y.2.2 = true) := by
  intro s t I y valid
  obtain ⟨a, b, c⟩ := parts pp.served pp.isJudged valid; have two := two_le pp.served pp.item a
  refine ⟨⟨_, rfl, a⟩, b, fun takes => ⟨_, two, takes, congrArg _ ?_⟩, fun no => c.2 ?_⟩
  · replace c : y.2.2 = true ↔ _ := c; revert c; cases y.2.2 <;> intro c; exacts [(if_neg fun z => nomatch c.2 z).symm, (if_pos (c.1 rfl)).symm]
  obtain ⟨J, is, k, -⟩ := Extra.Judged.reads ⟨pp.judge, judgeModelChecker.publishedSeparators pp.judge.description⟩
  revert u v; unfold I; rw [show judgeModelTranslator.translate pp.judge.description = _ from is.interpret]; exact fun u v _ _ => k.idle u v _ two no

/-- The row on members. -/
theorem members_row (pp : JudgedProverParameters flashProveChecker judgeModelChecker) : let s := pp.served.spec
    ∀ X : KL.Eval.JudgeModels, X.IsMember s.toSpec s.judgeModel → ∃ own, ∃ P ∈ pp.providers flashProveTranslator judgeModelTranslator .univ {own}, ∃ w g, P.Holds w g ∧
      let X' := (P.constraints g).judges
      ∀ r : KL.Eval.Request, r.prompt ≠ [] → r.reply ≠ [] → X.bits s.toSpec s.judgeModel r = X'.bits s.toSpec s.judgeModel r := by
  intro s X member
  obtain ⟨z, ⟨⟨H', join'⟩, m'⟩, bits⟩ := judge_committed ⟨⟨pp.judge, judgeModelChecker.publishedSeparators pp.judge.description⟩, pp.judgeProver, pp.judgeBound, pp.proversPass.2⟩ pp.isJudged X member
  let served : Statements.ProverParameters flashProveChecker := ⟨pp.served, pp.servedProver, pp.servedBound, pp.proversPass.1⟩
  obtain ⟨P, ⟨H, join⟩, m, rfl⟩ := (Proved.flashProveIsComplete served).2.1
  obtain ⟨w, g, -⟩ := (Proved.secretsAreMembers served _ ⟨_, m, rfl⟩).2.2.1
  exact ⟨z, _, ⟨H, join, H', join', m, m', rfl⟩, w, (g, z.1, z.2), ⟨trivial, rfl⟩, fun r a _ => bits r a⟩
end Proofs.Pair.Judged
