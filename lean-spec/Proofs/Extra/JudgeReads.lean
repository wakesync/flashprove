-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveJudges
import Statements.Code.JudgeRelation
import KL.FinalWholeValid
import Proofs.Core.Extract
import Proofs.Extra.JudgesPrograms
import Proofs.Extra.Stored
import Proofs.Judges.Picked

/-! Public parameters of a judge are read as a judge, and their spec says what its protocol claims. -/

noncomputable section
open scoped Classical
namespace Proofs.Extra.Judged
open Statements Proofs.Judges

abbrev Params := SeparatedParameters judgeModelChecker judgeModelTranslator
abbrev weightsOf (J : Judge) (w : J.iop.Weights) : Tensors := tensorsOf (J.contents.layout.laid.headD []) (arrayOf w.1)
abbrev safeguardOf (J : Judge) (g : J.iop.Safeguard) : Tensors := safeguardTensorsOf (J.contents.layout.laid.headD []) (arrayOf g.1)
def parOf (J : Judge) : BatchShapes := ⟨1, fun _ => batchShapeOf J.contents.schedules false⟩

def Is (d : VerifierDescription) (J : Judge) : Prop := J.ReadFrom (d.raw 0).texts ∧ J.contents ∈ (d.raw 0).parsedJudge ∧ J.description ∈ (d.raw 0).statement

theorem Is.one {d J J'} (a : Is d J) (b : Is d J') : J = J' := by
  obtain ⟨F, t, _⟩ := J; obtain ⟨F', t', _⟩ := J'
  obtain rfl : F = F' := Option.mem_unique a.2.1 b.2.1
  obtain rfl : t = t' := Option.mem_unique a.2.2 b.2.2
  rfl

theorem Is.judge {d J} (a : Is d J) : d.judge = some J := (Core.chosen_iff fun _ _ => Is.one).2 a
theorem Is.interpret {d J} (a : Is d J) : judgeModelTranslator.translate d = J.translated (d.raw 0) := by
  simp only [a.judge, Option.elim_some]
theorem Is.hints {d J} (a : Is d J) : J.contents.certificates = (d.raw 0).certificates ∧ J.contents.oneTimeNames = (d.raw 0).oneTimeNames ∧ J.contents.batchNames = (d.raw 0).batchNames := by
  obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 a.2.1
  rw [← e]; exact ⟨rfl, rfl, rfl⟩

theorem is_of {d : VerifierDescription} {J : Judge} (read : J.ReadFrom (d.raw 0).texts) (text : J.description ∈ (d.raw 0).statement)
    (hints : J.contents.certificates = (d.raw 0).certificates ∧ J.contents.oneTimeNames = (d.raw 0).oneTimeNames ∧ J.contents.batchNames = (d.raw 0).batchNames) : Is d J := by
  refine ⟨read, ?_, text⟩
  rw [RawVerifierDescription.parsedJudge, read.1, read.2.1, ← hints.1, ← hints.2.1, ← hints.2.2]; rfl

attribute [local irreducible] KL.Entry.Judge.keep KL.Entry.sealingAll KL.Dsl.judgeFault in
theorem stored_gives {d : VerifierDescription} {version first} (e : d.cachedJudge version = some first) : let raw := d.raw 0; ∃ text ∈ raw.statement, ∃ kept, KL.Dsl.judgeFault raw.pin raw.texts text d.data = none ∧
    KL.Entry.Judge.keep raw.pin raw.texts raw.certificates raw.oneTimeNames raw.batchNames text version = some kept ∧
    KL.Entry.sealingAll (KL.Entry.Judge.marked version) (fileHash kept) kept raw.indexCommitments = some first := by
  rw [Proofs.Surface.fileHash_eq]
  simpa only [VerifierDescription.cachedJudge, KL.Entry.Judge.keepSpecified, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.mem_def, Option.ite_none_right_eq_some, and_assoc] using e

/-- **The tie for judges**: all that the proofs need of a judge's spec. -/
structure Tie (s : SpecOnTensors) (J : Judge) : Prop where
  request : ∀ t v, s.judgeRequest t v = ⟨(J.requestFor t).prompt, (J.requestFor t).output, 20, v⟩
  isModel : ∀ w, s.IsModel (weightsOf J w)
  members : ∀ g, judgeModelRelation.AreConstraints s (safeguardOf J g)
  room : ∀ start t, 2 ≤ List.length t → (s.Takes (KL.Entry.Judge.renamed J.contents.schedules.terms start t) ↔ (src J).HasRoom start t)
  idle : ∀ w g t, 2 ≤ List.length t → ¬ s.Takes t → s.JudgeBit (weightsOf J w) (safeguardOf J g) t
  bit : ∀ w g {t}, 2 ≤ List.length t → s.Takes t → (s.JudgeBit (weightsOf J w) (safeguardOf J g) t ↔ J.Bit w g t)

/-- The spec and its files are those to which the judge's files are tied. -/
def Tied (s : Statements.Spec) (J : Judge) (x : KL.Dsl.Inputs) : Prop := x.Judges J.contents.schedules J.contents.layout J.description ∧ x.spec = s.toSpec ∧ s.contents = x.contents
theorem Tied.read {s J x} (t : Tied s J x) : s.resolvedText = x.read := by
  rw [Statements.Spec.resolvedText, t.2.2, ← t.2.1]; exact (KL.Eval.resolved_eq t.1.checked.2.2.2.1).symm
theorem weights_eq (J : Judge) (w) : weightsOf J w = (src J).tensors (Judges.weightsOf J w) := by
  rw [KL.Final.Judge.tensors, KL.Bridge.Layout.at, show (src J).layout = J.contents.layout from rfl, branch_zero J (Judges.weightsOf J w), ← List.headD_eq_getD]
  exact Check.tensors_eq ..
theorem safeguard_eq (J : Judge) (g) : safeguardOf J g = KL.Bridge.tensors .guard (J.contents.layout.laid.getD 0 []) (Judges.safeguardOf J g).1 := by
  rw [← List.headD_eq_getD]; exact Proofs.Tie.guard_tensors ..
theorem tie_of {s J x} (t : Tied s J x) : Tie (s.onTensors tensorReaders) J := by
  obtain ⟨⟨name, own⟩, found, judging, -⟩ := t.1.judging; replace found : KL.Says.Judging.found (src J).part = some (name, own) := found; have tie : x.Judges (src J).schedules (src J).layout (src J).statement := t.1
  obtain ⟨a, b, c, -, d⟩ := KL.Final.Judge.Proof.settings (judge := src J) found; have named := (KL.Final.Judge.Proof.named (src J)).1
  have model w : (src J).Opens (Judges.weightsOf J w) x.read (tensorReaders.model x.read (weightsOf J w)) := by
    obtain ⟨M, m, o⟩ := (src J).opens (Judges.weightsOf J w) tie; simpa only [weights_eq, tensorReaders, Option.mem_def.1 m, Option.getD_some] using o
  have asks (w : (src J).Weights) g : tensorReaders.judge s.toSpec (safeguardOf J g) = (src J).asks w (Judges.safeguardOf J g) := by
    rw [safeguard_eq, ← t.2.1, KL.Final.Judge.asks_eq _ _ tie, KL.Bridge.Layout.at, show (src J).layout.branch _ = 0 from branch_zero J w]; rfl
  have is : s.judging = some (name, own) := t.2.1 ▸ judging
  have wide : x.read.vocab = J.contents.schedules.terms.vocabulary := tie.seated.2.1.symm
  have own' : (s.onTensors tensorReaders).judge = some own := congrArg (Option.map _) is
  have same {l : List Token} (two : 2 ≤ l.length) : KL.Entry.Judge.renamed J.contents.schedules.terms none l = l := by cases l; exacts [(nomatch two), rfl]
  have room start l (two : 2 ≤ List.length l) : (s.onTensors tensorReaders).Takes (KL.Entry.Judge.renamed J.contents.schedules.terms start l) ↔ (src J).HasRoom start l := by
    simp only [SpecOnTensors.Takes, own', Option.mem_def, Option.some.injEq, exists_eq_left', SpecOnTensors.text, t.read]
    rw [KL.Final.Judge.hasRoom_iff _ two, a, b, c, wide]; refine and_congr_right' ?_; simp only [KL.Entry.Judge.renamed, List.length_cons, List.length_tail]; omega
  have bit w g l (two : 2 ≤ List.length l) : (s.onTensors tensorReaders).JudgeBit (weightsOf J w) (safeguardOf J g) l ↔ ¬ (s.onTensors tensorReaders).Takes l ∨ J.Objects w g l := by
    have k := KL.Final.Judge.bit_iff (Judges.weightsOf J w) (Judges.safeguardOf J g) tie found (start := none) (r := ⟨l, [], 0, 0, none, none, false⟩) (model w) (by simpa [KL.Eval.Request.text] using two)
    simp only [KL.Eval.Request.text, List.append_nil, KL.Final.Judge.Bit, show (src J).schedules = J.contents.schedules from rfl, ← room none l two, same two] at k
    simp only [SpecOnTensors.JudgeBit, own', Option.mem_def, Option.some.injEq, exists_eq_left', SpecOnTensors.judgeValues, SpecOnTensors.run, SpecOnTensors.model, SpecOnTensors.text, t.read, asks (Judges.weightsOf J w)]
    exact k.symm
  refine ⟨fun l v => ?_, fun w => (Proofs.Tie.served_model _).2 (by rw [SpecOnTensors.model, SpecOnTensors.text, t.read]; exact (model w).member), fun g => ⟨own, own', ?_⟩, room, fun w g l two no => (bit w g l two).2 (.inl no), fun w g l two takes => ?_⟩
  · rw [SpecOnTensors.judgeRequest, own', Option.bind_some, Option.elim_some, ← a, ← d, ← named.2.2.2]; rfl
  · rw [SpecOnTensors.judgeValues, SpecOnTensors.text, t.read, safeguard_eq, ← t.2.1]; exact KL.Final.Judge.judgeIn_isMember _ tie found
  rw [bit w g l two, or_iff_right (not_not.2 takes), Judge.Bit, or_iff_right (not_not.2 (same two ▸ takes_of_room J two ((room none l two).1 ((same two).symm ▸ takes))))]

structure Says (s : SpecOnTensors) (J : Judge) : Prop extends Tie s J where
  listed : 20 ∈ J.parameters.scores

attribute [local irreducible] VerifierDescription.cachedJudge in
theorem readsTied (pp : Params) : ∃ J x, Is pp.description J ∧ Tied pp.spec J x ∧ 20 ∈ J.parameters.scores ∧ (pp.description.cachedJudge pp.description.version).isSome := by
  obtain ⟨-, kept, files, text⟩ := of_decide_eq_true pp.passes
  obtain ⟨first, e⟩ := Option.isSome_iff_exists.1 kept
  obtain ⟨_, u, _, fault, a, b⟩ := stored_gives e
  obtain ⟨-, J, read, rfl, hints, listed, -⟩ := judgeProgramRunsValidityChecks _ _ _ _ _ a b
  obtain ⟨x, data, tie⟩ := KL.Dsl.judges_of fault read.1; rw [read.2.1] at tie
  rw [u, Option.any_some, tie.whole] at text
  exact ⟨J, x, is_of read u hints, ⟨tie, (of_decide_eq_true text).1, (data.1 ▸ files.1).trans (x.contents_eq data.2).symm⟩, listed, kept⟩
theorem reads (pp : Params) : ∃ J, Is pp.description J ∧ Says pp.onTensors J ∧ pp.shapes = parOf J ∧ (pp.description.cachedJudge pp.description.version).isSome :=
  let ⟨J, _, is, t, listed, kept⟩ := readsTied pp; ⟨J, is, ⟨tie_of t, listed⟩, by simp only [SeparatedParameters.shapes, show (pp.description.raw 0).parsedJudge = _ from is.2.1]; rfl, kept⟩

/-- Only the labels of length variant 0 count. -/
theorem under_eq (J : Judge) (x : DomainSeparators) : J.iop.under x =
    J.iop.withSeparators x.label x.label' x.proofLabel x.proofLabel' (fun _ => x.batchLabel 0) (fun _ => x.indexLabel 0) x.commitIndexLabels := by
  obtain ⟨I, e⟩ := indices_one J
  simp only [HolographicProtocol.under, HolographicProtocol.withSeparators, e]; rfl

def Is.pick {d J} (a : Is d J) (x : DomainSeparators) (apart : (J.iop.under x).IndicesApart) : PickedJudge :=
  ⟨J, _, a.1, x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0, x.indexLabel 0, x.specDigest 0, x.commitIndexLabels, under_eq J x ▸ apart⟩

theorem Is.labels {d J} (a : Is d J) (x) : checkJudgeSeparators d x 0 = if apart : _ then (a.pick x apart).validateDigests else pure false := by
  simp only [checkJudgeSeparators, a.judge, Option.elim_some, true_and]
  split <;> rfl

theorem labelsPass_eq (pp : Params) (h) : pp.separatorsPass.evaluate h = (checkJudgeSeparators pp.description pp.separators 0).evaluate h := by
  obtain ⟨J, -, -, e, -⟩ := reads pp
  rw [SeparatedParameters.separatorsPass, e]
  simp only [parOf, List.range_one, List.allM, DeterministicAlgorithm.evaluate_bind]
  cases (checkJudgeSeparators pp.description pp.separators 0).evaluate h <;> rfl

def ownLabels (J : Judge) : DomainSeparators := let T := J.contents.schedules
  ⟨T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, fun _ => T.describe, fun _ => T.indexFrame, fun _ => T.states, none⟩
theorem Is.publishedSeparators {d J} (a : Is d J) : judgeModelChecker.publishedSeparators d = ownLabels J := by
  simp only [show (d.raw 0).parsedJudge = _ from a.2.1]; rfl
theorem own_apart (J : Judge) : (J.iop.under (ownLabels J)).IndicesApart := (apart_of _ none).2 J.formed.2.2
theorem Is.own {d J} (a : Is d J) : J.iop.under (ownLabels J) = J.iop := own_iop (a.pick _ (own_apart J))
theorem Is.stored {pp : Params} {J} (a : Is pp.description J) : pp.published.translated = J.translated (pp.description.raw 0) := by
  change (judgeModelTranslator.translate pp.description).under (judgeModelChecker.publishedSeparators pp.description) = _
  rw [a.interpret, a.publishedSeparators]; exact Core.under_self _ _ a.own
theorem Is.stored_pass {d J} (a : Is d J) : (checkJudgeSeparators d (judgeModelChecker.publishedSeparators d) 0).evaluate blake2bHash = true := by
  rw [a.publishedSeparators, a.labels, dif_pos (own_apart J)]; exact own_tie (a.pick _ (own_apart J))

theorem plans (pp : SeparatedProverParameters judgeModelChecker judgeModelTranslator) {J} (a : Is pp.description J) : let X := pp.proverDescription.programs 0
    (∃ setup : JudgeProverSetup J, setup.description = X) ∧ batchesPerCopy J.contents.schedules X = pp.bound.batches ∧ 1 ≤ pp.bound.links ∧
      AllowsLinks J.contents.schedules X pp.bound.links pp.bound.batches ∧ ∃ u v, J.Takes [u, v] := by
  have passes := pp.proverPasses
  simp only [checkJudgeProverDescription, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at passes
  obtain ⟨_, u, report, runs, _, -, _, g, e⟩ := passes
  obtain rfl := Option.mem_unique a.2.2 u
  rw [← a.hints.1, ← a.hints.2.1, ← a.hints.2.2] at runs
  obtain ⟨b, c, d, f, t, -⟩ := programValidatesJudgeProverDescription J _ a.1 _ _ _ runs (by by_contra no; simp [guard, no, failure] at g)
  rw [← e]; exact ⟨b, c, le_min d (by norm_num), f, t⟩

end Proofs.Extra.Judged
