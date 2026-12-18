-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The theorems on root, root link and twin. Top/TwinIop.lean defines the IOP. -/
import Top
import Top.Twin
import Theorems.ExtraMasters
noncomputable section
open scoped Classical
namespace Readable
open Statements
open private like conforms from Top

/-- The text of a same-weights proof beside these weights, with what it doesn't fix. laid says where tensors lie in the root. -/
structure TwinChoice where
  (inputs : Inputs) (weights : Committed) (symbols : ℕ) (choices : String → Choices)
  key : Key
  expands : twinKey inputs weights symbols choices = .ok key
  free : Free
  laid : List KL.Bridge.Entry
/-- Inputs, weights and files are those of the first key, the free parts the descriptions', and the comparison passes. -/
def TwinConforms (d : VerifierDescription) (x : Worded d.last) (e : SameWeightsDescription) (y : TwinChoice) : Prop :=
  ∃ F ∈ d.parsed, ∃ R ∈ e.parsed, let T := Conform.joined (F 0).schedules R.papers; let files := (x.free 0).files
    let named (H : KL.Klv.Half) := Named.mk H.frame H.bound H.indexFrame fun _ => True
    (y.inputs = x.inputs 0 ∧ y.weights = (x.keys 0).weights) ∧
    y.laid = (R.layout.laid.headD []).filter (·.n.kind = .weight) ∧
    y.free = ⟨named T.model, named T.guard, T.describe, [], files, e.raw.indexCommitments⟩ ∧
    Conform.twinned (Conform.prove ·) files T y.key
abbrev twinChecker : SameWeightsChecker checker := let L := validityChecker.sameWeights
  { L with
    Description := SameWeightsDescription × TwinChoice
    check x e := if TwinConforms x.1 x.2 e.1 e.2 then L.check x.1 e.1 else none
    checkProver x data e := L.checkProver x.1 data e.1, publishedSeparators e := L.publishedSeparators e.1 }
/-- **The same-weights IOP of the text.** -/
abbrev twinFromText : SameWeightsTranslator twinChecker :=
  { translate x e := twinOf (e.2.key.twinParameters e.2.free) () e.2.free.indexCommitments.toList x.2.laid e.2.laid
    checkSeparators x s e := translator.sameWeights.checkSeparators x.1 s e.1 }
def describedTwin (pp : SameWeightsParameters fromText twinFromText) :
    SameWeightsParameters (K := validityChecker.core) (L := validityChecker.sameWeights) translator.core translator.sameWeights :=
  ⟨⟨described pp.1.1, pp.separators⟩, pp.sameWeights.1, pp.compared, (Option.ite_none_right_eq_some.1 pp.sameWeightsPasses).2,
    pp.referenceSeparators⟩

private theorem alike (pp : SameWeightsParameters fromText twinFromText) : let y := pp.sameWeights.2
    Top.Like (translateSameWeights pp.description.1 pp.sameWeights.1) (twinFromText.translate pp.description pp.sameWeights) ∧
    y.key.CommitComputes y.free y.key.weights y.free.weights := by
  obtain ⟨V, E, r, -⟩ := Proofs.Extra.Equal.reads (describedTwin pp)
  obtain ⟨F, parsed, R, parsed', -, laid', free, ok⟩ := (Option.ite_none_right_eq_some.1 pp.sameWeightsPasses).1
  obtain ⟨_, twice, laid, -⟩ := conforms pp.1.1
  cases parsed.symm.trans twice; cases (Proofs.Front.parsed_of r.chose.is.2).symm.trans parsed
  cases r.parsed.symm.trans parsed'
  erw [r.interpret]; dsimp only [twinFromText]; rw [laid, laid', free]
  exact Top.twin_like E (fun _ => Conform.prove_ok) ok _ _

/-- **The compiled text is the same-weights argument at the descriptions.** -/
theorem twinIsFlashProve (pp : SameWeightsParameters fromText twinFromText) :
    sameWeightsArgument pp = sameWeightsArgument (describedTwin pp) :=
  congrArg (fun A => { A.1 with Serves _ r := r = emptyRequest })
    ((alike pp).1.compiled (R := sameWeightsRelation) ⟨id, id, id⟩ pp.compared _ default default)

/-- **The same-weights program decides as the compiled text does**: the first part of sameWeightsExecutableIsTheVerifier. -/
theorem executableRunsTheTwin (pp : SameWeightsParameters fromText twinFromText) (logging M C) (proof : ProofStrings) (r opening)
    (named : proof.safeguardCommitment = M) : let I := pp.published.translatedComparison
    descriptionVerifier.verifySameWeights pp.description.1 pp.sameWeights.1 logging M C proof r opening =
      if I.passes 0 none proof (I.iop.checkAll C M { r with bits := 0 } · opening)
      then if pp.compared = none then 0 else 2 else 1 :=
  ((sameWeightsExecutableIsTheVerifier (describedTwin pp)).1 logging M C proof r opening named).trans
    (congrArg (if · = true then _ else _) (((alike pp).1.under _).passesAll ..).symm)

/-- **Soundness**: sameWeightsProofsAreSound, word for word, for the IOPs of the text. -/
theorem twinsAreSound :
    let T := fromText
    let U := twinFromText
    let b := bindingErrorForAnyProtocol
    ∃ (E E' : TensorExtractor) (X : ReferenceExtractor),
      BindsAndIsSound T E E' ∧
      RarelyFooledRepeatedly (fun C (π : AnyProof T) => π.accepted C)
        (fun C Q π accepted => accepted ∧ ¬ π.MeetsScore E C Q) errorForAnyProtocol ∧
      (∀ C Q, ∀ W ∈ E C Q, W ∈ X none C Q) ∧
      RarelyFooledRepeatedly (fun (C, M) (π : AnySameWeightsProof T U) => π.accepted C M)
        (fun (C, M) Q ⟨pp, _, r, _⟩ accepted => accepted ∧
          ¬ ∃ W ∈ X none C Q, ∃ W' ∈ X pp.compared M Q, sameWeightsRelation.IsValid pp.compared W W' r)
        (fun n k => errorForAnyProtocol n (2 * k)) ∧
      IsStable (fun M Q => (X · M Q)) b ∧
      SoundForReference T U E E' X (fun l j n k =>
        errorForManyCommitments (l + j) n k + errorForManyCommitments j n (2 * j) + b n) ∧
      SoundForCommitmentsAtAnyTime T U X E' (fun l n k => errorForManyCommitments l (2 * n) (8 * k)) ∧
      (∀ M Q x x', ∀ W ∈ X x M Q, ∀ W' ∈ X x' M Q, W = W' ∧ x = x') ∧
      let S (pp : SameWeightsParameters T U) :=
        let I := pp.translatedComparison
        (I.iop.safeguard.scheme (ofSafeguard := true) I.iop.drawString).onTensors I.safeguard
      ∀ (n n' : ℕ) (committer : Statements.Bounded n
          (Commitment × Statements.Bounded n' (Σ pp, (IndexKey × Tensors) × (S pp).Opening))),
        Prob (do
            let ((M, opener), Q) ← committer.val.withTrace
            let ⟨pp, (key, W), opening⟩ ← opener.val
            let separated ← pp.allSeparatorsPass.toRandomized
            let opens ← ((S pp).opens key (M, []) W opening).toRandomized
            pure (separated = true ∧ opens = true ∧ X pp.compared M Q ≠ some W))
          {won | won} ≤ b (n + n') := by
  obtain ⟨E, E', X, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := sameWeightsProofsAreSound
  let π (x : SeparatedParameters checker fromText) : SeparatedParameters validityChecker.core translator.core :=
    ⟨described x.1, x.2⟩
  choose f hf score using Top.proofs_map π fun x => ⟨(like x.1).1.under _, rfl, (like x.1).2.symm, rfl⟩
  choose q hq using fun pp => ((alike pp).1.under pp.jointSeparators).bare
  let g (a : AnySameWeightsProof fromText twinFromText) : AnySameWeightsProof _ _ := ⟨describedTwin a.1, q a.1 a.2.1, a.2.2⟩
  have hg a : (∀ C M, (g a).accepted C M = a.accepted C M) ∧ (g a).compared = a.compared :=
    ⟨fun C M => congrArg (fun c : Bytes → Check Unit => do
      pure ((← a.1.allSeparatorsPass) && (← decides (c a.2.2.2.2)))) (hq ..).symm, rfl⟩
  refine ⟨E, E', X, Top.sound π (fun x => ⟨(like x.1).1.under _, rfl, (like x.1).2.symm, rfl⟩) h₁,
    Top.repeated (fun a => ⟨f a, fun C => ⟨((hf a).1 C).symm, fun Q => by simp only [score]⟩⟩) h₂, h₃,
    Top.repeated (fun a => ⟨g a, fun C => ⟨((hg a).1 ..).symm, fun _ => rfl⟩⟩) h₄, h₅,
    Top.reference hf hg h₆, Top.anyTime hf hg h₇, h₈, ?_⟩
  intro S n n' a
  obtain ⟨b, e⟩ := Top.rootOpens describedTwin (S' := S) (S := fun pp => let I := pp.translatedComparison
      (I.iop.safeguard.scheme true I.iop.drawString).onTensors I.safeguard)
    (fun pp => ((alike pp).1.under pp.jointSeparators).scheme) (pass := (·.allSeparatorsPass)) (X := (X ·.compared)) a
  exact (congrArg (Prob · _) e).trans_le (h₉ n n' b)

/-- **The circuit of the weights' commit proof computes what the text defines** here too. The other programs have none. -/
theorem twinCircuitComputes (pp : SameWeightsParameters fromText twinFromText) : let y := pp.sameWeights.2
    y.key.CommitComputes y.free y.key.weights y.free.weights := (alike pp).2

/-- **A yes of conform twin** gives a text to which the same-weights description conforms, beside the text of the keys. -/
theorem conformTwinSaysConforms (d : VerifierDescription) (x : Worded d.last) (e : SameWeightsDescription) (a : Conform.Author)
    {F} (parsed : d.parsed = some F) (inputs : x.inputs 0 = Conform.inputsOf (F 0).schedules (F 0).layout.lineup a)
    (files : (x.free 0).files = Conform.filesIn (d.raw 0).texts) (yes : Conform.conformTwin (d.raw 0).texts e.raw.texts a) :
    ∃ y, TwinConforms d x e y ∧ y.choices = a.choices := by
  obtain ⟨R, K, J, read, first, expands, ok⟩ := Top.conformTwin_ok parsed yes
  rw [← inputs] at first expands; cases first.symm.trans (x.expands 0)
  exact ⟨⟨_, _, _, _, J, expands, _, _⟩, ⟨F, parsed, R, read, ⟨rfl, rfl⟩, rfl, rfl, files ▸ ok⟩, rfl⟩

/-- info: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
open Lean in
run_cmd do
  let all ← [``twinIsFlashProve, ``executableRunsTheTwin, ``twinsAreSound, ``twinCircuitComputes,
    ``conformTwinSaysConforms].flatMapM fun n => Array.toList <$> collectAxioms n
  logInfo m!"{all.eraseDups}"
end Readable
