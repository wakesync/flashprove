-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The theorems on the text. Top/Iop.lean defines its IOP; the notions are those of ../lean-spec/STATEMENTS.html. -/
import Top.Whole
import Conform.Run
import Theorems.Headline
import Theorems.CoreComplete
import Theorems.CoreCompleteKept
import Theorems.ExtraSlots
noncomputable section
open scoped Classical
namespace Readable
open Statements

/-- The text at some inputs, for each key, with what it doesn't fix. laid says where tensors lie in the committed matrices. -/
structure Worded (last : ℕ) where
  inputs : Fin (last + 1) → Inputs
  keys : Fin (last + 1) → Key
  expands : ∀ i, key (inputs i) = .ok (keys i)
  free : Fin (last + 1) → Free
  laid : List KL.Bridge.Entry
/-- **The IOP of the text.** It reads no program of a description; conformance copies free and laid from one. -/
def Worded.translated {last} (x : Worded last) : KeyedIOP ProverDescription :=
  translatedOf (fun i => (x.keys i).parameters (x.free i)) (x.keys · |>.shared) (x.free · |>.indexCommitments) x.laid

/-- A description conforms if it has the text's inputs (but for work and choices) and free parts,
and each key passes the comparison (Conform/Whole). -/
def Conforms (d : VerifierDescription) (x : Worded d.last) : Prop := ∃ F ∈ d.parsed, x.laid = (F 0).layout.laid.headD [] ∧ ∀ i,
  let T := (F i).schedules; let named (H : KL.Klv.Half) := Named.mk H.frame H.bound H.indexFrame; let files := (x.free i).files
  (∃ a, x.inputs i = Conform.inputsOf T (F i).layout.lineup a) ∧
  x.free i = ⟨named T.model (F 0).meaning.Format, named T.guard (F 0).meaning.Shaped, T.describe, T.indexFrame, files,
    (d.raw i).indexCommitments⟩ ∧
  Conform.whole files T (x.keys i) (fun _ => (Conform.prove ·))
/-- The validity checker of the statements, and conformance. -/
abbrev checker : ValidityChecker := let K := validityChecker.core
  { K with
    VerifierDescription := Σ d : VerifierDescription, Worded d.last
    checkVerifierDescription s par x := K.checkVerifierDescription s par x.1 && Conforms x.1 x.2
    commitPart x := K.commitPart x.1, coversKeys s par x := K.coversKeys s par x.1
    checkProverDescription x := K.checkProverDescription x.1, checkShared _ := false
    publishedSeparators x := K.publishedSeparators x.1 }
/-- IOP and shapes come from the text. The domain separators are still digests of the description. -/
abbrev fromText : Translator checker := let T := translator.core
  { translate x := x.2.translated, read := T.read
    shapes x := ⟨x.1.last + 1, fun i => (x.2.keys (.ofNat _ i)).shape⟩
    separators x := T.separators x.1, checkSeparators x := T.checkSeparators x.1, jointProvers _ _ := ∅ }
def described (pp : PublicParameters checker) : PublicParameters validityChecker.core :=
  ⟨pp.spec, pp.parameters, pp.description.1, (Bool.and_eq_true_iff.1 pp.passes).1⟩

private theorem conforms (pp : PublicParameters checker) : Conforms pp.description.1 pp.description.2 :=
  of_decide_eq_true (Bool.and_eq_true_iff.1 pp.passes).2
private theorem like (pp : PublicParameters checker) : Top.Like (translate pp.description.1) pp.description.2.translated ∧
    shapesOf pp.description.1 = fromText.shapes pp.description := by
  obtain ⟨F, parsed, laid, h⟩ := conforms pp
  rw [Worded.translated, laid]
  exact (Top.whole_ok (described pp) parsed (fun _ _ _ => Conform.prove_ok) _ _ (h · |>.2.2) (h · |>.2.1)).1

private theorem compiled (E E' : TensorExtractor) (pp : PublicParameters checker) :
    (⟨_, E.reading E' fromText pp⟩ : Σ A : PreprocessingArgument specRelation, A.Extractor) =
      ⟨_, E.reading E' translator.core (described pp)⟩ :=
  (like pp).1.compiled (Proofs.Pair.readerOf (described pp)) pp.spec.served (some <$> makeSeparators pp.description.1) ..

/-- **The compiled text is FlashProve at the description**: indexer, commitment schemes and verifier are equal. -/
theorem textIsFlashProve (pp : PublicParameters checker) :
    flashProveArgument fromText pp = flashProveArgument translator.core (described pp) :=
  congrArg (·.1) (compiled default default pp)

/-- **Binding and soundness**: flashProveBindsAndIsSound, word for word, for the IOP of the text. -/
theorem textBindsAndIsSound :
    let ε := adaptiveSoundnessError
    ∃ E E' : TensorExtractor, let X := E.reading E' fromText
      (PreprocessingArgument.Binding X ε ∧ PreprocessingArgument.Sound X ε) ∧ BindsAndIsSound fromText E E' :=
  let ⟨E, E', a, b⟩ := flashProveBindsAndIsSound
  ⟨E, E', Top.argument_sound described (compiled E E') a,
    Top.sound (fun x => ⟨described x.1, x.2⟩) (fun x => ⟨(like x.1).1.under _, rfl, (like x.1).2.symm, rfl⟩) b⟩

/-- **The executable verifier decides as the compiled text does**, with BLAKE2b: executableIsTheVerifier for the text. -/
theorem executableRunsTheText (pp : SeparatedParameters checker fromText) (build : ℕ) (logging : Bool)
    (i : Fin pp.shapes.variants) (batchLayout C proof requests) :
    descriptionVerifier.verify pp.description.1 build logging i batchLayout C proof requests =
      pp.published.translated.answer i batchLayout C proof requests :=
  (executableIsTheVerifier ⟨described pp.1, pp.2⟩ build logging
    ⟨i, i.2.trans_eq (congrArg (·.variants) (like pp.1).2.symm)⟩ ..).trans
    (congrArg (· i batchLayout C proof requests) ((like pp.1).1.under _).answer.symm)

/-- The same with requests that are given without their texts. -/
theorem executableChecksSlotsOfTheText (pp : SeparatedParameters checker fromText) (build : ℕ) (logging : Bool)
    (i : Fin pp.shapes.variants) (batchLayout C proof requests bySlot) :
    descriptionVerifier.verifyWithSlots pp.description.1 build logging i batchLayout C proof requests bySlot =
      pp.published.translated.answerWithSlots i batchLayout C proof requests bySlot :=
  ((executableChecksSlots ⟨described pp.1, pp.2⟩).1 build logging
    ⟨i, i.2.trans_eq (congrArg (·.variants) (like pp.1).2.symm)⟩ ..).trans
    (congrArg (· i batchLayout C proof requests bySlot) ((like pp.1).1.under _).slots.symm)
/-- **The decisions are equal under any separators.** The statements on cached calls and on the Rust verifier end in these. -/
theorem decisionsAreTheTexts (pp : SeparatedParameters checker fromText) :
    let I := (translate pp.description.1).under pp.separators
    pp.translated.answer = I.answer ∧ pp.translated.answerWithSlots = I.answerWithSlots :=
  ⟨((like pp.1).1.under _).answer, ((like pp.1).1.under _).slots⟩

/-- **The files are circuits that compute what the text defines**, and the programs read no other file. -/
theorem circuitsCompute (pp : PublicParameters checker) :
    let x := pp.description.2; let K := x.keys 0; let X := x.free 0
    ((∀ i, (x.keys i).BatchComputes (x.free i)) ∧
      K.CommitComputes X K.weights X.weights ∧ K.CommitComputes X K.safeguard X.safeguard) ∧
    ∀ i, ∀ P ∈ [(x.keys i).batch, (x.keys i).weights.commit, (x.keys i).safeguard.commit], P.oneFile := by
  obtain ⟨F, parsed, -, h⟩ := conforms pp
  refine ⟨(Top.whole_ok (described pp) parsed (fun _ _ _ => Conform.prove_ok) _ _ (h · |>.2.2) (h · |>.2.1)).2, fun i => ?_⟩
  have := (h i).2.2; simp only [Conform.whole, Bool.and_eq_true] at this; exact List.all_eq_true.1 this.1.1.1

/-- **The settings are those of the spec**, but for the bounds and plans that KL.Ends.Lineup.bare and core drop. -/
theorem settingsAreTheSpecs (pp : PublicParameters checker) (i) :
    ∃ U, pp.spec.resolvedText.walk = .ok U ∧ U.core = (pp.description.2.inputs i).lineup.bare.core :=
  let ⟨_, parsed, _, h⟩ := conforms pp; let ⟨_, e⟩ := (h i).1; e ▸ Top.walked (described pp) parsed i
/-- **So are scores, temperature, the terms of requests, the longest request and the slots**, at a key of the parameters. -/
theorem inputsAreTheSpecs (pp : PublicParameters checker) (i) : let x := pp.description.2.inputs i
    ∃ y : KL.Dsl.Inputs, ((y.given = none ∧ y.read = pp.spec.resolvedText) ∧
      y.key ∈ (pp.parameters.value.field "keys").items) ∧
      ((∀ c < 42, x.scores.testBit c = y.own.decoding.lists c) ∧ x.hottest = y.own.decoding.hottest) ∧
      x.terms.toManner.computing =
        { y.guards.manner y.spec.vocab (x.lineup matches .ten _ | .every ..) with start := y.spec.start } ∧
      KL.Says.rule x.terms (if x.lineup.lengthy then x.terms.rows else 1024) = y.rule ∧
      y.batch.places ∈ [x.slots, x.slots / 2] := by
  obtain ⟨_, parsed, -, h⟩ := conforms pp
  obtain ⟨⟨_, e⟩, -⟩ := h i
  obtain ⟨y, _, a, b, t⟩ := Top.tied (described pp) parsed i
  rw [e]
  refine ⟨y, ⟨a, b ▸ t.whole.2⟩, ⟨t.scores.2.1.2, t.scores.2.2⟩, t.manner.1, t.batched.1.1, ?_⟩
  rw [← Option.some.inj t.batched.1.2]; dsimp only; split <;> simp [Conform.inputsOf]

/-- **The verifier doesn't refuse all**: given a valid prover description, its complete provider proves some request. -/
theorem textIsComplete (pp : ProverParameters checker) : let A := flashProveArgument fromText pp.toPublicParameters
    (∀ hash, (A.index.evaluate hash).isSome) ∧ ∃ P : A.Provider, P.Complete ∧ ∃ w g, P.Holds w g ∧
      ∃ key r, A.Serves key r ∧ specRelation.IsValid A.spec (P.model w) (P.constraints g) r := by
  rw [textIsFlashProve]
  let q : ProverParameters validityChecker.core := ⟨described pp.1, pp.proverDescription, pp.bound, pp.proverPasses⟩
  obtain ⟨a, ⟨P, m⟩, all⟩ := flashProveIsComplete q
  obtain ⟨-, -, ⟨w, g, holds⟩, valid⟩ := secretsAreMembers q P m
  exact ⟨a.2.1, P, (all _ P m).2, w, g, holds, (valid w g holds).1⟩

/-- **A yes of the program conform** for all keys of a description that parses gives a text to which it conforms. -/
theorem conformSaysConforms (d : VerifierDescription) (parses : d.parsed.isSome) (a : Fin (d.last + 1) → Conform.Author)
    (yes : ∀ i, Conform.conform (d.raw i).texts (a i)) :
    ∃ x, Conforms d x ∧ ∀ F ∈ d.parsed, ∀ i, x.inputs i = Conform.inputsOf (F i).schedules (F i).layout.lineup (a i) ∧
      (x.free i).files = Conform.filesIn (d.raw i).texts := by
  obtain ⟨F, parsed⟩ := Option.isSome_iff_exists.1 parses
  choose K expands ok using fun i => Top.conform_ok parsed (yes i)
  exact ⟨⟨_, K, expands, fun i => ⟨_, _, _, _, Conform.filesIn (d.raw i).texts, _⟩, _⟩,
    ⟨F, parsed, rfl, fun i => ⟨⟨_, rfl⟩, rfl, ok i⟩⟩, fun _ m _ => by cases parsed.symm.trans m; exact ⟨rfl, rfl⟩⟩

/-- info: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
open Lean in
run_cmd do
  let all ← [``textIsFlashProve, ``textBindsAndIsSound, ``executableRunsTheText, ``circuitsCompute, ``settingsAreTheSpecs,
    ``inputsAreTheSpecs, ``executableChecksSlotsOfTheText, ``decisionsAreTheTexts, ``textIsComplete,
    ``conformSaysConforms].flatMapM fun n => Array.toList <$> collectAxioms n
  logInfo m!"{all.eraseDups}"
end Readable
