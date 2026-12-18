-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import Statements.Code.JudgePrograms
import KL.ResealJudge
set_option autoImplicit false
noncomputable section
namespace Statements

/-! **The cached check of a judge model.** A version of the verifier program ties the first length variant to its text, runs the validity checks for judge models, checks the index commitments and caches the result. -/
def VerifierDescription.cachedJudge (description : VerifierDescription)
    (version : String) : Option ByteArray := do
  let raw := description.raw 0
  let kept ← KL.Entry.Judge.keepSpecified raw.pin raw.texts raw.certificates
    raw.oneTimeNames raw.batchNames (← raw.statement) version description.data
  KL.Entry.sealingAll (KL.Entry.Judge.marked version)
    (KL.Hash.blake false kept) kept raw.indexCommitments

/-! **Parsing a judge model's description.** This program parses the description by the implementation's parser, as in `Judge.ReadFrom`. -/
def RawVerifierDescription.parsedJudge (raw : RawVerifierDescription) :
    Option KL.Final.Files :=
  (KL.Main.papers raw.texts).toOption.map fun (T, _) =>
    ⟨T, raw.certificates, KL.Bridge.laidBy (KL.Main.laidOf raw.texts),
      raw.oneTimeNames, raw.batchNames⟩

/-! **The check of a judge model's verifier description.** The description has one length variant, for which a cached check is written. Its text has the class definition and the protocol parameters, its files give the contents, and the model class has no model texts. -/
def checkJudgeDescription (spec : Spec)
    (par : ProtocolParameters) (description : VerifierDescription) :
    Bool :=
  description.last = 0 ∧ (description.cachedJudge description.version).isSome ∧
    (spec.contents = KL.Dsl.readFiles description.data ∧ spec.models = []) ∧
    (description.raw 0).statement.any fun text =>
      (KL.Dsl.readKey text).toOption.any fun (own, parameters, _) =>
        own = spec.toSpec ∧ parameters = par.value

/-! **The check of a judge model's prover description.** This runs the implementation's check and its test that all allowed weights can be committed, and returns the numbers that the check prints, with at most $2^{15}$ links. -/
def checkJudgeProverDescription (description : VerifierDescription)
    (data : ProverDescription) : Option ProofBound := do
  let raw := description.raw 0
  let report ← KL.Klp.judged raw.certificates raw.oneTimeNames
    raw.batchNames (data.programs 0) raw.pin raw.texts (← raw.statement)
  let F ← raw.parsedJudge
  guard (report.yes ∧ KL.Bridge.pairOnto F.schedules F.layout = [])
  pure ⟨report.serves, min report.links (2 ^ 15)⟩

/-! **The validity checker of judge models.** This validity checker (`ValidityChecker`) has trivial commit parts. Its check that keys are covered accepts all, and its check on one commitment refuses all. The published separators are read off length variant $0$, without separators for indices of commit keys. -/
abbrev judgeModelChecker : ValidityChecker :=
  { VerifierDescription, ProverDescription
    CommitPart := Unit, commitPart _ _ := ()
    checkVerifierDescription := checkJudgeDescription
    coversKeys _ _ _ := true
    checkProverDescription := checkJudgeProverDescription
    checkShared _ := false
    publishedSeparators description :=
        match (description.raw 0).parsedJudge with
      | none => ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩
      | some ⟨T, _, _, _, _⟩ => ⟨T.model.frame, T.guard.frame, T.model.bound,
          T.guard.bound, fun _ => T.describe, fun _ => T.indexFrame,
          fun _ => T.states, none⟩ }

/-! **The judge model of a description.** This is the judge model that is read from length variant $0$ (`Judge.ReadFrom`), with its hints and its text. -/
def VerifierDescription.judge (description : VerifierDescription) :
    Option Judge :=
  let raw := description.raw 0
  chosen fun J => J.ReadFrom raw.texts ∧ J.contents ∈ raw.parsedJudge ∧
    J.description ∈ raw.statement

/-! **The IOP of a judge model.** A judge model has its IOP (`Judge.iop`) with one batch layout, the published keys, the maps to tensors, and the honest provers of prover setups with witnesses (`JudgeProverSetup.provers`). -/
def Judge.translated (J : Judge) (raw : RawVerifierDescription) :
    KeyedIOP ProverDescription :=
  let layout := J.contents.layout.laid.headD []
  { iop := J.iop
    batchLayout i bytes :=
      if i = 0 ∧ bytes = none then chosen fun _ => True else none
    key := raw.key, commitKey := raw.commitKey
    weights w := tensorsOf layout (arrayOf w.1)
    safeguard g := safeguardTensorsOf layout (arrayOf g.1)
    provers data secrets := {x | ∃ (setup : JudgeProverSetup J) (p : _),
      setup.description = data.programs 0 ∧
      (∀ own ∈ secrets, setup.HaveWitnesses own) ∧
      x = ⟨setup.provers p, fun ρ ρ' ofSafeguard =>
        if ofSafeguard then ρ' ofSafeguard else ρ ofSafeguard⟩} }

/-! **The check of a judge model's domain separators.** This is the check of hashes (`checkHashes`), with the model block, the constraint block and the whole of the judge model's text. It fails for length variants other than $0$, and if the indices aren't apart (`HolographicProtocol.IndicesApart`). -/
def checkJudgeSeparators (description : VerifierDescription)
    (labels : DomainSeparators) (i : ℕ) : DeterministicAlgorithm Bool :=
  open Classical in
  description.judge.elim (pure false) fun J =>
    if i = 0 ∧ (J.iop.under labels).IndicesApart then
      checkHashes J.contents (description.raw 0).texts labels
        (KL.Dsl.modelText J.description)
        (KL.Says.Judging.part J.description) J.description
    else pure false

/-! **The separators of a judge model.** The implementation's algorithm hashes the judge model's files (`KL.Final.Reseal.forJudge`). Where no judge model is read, it returns the published separators. -/
def makeJudgeSeparators (description : VerifierDescription) :
    DeterministicAlgorithm DomainSeparators :=
  description.judge.elim (pure
      (judgeModelChecker.publishedSeparators description))
    fun J => do
      let ⟨a, b, c, d, batch, states, index, once⟩ ← makeSeparators.run
        (KL.Final.Reseal.forJudge (description.raw 0).texts J.valid.choose)
      pure ⟨a, b, c, d, fun _ => batch, fun _ => index, fun _ => states, once⟩

/-! **The translator of judge models.** This translator (`Translator`) has no joint provers. Its tensor readers are FlashProve's (`tensorReaders`), and it gives one batch shape. Where no judge model is read, its IOP is FlashProve's (`translate`) and its check of domain separators fails. -/
abbrev judgeModelTranslator : Translator judgeModelChecker :=
  { translate description := description.judge.elim (translate description)
      (·.translated (description.raw 0))
    shapes description := ⟨1, fun _ => (description.raw 0).parsedJudge.elim
      ((shapesOf description).shape 0) (batchShapeOf ·.schedules false)⟩
    read := tensorReaders
    separators := makeJudgeSeparators
    checkSeparators := checkJudgeSeparators
    jointProvers _ _ := ∅ }

/-! **The calls for a judge model's safeguard bits.** These are the functions that the verifier program calls to write a judge model's cached check, to check the published proof strings, to find the judge model in the model class, and to give safeguard bits. Records and lines have numbers, which pair them. -/
def runJudge (spec : KL.Dsl.Spec)
    (judge : judgeModelChecker.VerifierDescription) (build : ℕ) (logging : Bool)
    (name : String) (D : Commitment) (published : ProofStrings)
    (batches : List (Bytes × List (ℕ × ℕ × Bytes × Bytes)))
    (records : List (ℕ × KL.Eval.Request)) :
    Option (List (Option Bool)) := do
  let (b, hash) := (List.toByteArray, KL.Hash.blake false)
  let (raw, D') := (judge.raw 0, published.safeguardCommitment)
  let mark := KL.Entry.Judge.marked (toString build)
  let own ← raw.statement
  let first ← judge.cachedJudge (toString build)
  let second ← KL.Entry.holding own logging D D' published.shared
    published.links mark (hash first) first
  let file ← KL.Entry.held own D D' mark (hash second) second
  let start ← KL.Entry.Judge.names spec own name
  pure (KL.Entry.Judge.verify (KL.Entry.Judge.within file.papers.terms own)
    (KL.Says.Judging.ofText own).length start
    (batches.map fun (batch, lines) =>
      (KL.Klv.verifyHeld logging file (b batch) none,
        lines.map fun (number, bits, client, opening) =>
          ⟨number, 0, 0, 0, b client, bits, b opening⟩))
    (records.map fun (number, r) =>
      { number, temperature := 0, seed := .empty
        prompt := r.prompt, reply := r.reply }))

/-! **The call for the flag.** This is the function with whose value the verifier program compares a stated value of the flag. The bits of all judge models are set to the given one. -/
def runFlag (spec : KL.Dsl.Spec) (bits : ℕ) (bit : Bool) : Option Bool :=
  KL.Entry.policy spec bits fun _ => bit

end Statements
