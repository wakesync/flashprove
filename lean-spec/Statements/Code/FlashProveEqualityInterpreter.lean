-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveEqualityChecks
import Statements.Code.FlashProveInterpreter
import Statements.Code.MasterService
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The parsed pair of descriptions.** A verifier description is read as in the translator (`translate`), and a same-weights description by its parser (`SameWeightsDescription.parsed`). -/
def SameWeightsDescription.ReadAs (e : SameWeightsDescription)
    (description : VerifierDescription)
    (x : Σ V, SameWeightsVerifierDescription V) : Prop :=
  x.1 ∈ (chosen fun V : ParsedVerifierDescription =>
    V.last = description.last ∧
    ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i))) ∧
  x.2.contents ∈ e.parsed

/-! **The honest provers of same-weights proofs.** They have the committers of the commit programs in the joint prover description (`SameWeightsProverDescription.joint`), and its online prover (`SameWeightsProverDescription.onlineProver`). A map says which weights of the verifier description a matrix is. The weights have their one-time tables, and further arrays are given for the proof and for the _reference matrix_, which holds the reference weights. There are no links. -/
def SameWeightsProverDescription.provers {V : ParsedVerifierDescription}
    {data : KL.Klv.Scrolls} (E : SameWeightsProverDescription V data)
    (T : Tables V) (weights : E.sameWeights.iop.Weights → V.iop.Weights)
    (σ : E.sameWeights.iop.Secrets → Arrays Scalar)
    (σ' : E.sameWeights.iop.Secrets → List Bytes → Arrays Scalar) :
    HonestProvers E.sameWeights.iop :=
  let J := E.sameWeights.joint
  let program second :=
    oneTimeProgramOf J E.joint second false (V.IsWeights, ⊤)
  let sample (program : ProverProgram) :=
    RandomTape.sample program.lines program.cells
  let committer second M tables :=
    (formatOf J.schedules second fun _ => True).committer false
      (program second) (fun _ => M) tables
  { Tape := Bool → RandomTape, LinkTape := Unit, BatchTape := RandomTape
    sampleTape := do
      let ρ ← sample (program false)
      let ρ' ← sample (program true)
      pure fun second => if second then ρ' else ρ
    sampleLinkTape := pure ()
    sampleBatchTape _ := sample (batchProgramOf J E.joint)
    modelCommitter w ρ _ :=
      let M := arrayOf (weights w).1
      committer false M (fun string =>
        T.oneTime false ((V.format false).arrays string) M) (ρ false)
    safeguardCommitter x ρ _ :=
      let M := arrayOf x.2.1
      committer true M (fun _ => Function.update (σ x) 5 M) (ρ true)
    onlineProver _ x ρ _ τ _ := E.onlineProver (weights x.1)
      (arrayOf x.2.1) (σ' x) (ρ false) (ρ true) τ
    onlineRunsPerCopy := batchesPerCopy J.schedules E.joint
    alone _ := (), scoresToTry _ := [0] }

/-! **The IOP of a same-weights description.** It is the same-weights protocol (`SameWeightsVerifierDescription.iop`). Its provers have the tables of a prover setup (`ProverSetup`) for the weights, take reference matrices that match these (`SameWeightsVerifierDescription.Matches`), and prove a prompt of eleven zeros with an output of one zero. There is one batch layout, and all keys but the commit key of the weights are empty. The weights are mapped to tensors by the layout of length variant $0$, and a reference matrix by that of its format (`ReferenceFormat`). If no pair is read (`SameWeightsDescription.ReadAs`), the IOP is that of a description without strings (`translate`), and there are no provers. -/
def translateSameWeights (description : VerifierDescription)
    (e : SameWeightsDescription) :
    KeyedIOP (ProverDescription × KL.Klv.Scrolls) :=
  match chosen (e.ReadAs description) with
  | some ⟨V, E⟩ =>
    let key := e.raw.indexCommitments.toList
    { iop := E.iop
      batchLayout i bytes := if i = 0 ∧ bytes = none then some () else none
      key _ := {}
      commitKey _ second :=
        if second then {} else ⟨key.take 32, key.drop 64⟩
      weights w :=
        tensorsOf ((V.contents 0).layout.laid.headD []) (arrayOf w.1)
      safeguard m := tensorsOf E.reference.layout (arrayOf m.1)
      provers := fun (data, own) secrets => {x |
        ∃ (held : Set V.iop.Secrets) (setup : ProverSetup V held)
          (passes : _) (weights σ σ' : _),
        (∀ i, setup.description i = if description.last = 0
          then data.programs i else withCommonTape (data.programs i)) ∧
        (∀ y ∈ secrets, (∃ g, (weights y.1, g) ∈ held) ∧
          arrayOf (weights y.1).1 = arrayOf y.1.1 ∧
          E.Matches (weights y.1) (arrayOf y.2.1)) ∧
        x = ⟨SameWeightsProverDescription.provers
            ⟨E, own, (.replicate 11 0, [0]), passes⟩
            (data := setup.description 0) setup.tables weights σ σ',
          fun ρ ρ' second => if second then ρ' second else ρ second⟩} }
  | none => { translate ⟨"", 0, fun _ => { e.raw with texts _ := none }, []⟩ with
      provers _ _ := ∅ }

/-! **The check of domain separators for same-weights proofs.** The implementation has a record of both descriptions with given domain separators (`KL.Final.Bonded`). It exists only if the commit-key label of the reference weights shows whether it names a model, and without it the check fails. Its check tests that the separators hold the digests of the data, under the hash function in use. -/
def checkSameWeightsSeparators (description : VerifierDescription)
    (x : DomainSeparators)
    (e : SameWeightsDescription) (y : Bytes × Bytes × Bytes) :
    DeterministicAlgorithm Bool :=
  let raw := description.raw 0
  (chosen fun R : KL.Final.Bonded false => let F := R.plan
    (∃ z ∈ chosen (e.ReadAs description),
      F.setup = z.1.variant 0 ∧ R.root = z.2.contents) ∧
    F.texts = raw.texts ∧ F.statement = raw.statement ∧
    R.texts = e.raw.texts ∧ (R.frame, R.oneTime, R.batch) = y ∧
    F.onceFrames = x.commitIndexLabels ∧
    [F.frame, F.safeguardFrame, F.oneTime, F.safeguardOneTime, F.batch,
        F.states, F.indexFrame] =
      [x.label, x.label', x.proofLabel, x.proofLabel', x.batchLabel 0,
        x.specDigest 0, x.indexLabel 0]).elim
    (pure false) fun R => checkHashes.run R.tieOnce

/-! **The same-weights translator of FlashProve.** This is the translator (`SameWeightsTranslator`) with these two entries. -/
abbrev flashProveSameWeightsTranslator :
    SameWeightsTranslator flashProveSameWeightsChecker :=
  ⟨translateSameWeights, checkSameWeightsSeparators⟩

end Statements
