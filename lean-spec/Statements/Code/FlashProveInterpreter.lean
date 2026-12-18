-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveChecks
import Statements.Code.Shared
import KL.ResealTop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable [intake : KL.Final.Intake]

/-! **The check of domain separators.** This oracle algorithm takes the parsed description as the translator does (`translate`), and rejects if there is none, if it has no length variant $i$, or if the indices under the given separators aren't apart (`HolographicProtocol.IndicesApart`). Otherwise it runs the check of hashes (`checkHashes`) on length variant $i$ with its separators. The sources are the parts of the printed class definition in the raw length variant for the model and for the safeguard (`partTitle`), and the whole text. -/
def checkSeparators (description : VerifierDescription)
    (labels : DomainSeparators)
    (i : ℕ) : DeterministicAlgorithm Bool :=
  bif intake.door.lets True then
    pure (labels = publishedSeparators description) else
  match chosen fun V : ParsedVerifierDescription => V.last = description.last ∧
    ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i)) with
  | some V =>
    if i ≤ V.last ∧ (V.iopWith labels).IndicesApart then
      let raw := description.raw (.ofNat _ i)
      let F := V.contents (.ofNat _ i)
      checkHashes F raw.texts
        { labels with
          batchLabel _ := labels.batchLabel i
          indexLabel _ := labels.indexLabel i
          specDigest _ := labels.specDigest i }
        (raw.statement.map (partTitle F false))
        (raw.statement.map (partTitle F true)) raw.statement
    else pure false
  | none => pure false

/-! **The keyed IOP of a description.** Choose (`chosen`) a parsed verifier description (`ParsedVerifierDescription`) whose length variants the raw ones are read as (`RawVerifierDescription.ReadAs`). The keyed IOP (`KeyedIOP`) has its IOP (`ParsedVerifierDescription.iop`), the keys in the raw length variants, and the maps to tensors of the first tensor layout of length variant $0$ (`tensorsOf`, `safeguardTensorsOf`). Its provers are those of the prover setups (`ProverSetup`) with the given prover description, taken with the common tape if there are several length variants (`withCommonTape`). Two tapes are joined by taking the part for the weights from the first and the part for the safeguard from the second. If there is no such parsed description, the IOP has no secrets and no batch layouts. -/
def translate (description : VerifierDescription) :
    KeyedIOP ProverDescription :=
  match chosen fun V : ParsedVerifierDescription => V.last = description.last ∧
    ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i)) with
  | some V =>
    let layout := (V.contents 0).layout.laid.headD []
    { iop := V.iop
      batchLayout i bytes :=
        if i ≤ V.last ∧ bytes.isSome = V.sharedSlots i
        then V.readBatchLayout (.ofNat _ i, bytes.getD []) else none
      key p := (description.raw (.ofNat _ p.1)).key p
      commitKey p := (description.raw (.ofNat _ p.1)).commitKey p
      weights w := tensorsOf layout (arrayOf w.1)
      safeguard g := safeguardTensorsOf layout (arrayOf g.1)
      provers data secrets := {x | ∃ setup : ProverSetup V secrets,
        (∀ i, setup.description i = if description.last = 0
          then data.programs i else withCommonTape (data.programs i)) ∧
        x = ⟨setup.provers, fun ρ ρ' ofSafeguard =>
          if ofSafeguard then ρ' ofSafeguard else ρ ofSafeguard⟩} }
  | none =>
    let format : OracleFormat := ⟨0, 0, .whole false⟩
    let encoding : Encoding Empty :=
      ⟨format, format, Unit, fun _ => (·.elim), 0, fun _ => (·.elim),
        fun _ _ _ _ _ => .reject, fun _ _ _ _ _ => .reject, none, [], []⟩
    ⟨{ Weights := Empty, Safeguard := Empty, BatchLayout := Empty
       BatchResult := Empty, weights := encoding, safeguard := encoding
       nextToken := (·.elim), WellFormed _ _ := False
       ValidOutput := (·.elim), randomString := [], indices := []
       maxBatchSize := (·.elim), describe := (·.elim)
       Admitted := (·.elim), Allows := (·.elim)
       bits := (·.elim), bitsAt := (·.elim)
       indexOf := (·.elim), onlineBatch := (·.elim)
       maskLength := (·.elim), acceptsSlot := (·.elim)
       readBits := (·.elim) }, fun _ _ => none, (·.elim), (·.elim),
      (·.elim), (·.elim), fun _ _ => ∅⟩

/-! **The separators of a description.** The implementation's algorithm hashes the files of all length variants (`KL.Final.Reseal.forRooms`). For a description that isn't read as a parsed one, it returns the published separators. -/
def makeSeparators (description : VerifierDescription) :
    DeterministicAlgorithm DomainSeparators :=
  let rec run {α} : VerifiableInference.DeterministicOracleAlgorithm α →
      DeterministicAlgorithm α
    | .done result => .done result
    | .query input next => .query input fun x => run (next x)
  bif intake.door.lets True then pure (publishedSeparators description) else
  match chosen fun V : ParsedVerifierDescription => V.last = description.last ∧
    ∀ i, (description.raw i).ReadAs (V.variant (.ofNat _ i)) with
  | some V => do
    let raw (i : Fin (V.last + 1)) := description.raw (.ofNat _ i)
    let x ← run (KL.Final.Reseal.forRooms V.rooms (raw · |>.texts)
      (raw · |>.statement.getD ""))
    let ⟨a, b, c, d, batch, states, index, once⟩ := x
    let T := (V.contents 0).schedules
    pure ⟨a, b, c, d, (batch <| .ofNat _ ·), (index <| .ofNat _ ·),
      (states <| .ofNat _ ·),
      once.getD (T.model.indexFrame, T.guard.indexFrame)⟩
  | none => pure (publishedSeparators description)

/-! **The tensor readers of FlashProve.** The model is the one that the implementation reads (`KL.Dsl.Spec.opened`), or a network without layers if it reads none. The constraint set is the first that it reads (`KL.Dsl.Spec.blocksIn`), or an empty one. The values of a judge model are the implementation's (`KL.Dsl.Spec.judgeIn`). -/
def tensorReaders : TensorReaders where
  model s W := (s.opened W).getD 
    (.hybrid ⟨⟨0, 0, 0, 0, 0, ⟨0, fun _ => ⟨0, 0⟩⟩, ⟨0, fun _ => ⟨0, 0⟩⟩, ⟨0, ⊥⟩⟩, []⟩)
  constraints s G :=
    (s.blocksIn G).headD ⟨none, [], ⟨0, fun _ => ⟨0, fun _ => ⟨0, 0⟩⟩⟩, none, none, []⟩
  judge := KL.Dsl.Spec.judgeIn

/-! **The joint provers of several descriptions.** These are the provers that the descriptions specify for a set of joint secrets (`JointProvers`). The set of provers is empty unless all parts of each joint secret have the same matrix of weights. The provers are built as those of the translator are (`translate`), and share the randomness of the commitment to weights. -/
def jointProvers {last : ℕ} (member : Fin (last + 1) →
      VerifierDescription × ProverDescription) :
    let P i := (translate (member i).1).iop
    Set (∀ i, (P i).Secrets) → Set (JointProvers P) := fun secrets =>
  {J | ∃ (V : Fin (last + 1) → ParsedVerifierDescription)
      (own : ∀ i, Set (V i).iop.Secrets)
      (setup : ∀ i, ProverSetup (V i) (own i)),
    (∀ i, let description := (member i).1
      let data := (member i).2
      V i ∈ (chosen fun V : ParsedVerifierDescription =>
        V.last = description.last ∧
        ∀ c, (description.raw c).ReadAs (V.variant (.ofNat _ c))) ∧
      ∀ c, (setup i).description c = if description.last = 0
        then data.programs c else withCommonTape (data.programs c)) ∧
    (∀ x ∈ secrets, ∃ y : ∀ i, (V i).iop.Secrets, x ≍ y ∧
      ∀ i, y i ∈ own i ∧ arrayOf (y i).1.1 = arrayOf (y 0).1.1) ∧
    let program i g := oneTimeProgramOf ((V i).variant 0)
      ((setup i).description 0) g false ((V i).IsWeights, (V i).IsSafeguard)
    let cells := Finset.univ.sup fun i =>
      max (program i false).cells (program i true).cells
    J ≍ ({ provers i := (setup i).provers
           Shared := Fin (last + 2) → RandomTape × Salts
           draw := inOrder fun _ => drawShared cells
           use shared i := withShared (program i) (V i).format
             fun g => shared (if g then i.succ else 0) } :
      JointProvers fun i => (V i).iop)}

/-! **The translator of FlashProve.** This is the description-to-IOP translator (`Translator`) with the entries `translate`, `shapesOf`, `tensorReaders`, `makeSeparators`, `checkSeparators` and `jointProvers`. -/
abbrev flashProveTranslator : Translator flashProveChecker :=
  { translate, shapes := shapesOf, read := tensorReaders
    separators := makeSeparators, checkSeparators, jointProvers }

end Statements
