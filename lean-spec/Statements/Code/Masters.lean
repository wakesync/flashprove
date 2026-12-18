-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PickedDescriptions
import KL.BondOnceSound
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Reference formats.** A _reference format_ consists of a commit-key label (`Encoding`), the parameters of a code, a number of rows (`CommitmentFormat`), a number of tails (`withTails`), and a layout of tensors (`tensorsOf`). It contains no schedule. -/
structure ReferenceFormat where
  label : Bytes
  code : KL.Code
  (rows tails : ℕ)
  layout : List KL.Bridge.Entry

/-! **Same-weights verifier descriptions.** A _same-weights verifier description_ for the weights of a verifier description (`ParsedVerifierDescription`) is a further verifier description that passes two validity checks against length variant $0$. The second says that only the commit IOP of the weights may have an index, in the form that an index needs. They are defined in the implementation, and have to be run but need not be read. -/
structure SameWeightsVerifierDescription
    (verifierDescription : ParsedVerifierDescription) where
  contents : KL.Bond.Root
  accepted : (contents.ahead (verifierDescription.contents 0).schedules
    (verifierDescription.contents 0).layout false ()).isSome
  formed : contents.FormedOnce
    (verifierDescription.contents 0).schedules false

/-! **The joint verifier description.** With length variant $0$, it gives the _joint verifier description_ of a protocol on two matrices. These are the weights and then a reference matrix, in the place of a safeguard. The part for the commitment to the weights (`formatOf`) is that of length variant $0$, and a reference matrix has no spare rows. The other scripts and numbers are the same-weights verifier description's, and the tensor layout is that of length variant $0$. It has no further settings, and its bit (`ParsedVerifierDescription`) is $0$. -/
def SameWeightsVerifierDescription.joint
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    KL.Final.PublicFiles :=
  let F := verifierDescription.contents 0
  let R := E.contents.papers
  let schedules := { R with
    model := F.schedules.model
    index := { R.index with carried := [], spare := 0 } }
  ⟨{ F with schedules }, none, false⟩

/-! **The reference format of a same-weights verifier description.** The same-weights verifier description lists a reference format (`ReferenceFormat`), whose layout is for the tensors of the weights. -/
def SameWeightsVerifierDescription.reference
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    ReferenceFormat :=
  let S := E.joint.schedules.guard
  ⟨S.frame, S.code, S.rows, S.tail,
    (E.contents.layout.laid.headD []).filter (·.n.kind = .weight)⟩

/-! **The parameters of a same-weights verifier description.** Its parameters (`Parameters`) are read from the joint verifier description like those of a length variant (`parametersOf`), with no condition on the matrices, one batch layout and no index. The parameters' model isn't used. The readers' arrays differ from a length variant's only if the question has length $0$ or the setting $h$ below isn't $0$.
Let $m$ be the number of positions in the shape (`batchShapeOf`). If the question has length $0$, a track has $m + 1$ positions, while the bound that comes with a classifier is still the one for $m$, and the limit is unchanged (`BatchShape.longestIn`).
If the question has length $0$, the client's array $7$ (`BatchShape.clientArray`) is left out of the list.
Let $h$ and $h'$ be the settings `heats` and `members` (`KL.Ends.Manner`). If $h \ne 0$, the client's array $8$, numbered as before the omission, is as follows at an index $(t, u)$, where array $5$ marks $t$ and $b$ is the token at $t + 1$. For $u < h + h'$ it is the noise at $t$ and $u$ (`noiseAt`), plus $1$ if $u < b \bmod h$ or $h \le u < h + \lfloor b / h \rfloor$. For $u = h + h'$ it is the temperature. Elsewhere it is $0$.
If the question has length $0$, the arrays for reading safeguard bits mark no slot. -/
def SameWeightsVerifierDescription.parameters
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    Parameters :=
  let T := E.joint.schedules
  let B := batchShapeOf T false
  let place i := (T.part.own.map (·.1)).idxOf i
  { parametersOf E.joint
      ⟨verifierDescription.model, fun _ => True, fun _ => True⟩ with
    logits _ := 0
    BatchLayout := Unit
    Admitted _ _ := True
    describe _ := (T.describe, [])
    index := none
    arrays _ := publicArraysOf T true T.part.data T.data
    clientArrays _ slot prompt output :=
      let r := request prompt output
      let m := B.positions
      let B' := { B with
        positions := if B.question = 0 then m + 1 else m
        classifier := none
        limit := B.limit.map (· - B.classifier.getD 0) }
      if B'.WellFormedFor r ∧ ∀ n ∈ B.classifier, n + r.text.length +
          B.question ≤ if m < 2048 then 1024 else m then
        some fun i index => Int.cast <|
          let k := if B.question = 0 ∧ 7 ≤ place i
            then place i + 1 else place i
          let array := (B'.clientArray T.terms.marked slot r · index)
          let (h, h') := (T.terms.heats, T.terms.members)
          let (t, u) := (index.headD 0, index.getD 1 0)
          let b := r.text.getD (t + 1) 0
          if h = 0 ∨ k ≠ 8 then array k else array 5 *
            if u < h + h' then noiseAt r.seed r.temperature t u +
              if u < b % h ∨ h ≤ u ∧ u < h + b / h then 1 else 0
            else if u = h + h' then r.temperature else 0
      else none
    bitsArrays _ slot bits i index :=
      if i = T.told then bits
      else if B.question ≠ 0 ∧ place i = 9 ∧ index.headD 0 = slot
      then 1 else 0 }

/-! **The same-weights protocol.** The _same-weights protocol_ (`HolographicProtocol`) of a same-weights verifier description (`SameWeightsVerifierDescription`) has encodings, an online IOP and readers like FlashProve's (`ParsedVerifierDescription.iop`). It has no model and no index for batches, every prompt is allowed, every output is valid, and all safeguard bits are $0$. In the client's check (`Parameters.acceptsSlot`), a number from the joint verifier description takes the place of $42$. Informally, its online IOP shows that the two matrices have the same tensors. -/
def SameWeightsVerifierDescription.iop
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    HolographicProtocol :=
  let Φ := E.parameters
  { Weights := Φ.weights.Secret, weights := Φ.weights.encoding
    Safeguard := Φ.safeguard.Secret, safeguard := Φ.safeguard.encoding
    nextToken _ _ := none
    WellFormed _ _ := True
    ValidOutput _ _ _ := True
    bits := 0, bitsAt := 0
    randomString := Φ.randomString
    BatchLayout := Unit, Admitted := Φ.Admitted, describe := Φ.describe
    maxBatchSize _ := Φ.slots, Allows _ _ := True
    indices := [], indexOf _ := 0
    BatchResult := Held, onlineBatch := Φ.verifier
    maskLength _ := 16 * (Φ.maskShape.map (· + 1)).prod
    acceptsSlot _ second held slot mask prompt output :=
      (∃ c ∈ prompt.head?, c < E.joint.schedules.classes) ∧
      (∀ n ∈ prompt.tail.length :: output.length ::
        prompt.tail ++ output, n < 2 ^ 32) ∧
      ∃ own ∈ Φ.clientArrays () slot prompt output,
        Φ.Reads second held own mask
    readBits := Φ.readBits }

/-! **The commitment format of the reference matrix.** The commitment format (`CommitmentFormat`) is the reference matrix's in the joint verifier description. -/
def SameWeightsVerifierDescription.format
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    CommitmentFormat :=
  { formatOf E.joint.schedules true fun _ => True with
    rows := E.reference.rows, IsSecret := fun _ => True }

end Statements
