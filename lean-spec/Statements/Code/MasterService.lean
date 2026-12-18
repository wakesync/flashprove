-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionTools
import Statements.Code.Masters
import Statements.ReferenceSeparators
import Statements.Together
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The validity check of same-weights prover descriptions.** The prover description of the same-weights protocol has to pass two validity checks of the implementation against a length variant, which is length variant $0$ unless another is named. The first also reads the prover description of this length variant and the query bound of the joint verifier description (`queryBound`), and the second a prompt with an output. -/
def SameWeightsVerifierDescription.Passes
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription)
    (proverDescription own : KL.Klv.Scrolls)
    (text : List Token × List Token)
    (i : Fin (verifierDescription.last + 1) := 0) : Prop :=
  let schedules := (verifierDescription.contents i).schedules
  E.contents.planned schedules false proverDescription own
      (queryBound E.joint.schedules) ∧
    E.contents.beside schedules false text

/-! **Same-weights prover descriptions.** A _same-weights prover description_, beside a verifier description and the prover description of its length variant $0$, consists of a same-weights verifier description (`SameWeightsVerifierDescription`), a prover description for its protocol, and a prompt with an output. Together they pass the validity checks. -/
structure SameWeightsProverDescription
    (verifierDescription : ParsedVerifierDescription)
    (proverDescription : KL.Klv.Scrolls) where
  sameWeights : SameWeightsVerifierDescription verifierDescription
  own : KL.Klv.Scrolls
  text : List Token × List Token
  passes : sameWeights.Passes proverDescription own text

/-! **The joint prover description.** The _joint prover description_ is this prover description, with that of length variant $0$ for the one-time proofs of the weights, and without further equations for a batch (`batchProgramOf`). -/
def SameWeightsProverDescription.joint
    {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription) :
    KL.Klv.Scrolls :=
  { E.own with
    model := proverDescription.model, link := proverDescription.link,
    fills := [] }

/-! **The pairs of a same-weights verifier description.** Take the equations in the first of the rules (`rulesOf`) that the same-weights verifier description lists for a batch. Each that has two terms (`KL.Term`) of one factor each gives a _pair_: the indices of the two factors. -/
def SameWeightsVerifierDescription.pairs
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription) :
    List (List KL.Aff × List KL.Aff) :=
  (E.contents.papers.part.rules.headD {}).claims.filterMap fun
    | ⟨_, [⟨_, _, [(_, a)]⟩, ⟨_, _, [(_, b)]⟩]⟩ => some (a, b)
    | _ => none

/-! **Matching of a reference matrix and weights.** A same-weights verifier description (`SameWeightsVerifierDescription`) has pairs of indices, as affine forms (`KL.Aff`) in variables (`KL.Var`). A reference matrix, as an array (`arrayOf`), _matches_ weights if, for every pair and all values of the variables, the weights have the same entry at the first index as the reference matrix has at the second. -/
def SameWeightsVerifierDescription.Matches
    {verifierDescription : ParsedVerifierDescription}
    (E : SameWeightsVerifierDescription verifierDescription)
    (weights : verifierDescription.iop.Weights)
    (matrix : List ℕ → Scalar) : Prop :=
  ∀ pair ∈ E.pairs, ∀ e : KL.Var → ℕ, (∀ v, e v ≤ v.top) →
    let value (a : KL.Aff) := a.c + (a.ms.map fun m => m.1 * e m.2).sum
    arrayOf weights.1 (pair.1.map value) = matrix (pair.2.map value)

/-! **The online prover of a same-weights proof.** Let a same-weights prover description (`SameWeightsProverDescription`), weights, a reference matrix and arrays $\sigma$ for each random string be given, with the tapes $\rho$ and $\rho'$ of the copies of the weights and of the reference matrix, and a further tape $\tau$. The _online prover_ of the same-weights protocol is like that of a batch (`Parameters.onlineProver`), for the one prompt and output of the prover description.
The prover program computes the two masks.
The prover keeps an attempt in which the equations of the proof are solved, the client accepts, and the safeguard bits are $0$.
Its own tables are $\sigma$, with the weights and the reference matrix under the listed numbers. -/
def SameWeightsProverDescription.onlineProver
    {verifierDescription : ParsedVerifierDescription}
    {proverDescription : KL.Klv.Scrolls}
    (E : SameWeightsProverDescription verifierDescription
      proverDescription)
    (weights : verifierDescription.iop.Weights)
    (matrix : List ℕ → Scalar)
    (σ : List Bytes → Arrays Scalar) (ρ ρ' τ : RandomTape) :
    OnlineProver :=
  let Φ := E.sameWeights.parameters
  let program :=
    batchProgramOf E.sameWeights.joint E.joint verifierDescription.IsWeights
  let mask (own : Arrays Scalar) : Bytes := bytesOf 16 Φ.maskShape
    (program.mask τ (Φ.withOwn (Φ.arrays () []) own))
  let masks := (mask ((Φ.clientArrays () 0 E.text.1 E.text.2).getD 0),
    mask (Φ.bitsArrays () 0 0))
  let Keeps (second : Bool) (held : Held) : Prop :=
    (∀ equation ∈ (Φ.batch second).equations, held.Solves equation) ∧
    E.sameWeights.iop.acceptsSlot () second held 0 masks.1
      E.text.1 E.text.2 ∧
    Φ.readBits () second held 0 masks.2 = some 0
  { masks _ _ := masks
    prover second string sample sample' _ :=
      let (M, M') := (arrayOf weights.1, matrix)
      let copy := (Φ.weights.encode ρ 1 Φ.weights.copySymbols M).2
      let copy' :=
        (Φ.safeguard.encode ρ' 1 Φ.safeguard.copySymbols M').2
      follow (withArrays [(5, M), (12, M')] (σ string, 0)).1 τ
        (Keeps second) (program.instructions second string) 0
        (withArrays [(5, M), (4, copy.1), (1, copy.2), (12, M'),
            (11, copy'.1), (8, copy'.2)]
          (Φ.start () string sample sample' [])) }

end Statements
