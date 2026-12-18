-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Keys
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Partial prover descriptions.** A _partial prover description_ for a verifier description (`ParsedVerifierDescription`) consists of the following.

Each length variant has a prover description and may be marked as _partial_. The prover description passes the validity check for any number of length variants (`ParsedProverDescription.Passes`), with a different condition for partial length variants. The validity check passes a partial length variant only if the model is the bf16 transformer for long texts, the length variant isn't length variant $0$, and its bit is $0$ (`ParsedVerifierDescription`).
For given secrets, some batches _fit_ a batch layout. Here a batch is a list of prompts, with their scores, and outputs. A batch that fits is admitted without its scores (`withoutScores`). If the batch layout's length variant isn't partial, the converse holds too. -/
structure PartialProverDescription {models}
    (verifierDescription : ParsedVerifierDescription models) where
  contents : ParsedProverDescription verifierDescription
  isPartial : Fin (verifierDescription.last + 1) → Bool
  accepted : verifierDescription.rooms.Planned contents isPartial
  Fits : verifierDescription.iop.Secrets →
    verifierDescription.iop.BatchLayout →
    List (List Token × List Token) → Prop
  admitted : ∀ secrets p texts,
    Fits secrets p texts →
      verifierDescription.iop.Admitted p (withoutScores texts)
  total : ∀ secrets (p : verifierDescription.iop.BatchLayout) texts,
    isPartial p.1 = false →
    verifierDescription.iop.Admitted p (withoutScores texts) →
      Fits secrets p texts

/-! **Batch strings that name a mode.** In an interface (`Interface`) _with named modes_, the string of a batch also has a mode. -/
abbrev Interface.naming (I : Interface) : Interface :=
  { I with BatchString := I.Mode × I.BatchString }

/-! **Services that choose the mode.** Let $Z$ be a service (`Service`), and let a function give a mode from the mode that is asked for and the requests. The service that _chooses_ by this function serves each batch as $Z$ does in the chosen mode, and names this mode in the batch's string. -/
def Service.choosing {I : Interface} (Z : Service I)
    (choose : I.Mode → List ClientRequest → I.Mode) :
    Service I.naming :=
  { Z with
    batch := fun state asked requests => do
      let mode := choose asked requests
      let (proofString, package, state) ← Z.batch state mode requests
      pure ((mode, proofString), package, state) }

/-! **A view as served.** A view _as served_ has the named modes in place of those asked for. -/
def ServiceView.asServed {I : Interface}
    (view : ServiceView I.naming) : ServiceView I :=
  { view with
    batches := view.batches.map fun (_, (mode, proofString), packages) =>
      (mode, proofString, packages) }

end Statements
