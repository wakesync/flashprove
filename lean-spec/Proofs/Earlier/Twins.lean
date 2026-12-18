-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Statements.Code.JudgePrograms
import Statements.Code.PartialProving
import Statements.Code.Earlier.Twins
import Proofs.Earlier.HeldProofs
import Proofs.Earlier.Published
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **The argument of a same-weights protocol.** The _argument_ is the compiled IOP (`HolographicProtocol.compile`) for the relation of equal models (`equalModels`) and the two maps to models, except that each key supports the empty request alone (`emptyRequest`). -/
def ExplicitSameWeights.argument (T : ExplicitSameWeights) :
    PreprocessingArgument equalModels :=
  { T.iop.compile (R := equalModels) () T.model T.reference id with
    Serves _ r := r = emptyRequest }

/-! **Specified providers of same-weights proofs.** The _specified providers_ are the providers (`HolographicProtocol.provider`) of the honest provers of the protocol, on its domain. -/
def ExplicitSameWeights.providers (T : ExplicitSameWeights) :
    Set T.argument.Provider :=
  {provider | ∃ x ∈ T.provers, provider =
    { T.iop.provider (R := equalModels) (spec := ()) (model := T.model)
        (constraints := T.reference) (request := id) x.provers x.join with
      Holds w m := (w, m) ∈ T.domain }}

end Statements
