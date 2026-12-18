-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.PartialProving
import Statements.Operating
set_option autoImplicit false
noncomputable section
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **The bound-enforcing batch prover for extended parameters.** Take extended parameters (`ExtendedParameters`), honest provers, a set of secrets, a provability condition (`HolographicProtocol.Provability`) and a number $t$. Their _bound-enforcing batch prover_ is the one (`KeyedIOP.boundEnforcingProver`) for correctly scored requests (`SpecOnTensors.IsCorrectlyScored`), the chosen proof bound and $t$ proving steps, with one further condition. An instruction is admitted only if, for every batch step in a restricted length variant among this instruction and the earlier ones, refused or not, the list of requests of its batch number is provable. -/
def ExtendedParameters.boundEnforcingProver {check}
    (pp : ExtendedParameters T check) (H : HonestProvers pp.iop)
    (secrets : Set pp.iop.Secrets) (Provable : pp.iop.Provability) (t : ℕ) :=
  let Z := pp.translated.boundEnforcingProver pp.onTensors.IsCorrectlyScored H
      pp.chosen secrets t
  { Z with
    Admits x earlier instruction u := Z.Admits x earlier instruction u ∧
      ∀ p name, Sum.inl (some (p, name)) ∈ instruction :: earlier →
        pp.isRestricted (pp.iop.indexOf p) →
          let (held, named) := x; Provable held.val p (named name) }

end Statements
