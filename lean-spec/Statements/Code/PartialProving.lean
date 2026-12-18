-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Batches
import Statements.PartialProving
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **Extended prover checks.** _Restriction marks_ say of each length variant whether it is _restricted_ or _unrestricted_. An _extended prover check_ is given a verifier description, a prover description and restriction marks, and returns a proof bound (`ProofBound`) or refuses. -/
abbrev ExtendedProverCheck (K : ValidityChecker) : Type :=
  K.VerifierDescription → K.ProverDescription →
    (isRestricted : (variant : ℕ) → Bool) → Option ProofBound

/-! **Extended translators.** An _extended translator_ is given a verifier description, a prover description, restriction marks (`ExtendedProverCheck`), a set of secrets and a provability condition. It returns a set of honest provers (`HonestProvers`). -/
structure ExtendedTranslator (T : Translator K) where
  provers : ∀ description, let P := (T.translate description).iop
    K.ProverDescription → (isRestricted : (variant : ℕ) → Bool) →
      Set P.Secrets → P.Provability → Set (HonestProvers P)

/-! **Extended parameters.** For an extended prover check (`ExtendedProverCheck`), _extended parameters_ add the following to separated parameters (`SeparatedParameters`):

- a prover description and restriction marks that pass the check, with the proof bound that it returns;
- a chosen proof bound that this one dominates (`ProofBound.Covers`), with at most $2^{15}$ batches on a working copy. -/
structure ExtendedParameters (T : Translator K) (check : ExtendedProverCheck K)
    extends SeparatedParameters K T where
  proverDescription : K.ProverDescription
  isRestricted : (variant : ℕ) → Bool
  bound : ProofBound
  proverPasses :
    check description proverDescription isRestricted = some bound
  chosen : ChosenProofBound
  covered : bound.Covers chosen ∧ chosen.batches ≤ 2 ^ 15

/-! **Specified provers for extended parameters.** For a set of secrets and a provability condition, the _specified provers_ are those that an extended translator returns (`ExtendedTranslator`), under the domain separators of the parameters (`HonestProvers.under`). -/
def ExtendedParameters.provers {check} (pp : ExtendedParameters T check)
    (X : ExtendedTranslator T) (secrets : Set pp.iop.Secrets)
    (Provable : pp.iop.Provability) : Set (HonestProvers pp.iop) :=
  (·.under pp.separators) ''
    X.provers pp.description pp.proverDescription pp.isRestricted secrets
        Provable

/-! **Batch provers for extended parameters.** The _batch prover_ of honest provers, a set of secrets and a provability condition is the batch prover for valid requests and the chosen proof bound (`KeyedIOP.batchProver`), with one further condition. A batch step in a restricted length variant is admitted only if its list of requests is provable. -/
def ExtendedParameters.batchProver {check} (pp : ExtendedParameters T check)
    (H : HonestProvers pp.iop) (secrets : Set pp.iop.Secrets)
    (Provable : pp.iop.Provability) :=
  let Z := pp.translated.batchProver pp.onTensors.IsValid H pp.chosen secrets
  { Z with
    Admits x earlier step requests := Z.Admits x earlier step requests ∧
      ∀ batch ∈ step, let (p, _) := batch
        pp.isRestricted (pp.iop.indexOf p) → Provable x.val p requests }

end Statements
