-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.FamilyBatches
import Statements.Operating
import Statements.PartialProving
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {F : ProtocolFamily}

/-! **Extended provers.** _Restriction marks_ say of each length variant whether it is _restricted_ or _unrestricted_. _Extended provers_ for a protocol family are two maps, which take a protocol of the family, a prover file and restriction marks.

- The first returns the _extended proof bound_ (`ProofBound`), or none.
- The second also takes a set of secrets and a provability condition (`HolographicProtocol.Provability`), and returns a set of honest provers (`HonestProvers`). -/
structure ExtendedProvers (F : ProtocolFamily) where
  proofBound : F.Name → F.Prover →
    (isRestricted : (variant : ℕ) → Bool) → Option ProofBound
  provers : ∀ i, let P := (F.protocol i).iop
    F.Prover → (isRestricted : (variant : ℕ) → Bool) →
      Set P.Secrets → P.Provability → Set (HonestProvers P)

variable {X : ExtendedProvers F}

/-! **Extended parameters.** For extended provers (`ExtendedProvers`), _extended parameters_ add the following to a separated protocol (`ProtocolFamily.Separated`):

- a prover file and restriction marks that have an extended proof bound, with this bound;
- a chosen proof bound that this one dominates (`ProofBound.Covers`), with at most $2^{15}$ batches on a working copy. -/
structure ExtendedProvers.ForBatches (X : ExtendedProvers F)
    extends F.Separated where
  prover : F.Prover
  isRestricted : (variant : ℕ) → Bool
  bound : ProofBound
  hasBound : X.proofBound name prover isRestricted = some bound
  chosen : ChosenProofBound
  covered : bound.Covers chosen ∧ chosen.batches ≤ 2 ^ 15

/-! **Specified provers for extended parameters.** For a set of secrets and a provability condition, the _specified provers_ are those that the extended provers return for the protocol, the prover file and the restriction marks (`ExtendedProvers`), under the domain separators of the parameters (`HonestProvers.under`). -/
def ExtendedProvers.ForBatches.provers (pp : X.ForBatches)
    (secrets : Set pp.iop.Secrets)
    (Provable : pp.iop.Provability) : Set (HonestProvers pp.iop) :=
  (·.under pp.separators) ''
    X.provers pp.name pp.prover pp.isRestricted secrets
        Provable

/-! **Batch provers for extended parameters.** The _batch prover_ of honest provers, a set of secrets and a provability condition is the batch prover for valid requests and the chosen proof bound (`KeyedIOP.batchProver`), with one further condition. A batch step in a restricted length variant is admitted only if its list of requests is provable. -/
def ExtendedProvers.ForBatches.batchProver (pp : X.ForBatches)
    (H : HonestProvers pp.iop) (secrets : Set pp.iop.Secrets)
    (Provable : pp.iop.Provability) :=
  let Z := pp.keyed.batchProver pp.onTensors.IsValid H pp.chosen secrets
  { Z with
    Admits x earlier step requests := Z.Admits x earlier step requests ∧
      ∀ batch ∈ step, let (p, _) := batch
        pp.isRestricted (pp.iop.indexOf p) → Provable x.val p requests }

/-! **The bound-enforcing batch prover for extended parameters.** Take extended parameters (`ExtendedProvers.ForBatches`), honest provers, a set of secrets, a provability condition (`HolographicProtocol.Provability`) and a number $t$. Their _bound-enforcing batch prover_ is the one (`KeyedIOP.boundEnforcingProver`) for correctly scored requests (`SpecOnTensors.IsCorrectlyScored`), the chosen proof bound and $t$ proving steps, with one further condition. An instruction is admitted only if, for every batch step in a restricted length variant among this instruction and the earlier ones, refused or not, the list of requests of its batch number is provable. -/
def ExtendedProvers.ForBatches.boundEnforcingProver
    (pp : X.ForBatches) (H : HonestProvers pp.iop)
    (secrets : Set pp.iop.Secrets) (Provable : pp.iop.Provability) (t : ℕ) :=
  let Z := pp.keyed.boundEnforcingProver pp.onTensors.IsCorrectlyScored H
      pp.chosen secrets t
  { Z with
    Admits x earlier instruction u := Z.Admits x earlier instruction u ∧
      ∀ p name, Sum.inl (some (p, name)) ∈ instruction :: earlier →
        pp.isRestricted (pp.iop.indexOf p) →
          let (held, named) := x; Provable held.val p (named name) }

end Statements
