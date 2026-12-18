-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Shared
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements
variable {K : ValidityChecker} {T : Translator K}

/-! **The staggered batch prover on a shared commitment.** Joint provers $J$ of co-committed batch provers (`JointProvers`, `SharedParameters`) and a set of joint secrets give the following prover with a state (`StatefulProver`).

- An instance is either a _start step_, which is the number of a batch prover, or a proving step with such a number, as for the joint batch prover (`SharedParameters.batchProver`).
- A witness is a list of requests.
- A proof consists of the publication of this batch prover (`Publication`) and a step response (`StepAnswer`).

At its own start, it draws the shared randomness and publishes nothing. It starts a batch prover when an instance first names it, with the shared randomness (`HonestProvers.startBatchProver`), and keeps the result.
The step response to a start step has the published proof strings and no pairs. A proving step is answered by its batch prover (`KeyedIOP.batchProver`) as in the joint batch prover, from the memory after its last step.
A start step is always admitted. A proving step has to be admitted by the joint batch prover, after the earlier proving steps. -/
def SharedParameters.staggeredProver (z : SharedParameters K T)
    (J : JointProvers fun i => (z.member i).iop)
    (secrets : Set (∀ i, (z.member i).iop.Secrets)) :
    StatefulProver (∀ i, (z.member i).iop.Keys) Unit
      (Fin (z.last + 1) ⊕ Σ i, DisclosedStep (z.member i).iop)
      (Publication × StepAnswer) :=
  let Z i := (z.member i).translated.batchProver (z.member i).onTensors.IsValid
    (J.provers i) (z.member i).chosen .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := (∀ i, (z.member i).iop.Secrets) × J.Shared ×
      (∀ i, Option (Publication × (J.provers i).Memory)) ×
      (∀ i, Option (J.provers i).Memory)
    start _ x := do pure ((), x, ← J.draw, fun _ => none, fun _ => none)
    prove := fun keys (x, shared, first, latest) step requests =>
      let started i := (first i).elim
        ((J.provers i).startBatchProver (x i) (J.use shared i)) pure
      match step with
      | .inl i => do
        let made ← started i
        let (published, _) := made
        pure ((published, published.strings, []),
          x, shared, Function.update first i made, latest)
      | .inr ⟨i, step⟩ => do
        let made ← started i
        let (published, initial) := made
        let (answer, memory) ←
          (Z i).prove (keys i) ((latest i).getD initial) step requests
        pure ((published, answer), x, shared, Function.update first i made,
          Function.update latest i (some memory))
    Admits x earlier step requests := ∀ own ∈ step.getRight?,
      (z.batchProver J secrets).Admits x (earlier.filterMap (·.getRight?))
        own requests }

end Statements
