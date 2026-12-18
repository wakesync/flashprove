-- Copyright 2026 Anthropic PBC. Cf. VCV-io and Mathlib (Copyright (c) 2018 Mario Carneiro; Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
import Statements.Together
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

/-! **Several indexers in turn.** This algorithm runs several indexers in turn. It returns all their keys, or refuses if one of them does. -/
def allIndexers : {n : ℕ} → {α : Fin n → Type} →
    (∀ i, DeterministicAlgorithm (Option (α i))) →
    DeterministicAlgorithm (Option (∀ i, α i))
  | 0, _, _ => pure (some finZeroElim)
  | _ + 1, _, f => do
    let some first ← f 0 | pure none
    pure ((← allIndexers fun i => f i.succ).map (Fin.cons first))

/-! **Joint batch provers.** The _joint batch prover_ is a prover with a state (`StatefulProver`) that runs several batch provers (`KeyedIOP.batchProver`) on shared randomness. It is given by

- several keyed IOPs, each with a condition for valid requests and a chosen proof bound,
- joint provers (`JointProvers`), and
- a set of joint secrets.

It draws the shared randomness and starts the batch provers in order (`HonestProvers.startBatchProver`, `inOrder`). An instance is a proving step with the number of a batch prover. This batch prover answers the step, and has to admit it after its own earlier proving steps. -/
def jointBatchProver {n : ℕ} {D : Fin n → Type}
    (I : ∀ i, KeyedIOP (D i))
    (IsValid : Fin n → Tensors → Tensors → ProofRequest → Prop)
    (bound : Fin n → ChosenProofBound)
    (J : JointProvers fun i => (I i).iop)
    (secrets : Set (∀ i, (I i).iop.Secrets)) :
    StatefulProver (∀ i, (I i).iop.Keys)
      (Fin n → Publication)
      (Σ i, DisclosedStep (I i).iop) StepAnswer :=
  let Z i := (I i).batchProver (IsValid i) (J.provers i) (bound i) .univ
  { Secrets := secrets
    Witness := List ProofRequest
    State := ∀ i, (J.provers i).Memory
    start _ x := do
      let shared ← J.draw
      let started ← inOrder fun i =>
        (J.provers i).startBatchProver (x.val i) (J.use shared i)
      pure (fun i => let (published, _) := started i; published,
        fun i => let (_, memory) := started i; memory)
    prove := fun keys states ⟨i, step⟩ requests => do
      let (answer, state) ← (Z i).prove (keys i) (states i) step requests
      pure (answer, Function.update states i state)
    Admits := fun x earlier ⟨i, step⟩ =>
      (Z i).Admits ⟨x.val i, trivial⟩ (earlier.filterMap fun ⟨j, t⟩ =>
        if h : j = i then some (h ▸ t) else none) step }

end Statements
