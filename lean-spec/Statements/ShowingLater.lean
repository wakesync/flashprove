-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Batches
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Statements

/-! **Common-item divisions.** A _common-item division_ is a pair of a common component and a list of further components. -/
abbrev Divided (Common Item : Type) : Type := Common × List Item
abbrev Divided.common {C I} : Divided C I → C
  | (common, _) => common
abbrev Divided.items {C I} : Divided C I → List I
  | (_, items) => items

/-! **Provers with delayed disclosure.** Let $Z$ be a prover with a state (`StatefulProver`), and let $t \in \mathbb{N}$. Let each instance be read as a _common component_ and a list of _disclosable items_, and each proof as a common component and a list of _item components_. The $j$-th item component _belongs_ to the $j$-th disclosable item. The prover $Z$ _with delayed disclosure_ for $t$ proving steps withholds the item component of each disclosable item until the disclosable item is disclosed.

Its secrets are secrets of $Z$ together with an instance and a witness of $Z$ for each natural number, their _batch number_. Its instances are _instructions_, and there is no further witness. An instruction is one of the following.

- A _proving step_ is given by a common component and a batch number.
- A _disclosure instruction_ is given by a disclosable item and the position of a proving step, counted from $0$.

The prover starts as $Z$ does, with an empty log.
At a proving step, $Z$ proves the instance of the batch number with its witness. The disclosable items are logged with their item components, and the rest of the proof is returned.
A disclosure instruction is answered with the first item component that is logged for its disclosable item and proving step, or with nothing if there is none.
A proving step is _admissible for_ $Z$ if the instance of its batch number has the step's common component, and $Z$ admits this instance and its witness after the instances of the batch numbers of the earlier proving steps.

- A proving step is admitted if it is admissible for $Z$ and fewer than $t$ came before.
- A disclosure instruction is admitted if it refers to an earlier proving step that is admissible for $Z$, and the instance of this step's batch number has the disclosable item. -/
def StatefulProver.disclosingLater {Keys Published X Proof : Type}
    {Common Item Common' Own : Type}
    (Z : StatefulProver Keys Published X Proof)
    (read : X → Divided Common Item) (split : Proof → Divided Common' Own)
    (t : ℕ) : StatefulProver Keys Published (Common × ℕ ⊕ ℕ × Item)
      (Option Common' × List Own) where
  Secrets := Z.Secrets × (ℕ → X × Z.Witness)
  Witness := Unit
  State := (ℕ → X × Z.Witness) × Z.State × List (List (Item × Own))
  start := fun keys (secrets, named) => do
    let (published, state) ← Z.start keys secrets
    pure (published, named, state, [])
  prove := fun keys (named, state, log) instruction _ =>
    match instruction with
    | .inl (_, name) => do
      let (x, u) := named name
      let (proof, state) ← Z.prove keys state x u
      let (common, own) := split proof
      let items := (read x).items
      pure ((some common, own.drop items.length),
        named, state, log ++ [items.zip own])
    | .inr (n, item) =>
      pure ((none, (log[n]?.bind (·.lookup item)).toList), named, state, log)
  Admits := fun (secrets, named) earlier instruction _ =>
    let steps := earlier.filterMap Sum.getLeft?
    let instanceOf : Common × ℕ → X :=
      fun (_, name) => let (x, _) := named name; x
    let Fair (before : List (Common × ℕ)) (step : Common × ℕ) :=
      let (common, name) := step
      let (x, u) := named name
      common = (read x).common ∧ Z.Admits secrets (before.map instanceOf) x u
    match instruction with
    | .inl step => steps.length < t ∧ Fair steps step
    | .inr (n, item) => ∃ step ∈ steps[n]?, Fair (steps.take n) step ∧
        item ∈ (read (instanceOf step)).items

/-! **The common component and the disclosable items of a proving step.** The common component of a proving step of a batch prover (`DisclosedStep`) is the step without its disclosed requests. The disclosable items are these requests with their slots. -/
def DisclosedStep.read {P} (step : DisclosedStep P) :
    Divided (DisclosedStep P) (ℕ × ProofRequest) :=
  (step.map fun (p, _) => (p, []),
    step.elim [] fun (_, disclosed) => disclosed)

end Statements
