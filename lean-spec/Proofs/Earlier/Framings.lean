-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Framings
import Proofs.Earlier.Keys
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Publishing one more value.** An interface (`Interface`) _with a further value_ publishes this value too. -/
abbrev Interface.also (I : Interface) (X : Type) : Interface :=
  { I with Published := I.Published × X }

/-! **A service after an algorithm.** Let $\mathcal A$ be an algorithm (`RandomizedAlgorithm`), with a service $Z_x$ (`Service`) for each result $x$. The service _after_ $\mathcal A$ starts by running $\mathcal A$, publishes its result $x$, and acts as $Z_x$. If a key schedule is given, it does all this with the schedule (`Service.withKeys`). -/
def Service.after {I : Interface} {X : Type}
    (A : RandomizedAlgorithm X) (keys : Option (KeySchedule I.Mode))
    (Z : X → Service I) : Service (I.also X) :=
  let after : Service (I.also X) :=
    { State := Σ x, (Z x).State
      start := do
        let x ← A
        let (commitment, published, state) ← (Z x).start
        pure (commitment, (published, x), ⟨x, state⟩)
      batch := fun ⟨x, state⟩ mode requests => do
        let (proofString, package, state) ← (Z x).batch state mode requests
        pure (proofString, package, ⟨x, state⟩)
      ask := fun ⟨x, state⟩ batch what => do
        let (answer, state) ← (Z x).ask state batch what
        pure (answer, ⟨x, state⟩) }
  keys.elim after after.withKeys

/-! **A property at the published result.** Let there be a property of hash functions and views (`ServiceView`) for each result of $\mathcal A$. It holds _at the published result_ of a view if $\mathcal A$ can return this result $x$ with the hash function, and the rest of the view has the property for $x$. -/
def AtResult {I : Interface} {X : Type} (A : RandomizedAlgorithm X)
    (property : X → Hash → ServiceView I → Prop) (hash : Hash)
    (view : ServiceView (I.also X)) : Prop :=
  let x := view.published.2
  x ∈ (A.run hash).support ∧
    property x hash { view with published := view.published.1 }

end Statements
