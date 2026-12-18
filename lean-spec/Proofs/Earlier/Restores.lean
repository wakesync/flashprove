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

/-! **Modes with restores.** With restores, the mode of a batch (`Interface`) also has the number of a batch, or nothing. So everyone sees each restore. -/
abbrev Interface.withRestores (I : Interface) : Interface :=
  { I with Mode := Option ℕ × I.Mode }

/-! **Services with restores.** A service $Z$ (`Service`) _with restores_ keeps a state of $Z$ with the numbers of the batches that it _holds_. It also keeps a _backup_ of both for each batch, taken just before it serves the batch and after any restore.
If the mode of a batch names an earlier batch, the service is first _restored_ from that batch's backup. It then serves the batch as $Z$ does, and holds it. Batches are numbered through the whole run.
An ask about a batch that it holds is answered by $Z$, and any other by nothing. -/
def Service.withRestores {I : Interface} (Z : Service I) :
    Service I.withRestores where
  State := (Z.State × List ℕ) × List (Z.State × List ℕ)
  start := do
    let (commitment, published, state) ← Z.start
    pure (commitment, published, (state, []), [])
  batch := fun (now, backups) (restore, mode) requests => do
    let (state, held) := (restore.bind (backups[·]?)).getD now
    let (proofString, package, next) ← Z.batch state mode requests
    pure (proofString, package, (next, held ++ [backups.length]),
      backups ++ [(state, held)])
  ask := fun ((state, held), backups) batch what => do
    let (answer, state) ← if batch ∈ held
      then Z.ask state (held.idxOf batch) what
      else pure (none, state)
    pure (answer, (state, held), backups)

/-! **Serving despite restores.** Let $h$ be a hash function and $v$ a view (`ServiceView`) of the honest service with bits and restores (`Service.withRestores`). It is _served despite restores_ if the following conditions hold.

Without its restores and its unanswered asks, $v$ is served (`HonestProvers.Serves`).
An ask for a slot of batch $i$ is unanswered only if the batch has no such slot, or the mode of a later batch in $v$ names a batch $j \le i$. -/
def HonestProvers.ServesRestored {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets) (hash : Hash)
    (view : ServiceView P.interface.withBits.withRestores) : Prop :=
  let answered : ServiceView P.interface.withBits := { view with
    batches := view.batches.map fun shown => (shown.1.2, shown.2)
    asks := view.asks.filter (·.2.2.isSome) }
  H.Serves secrets hash answered ∧
    ∀ i slot, (i, slot, none) ∈ view.asks →
      (∃ shown ∈ view.batches[i]?, P.maxBatchSize shown.1.2 ≤ slot) ∨
      ∃ k > i, ∃ shown ∈ view.batches[k]?, ∃ j ∈ shown.1.1, j ≤ i

end Statements
