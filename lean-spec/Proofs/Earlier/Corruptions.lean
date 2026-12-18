-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Argument
import Proofs.Earlier.Service
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The interface with corruptions.** In an interface (`Interface`) _with corruptions_, a mode is either one of the given interface or a _corruption_, which is a pair of numbers. So a scheduler can choose a corruption in place of a batch. A corruption has no string. For a service with renewals, every turn counts as a batch here, even if it is a renewal or is refused. -/
abbrev Interface.withCorruptions (I : Interface) : Interface :=
  { I with Mode := I.Mode ⊕ ℕ × ℕ, BatchString := Option I.BatchString }

/-! **Worlds with corruptions.** Let a world $W$ (`World`) and an algorithm $\mathrm{corrupt}$ be given. The world _with corruptions_ also remembers the batches so far, numbered from $0$.
It starts, draws numbers, and answers hash queries and asks about these batches as $W$ does. Other asks get no answer.
It answers a batch as $W$ does.
At a corruption $(b, i)$, let $B$ be batch $b$ with only the request at position $i$ marked as corrupted. The view gets this request, and the package that $\mathrm{corrupt}$ returns for $b$, $i$ and $B$. It gets nothing if there is no such request or no package. -/
def World.withCorruptions {m : Type → Type} [Monad m] {I : Interface}
    (W : World m I)
    (corrupt : W.State → (b i : ℕ) → Batch I.Mode →
      m (Option I.Package × W.State)) :
    World m I.withCorruptions where
  State := W.State × List (Batch I.Mode)
  start := do
    let (commitment, published, state) ← W.start
    pure (commitment, published, state, [])
  draw := W.draw
  query := fun (state, past) input => do
    let (answer, state) ← W.query state input
    pure (answer, state, past)
  ask := fun (state, past) b what =>
    if b < past.length then do
      let (answer, state) ← W.ask state b what
      pure (answer, state, past)
    else pure (none, state, past)
  batch := fun (state, past) turn =>
    match turn.mode with
    | .inl mode => do
      let B : Batch I.Mode := ⟨mode, turn.members⟩
      let ((_, proofString, packages), state) ← W.batch state B
      pure ((turn.mode, some proofString, packages), state, past ++ [B])
    | .inr (b, i) =>
      past[b]?.elim (pure ((turn.mode, none, []), state, past))
        fun ⟨mode, members⟩ => do
        let B : Batch I.Mode :=
          ⟨mode, members.mapIdx fun j member => (member.1, j = i)⟩
        let (package, state) ← corrupt state b i B
        pure ((turn.mode, none, B.corrupted.zip package.toList),
          state, past)

/-! **Keeping the packages.** A service (`Service`) that _keeps its packages_ acts as before, and also remembers the packages of each batch. -/
def Service.keeping {I : Interface} (Z : Service I) : Service I where
  State := Z.State × List (ℕ → I.Package)
  start := do
    let (commitment, published, state) ← Z.start
    pure (commitment, published, state, [])
  batch := fun (state, kept) mode requests => do
    let (proofString, package, state) ← Z.batch state mode requests
    pure (proofString, package, state, kept ++ [package])
  ask := fun (state, kept) b what => do
    let (answer, state) ← Z.ask state b what
    pure (answer, state, kept)

/-! **Simulators for late corruptions.** A _simulator for late corruptions_ is a simulator (`ServiceSimulator`) with one more algorithm. From the two numbers of a corruption, the corrupted requests and what the leak tells at a batch, this makes a package or none. -/
structure LateSimulator (I : Interface) (AtBatch AtAsk : Type)
    extends ServiceSimulator I AtBatch AtAsk where
  corrupt : State → (b i : ℕ) → List ClientRequest → AtBatch →
    PMF (Option I.Package × State)

/-! **Zero knowledge under late corruptions.** A service $Z$ (`Service`) has _zero knowledge under late corruptions_ by a simulator $S$, up to a leak, within given limits (`Limits`) and with error $\varepsilon$, if the following holds for each number $k$ of batches within these limits.
The real world with corruptions (`World.withCorruptions`) is that of $Z$ (`Service.world`), which keeps its packages. A corruption $(b, i)$ gets package $i$ of batch $b$.
The ideal world with corruptions is that of $S$ with the leak and $k$ (`ServiceSimulator.world`). At a corruption, $S$ makes the package from the corrupted request, and from the first part of a new draw of the leak of its batch, with only this request marked as corrupted.
Take a run (`Run`) with any number of corruptions, whose hash queries and asks are within the limits. Let its scheduler form only admitted batches, and none once the view shows $k$.
Then the two views are within statistical distance $\varepsilon$, and in the ideal world the query log is always consistent (`Trace.Consistent`). -/
def LateZeroKnowledgeBy {I : Interface} {AtBatch AtAsk : Type}
    (S : LateSimulator I AtBatch AtAsk) (Z : Service I)
    (leak : Batch I.Mode → PMF (AtBatch × AtAsk))
    (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  ∀ k ≤ limits.batches,
    let real := Z.keeping.world.withCorruptions fun state b i _ =>
      pure (state.2[b]?.map (· i), state)
    let ideal := (S.world leak k).withCorruptions
      fun state b i B => do
        let (told, _) ← leak B
        let (package, next) ← S.corrupt state.1 b i B.corrupted told
        pure (package, next, state.2)
    ∀ (turns : ℕ) (run : Run I.withCorruptions { limits with
        batches := turns
        admits := fun turn requests =>
          ∀ mode, turn = .inl mode → limits.admits mode requests }),
      (∀ view, ∀ turn ∈ run.scheduler view, turn.mode.isLeft →
        view.batches.countP (·.1.isLeft) < k) →
      let views :=
        ideal.experiment run.scheduler run.adversary run.batchCount
      statisticalDistance
        (Prob (real.experiment run.scheduler run.adversary
          run.batchCount))
        views.toOuterMeasure ≤ ε ∧
      ∀ view ∈ views.support, view.trace.Consistent

end Statements
