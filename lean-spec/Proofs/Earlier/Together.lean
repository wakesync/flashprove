-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Together
import Proofs.Earlier.WithBits
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The joint interface.** The _joint interface_ of a family of protocols is that of a service with renewals (`Interface.withRenewals`), except that a turn also names a protocol, and that a commitment and proof strings are published for each protocol. -/
abbrev jointInterface {ι : Type} (P : ι → HolographicProtocol) :
    Interface where
  Mode := Σ i, Option (P i).BatchLayout
  Published := ι → Commitment × ProofStrings
  BatchString := Option (IndexKey × Bytes ⊕ ProofStrings)
  Package := Option ProofStrings
  Answer := ProofStrings × List Bytes

/-! **Running services together.** Let a family of services (`Service`) with renewals be given, and let an algorithm give a commitment, proof strings and a state for each. The service that runs them _together_ from this algorithm keeps their states, and which of them had each turn.
At the start it runs the algorithm, and publishes all commitments and proof strings. Its own commitment has all bits $0$ and plays no part.
A turn goes to the service that it names, and so does an ask about this turn. -/
def Service.together {ι : Type} [DecidableEq ι]
    {P : ι → HolographicProtocol}
    (Z : ∀ i, Service (P i).interface.withRenewals)
    (start : RandomizedAlgorithm
      (∀ i, Commitment × ProofStrings × (Z i).State)) :
    Service (jointInterface P) where
  State := (∀ i, (Z i).State) × List ι
  start := do
    let started ← start
    pure (fun _ => false, fun i => ((started i).1, (started i).2.1),
      fun i => (started i).2.2, [])
  batch := fun (states, turns) ⟨i, mode⟩ requests => do
    let (proofString, package, state) ← (Z i).batch (states i) mode requests
    pure (proofString, package, Function.update states i state, turns ++ [i])
  ask := fun (states, turns) turn what =>
    match turns[turn]? with
    | none => pure (none, states, turns)
    | some i => do
      let (answer, state) ←
        (Z i).ask (states i) ((turns.take turn).count i) what
      pure (answer, Function.update states i state, turns)

/-! **The joint limits.** The _joint limits_ (`Limits`) admit renewals and given batches for each protocol. They allow a given number of turns, $2^{64}$ hash queries by the adversary and $2^{64}$ asks in all. -/
def jointLimits {ι : Type} {P : ι → HolographicProtocol}
    (admits : ∀ i, (P i).BatchLayout → List ClientRequest → Prop)
    (turns : ℕ) :
    Limits (jointInterface P).Mode :=
  ⟨fun ⟨i, mode⟩ r => mode.elim (r = []) (admits i · r),
    turns, 2 ^ 64, 2 ^ 64⟩

/-! **The requests that a joint turn takes.** A turn of the joint interface _takes_ the requests that its protocol takes (`HolographicProtocol.TakesIn`). -/
def jointTakes {ι : Type} (P : ι → HolographicProtocol)
    (mode : (jointInterface P).Mode) : ClientRequest → Prop :=
  (P mode.1).TakesIn mode.2

/-! **One service's part of a view.** Part $i$ of a view (`ServiceView`) with bits (`Interface.withBits`) consists of the commitment and proof strings that are published for service $i$, the turns that name it, and the asks about them. These turns are numbered in their order. -/
def ServiceView.part {ι : Type} [DecidableEq ι]
    {P : ι → HolographicProtocol}
    (view : ServiceView (jointInterface P).withBits) (i : ι) :
    ServiceView (P i).interface.withRenewals.withBits :=
  let turns := view.batches.map (·.1.1)
  { commitment := (view.published i).1
    published := (view.published i).2
    batches := view.batches.filterMap fun (⟨i', mode⟩, shown) =>
      if h : i' = i then some (h ▸ mode, shown) else none
    asks := view.asks.filterMap fun (turn, asked) =>
      if turns[turn]? = some i
      then some ((turns.take turn).count i, asked) else none }

/-! **Starting with overwritten randomness.** Let $f$ be a function on pairs of a tape and a table of salts. The honest service with renewals (`HonestProvers.renewingService`) _starts with_ $f$ as usual, except that it applies $f$ to the tape and the salts that it draws. -/
def HonestProvers.startWith {P : HolographicProtocol}
    (H : HonestProvers P) (secrets : P.Secrets)
    (f : H.Tape × Salts → H.Tape × Salts) : RandomizedAlgorithm
      (Commitment × ProofStrings × List Turn × H.State) := do
  let (ρ, salts) := f (← H.sampleTape, ← drawSalts 32)
  let releases ← withWorkFallback (H.commitOutputs secrets ρ none salts salts)
  let published := publishedStrings none releases
  pure (releases.1.commitment, published, [],
    ⟨ρ, salts, none, releases, published, []⟩)

end Statements
