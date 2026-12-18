-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PublicSites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The staggered interface.** The _staggered interface_ is the joint one (`jointInterface`), except that nothing is published at the start. Instead, a turn may _ask for_ one service, and its string is then that service's commitment and proof strings. -/
abbrev staggeredInterface {n : ℕ} (P : Fin n → HolographicProtocol) :
    Interface :=
  { jointInterface P with
    Mode := (jointInterface P).Mode ⊕ Fin n
    Published := Unit
    BatchString :=
      (jointInterface P).BatchString ⊕ Commitment × ProofStrings }

/-! **Staggered services.** Let services with renewals be given, with an algorithm that draws a common value, and for each service an algorithm that starts it from this value. The _staggered_ service draws the value at the start.
It starts each service at the first turn that names it or asks for it. Other than that, it runs them together (`Service.together`).
An ask about a turn that names a service goes to it, and any other gets nothing. -/
def Service.staggered {n : ℕ} {P : Fin n → HolographicProtocol}
    {α : Type} (Z : ∀ i, Service (P i).interface.withRenewals)
    (draw : RandomizedAlgorithm α)
    (start : α → ∀ i,
      RandomizedAlgorithm (Commitment × ProofStrings × (Z i).State)) :
    Service (staggeredInterface P) where
  State := α × (∀ i, Option (Commitment × ProofStrings × (Z i).State)) ×
    List (Option (Fin n))
  start := do pure (fun _ => false, (), ← draw, fun _ => none, [])
  batch := fun (a, begun, turns) move requests =>
    match move with
    | .inr i => do
      let started ← (begun i).elim (start a i) pure
      pure (.inr (started.1, started.2.1), fun _ => none, a,
        Function.update begun i (some started), turns ++ [none])
    | .inl ⟨i, mode⟩ => do
      let (C, proofStrings, state) ← (begun i).elim (start a i) pure
      let (proofString, package, state) ← (Z i).batch state mode requests
      pure (.inl proofString, package, a,
        Function.update begun i (some (C, proofStrings, state)),
        turns ++ [some i])
  ask := fun (a, begun, turns) turn what => do
    let some (some i) := turns[turn]? | pure (none, a, begun, turns)
    let some (C, proofStrings, state) := begun i | pure (none, a, begun, turns)
    let (answer, state) ←
      (Z i).ask state ((turns.take turn).count (some i)) what
    pure (answer, a,
      Function.update begun i (some (C, proofStrings, state)), turns)

/-! **Serving at staggered co-committed services.** Under a hash function, co-committed services with their secrets _serve in a staggered view_ with bits if there are a commitment and proof strings for each co-committed service such that the following holds.
Each turn that asks for a co-committed service shows these, and no other turn does.
The co-committed services serve (`CoServices.Serves`) in the view that has these published at the start, and has the other turns, numbered in their order, with their asks. -/
def CoServices.ServesStaggered (J : CoServices) (secrets : J.Secrets)
    (hash : Hash)
    (view : ServiceView (staggeredInterface J.iop).withBits) : Prop :=
  ∃ published : Fin J.count → Commitment × ProofStrings,
    (∀ turn ∈ view.batches,
      turn.2.1.getRight? = turn.1.getRight?.map published) ∧
    let kept := view.batches.map (·.1.isLeft)
    J.Serves secrets hash { view with
      published
      batches := view.batches.filterMap fun
        | (.inl mode, .inl proofString, own) => some (mode, proofString, own)
        | _ => none
      asks := view.asks.filterMap fun (turn, asked) =>
        if kept[turn]? = some true
        then some ((kept.take turn).count true, asked) else none }

end Statements
