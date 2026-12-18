-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.HeldProofs
import Proofs.Earlier.Installations
import Proofs.Earlier.ServiceQueries
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Orders.** An _order_ is to release a batch in some mode, using the held proof of a given number, to prove a batch and hold the proof, to run a held proof again, to lose one, or to do other work, which is named by a number. -/
inductive Order (Mode : Type)
  | release (mode : Mode) (held : ℕ)
  | prove (mode : Mode)
  | rerun (held : ℕ)
  | lose (held : ℕ)
  | work (name : ℕ)

/-! **Turns with orders.** In an interface (`Interface`) _with orders_, a mode is an order, so everyone sees it. A turn that releases nothing shows a bit in place of a proof string, and no packages. -/
abbrev Interface.withOrders (I : Interface) : Interface :=
  { I with
    Mode := Order I.Mode
    BatchString := I.BatchString ⊕ Bool
    Package := Option I.Package }

/-! **The strings of a batch.** From a state, a mode and requests, this algorithm makes the proof string and the packages of the batch, and drops the next state. -/
def Service.strings {I : Interface} (Z : Service I) :
    Z.State × I.Mode × List ClientRequest →
      RandomizedAlgorithm (I.BatchString × (ℕ → I.Package))
  | (state, mode, requests) => do
      let (proofString, package, _) ← Z.batch state mode requests
      pure (proofString, package)

/-! **What a service with held proofs keeps.** It keeps a state of $Z$, the numbers drawn at the start, the held proofs, and which turns released a batch. A _held proof_ consists of the state, mode and requests from which it was made, its strings, and the numbers drawn for it. -/
structure HoldingState {I : Interface} (Z : Service I) where
  state : Z.State
  firstDraws : List ℕ
  held : List ((Z.State × I.Mode × List ClientRequest) ×
    (I.BatchString × (ℕ → I.Package)) × List ℕ) := []
  released : List Bool := []

/-! **Services that hold proofs.** Let a service $Z$ (`Service`), a number $k$ and an algorithm for other work be given. The service that _holds proofs_ starts as $Z$ does, and carries out orders (`Order`). The state of $Z$ changes only at releases and asks.
After $k$ releases, it releases nothing and shows the bit $0$. A held proof _stands_ if $Z$ would now run the same algorithm for the strings of the batch (`Service.strings`). If the named proof stands, its strings are released, it is held no longer, and $Z$ finds its next state with the same numbers (`RandomizedAlgorithm.withCoins`). Otherwise $Z$ serves the batch afresh.
A second run uses the same numbers, and its bit says whether it gave the same strings. Other work reads all that is kept, and its result is dropped. The other bits are $1$.
An ask about a turn that released a batch is answered by $Z$ for this batch, and any other by nothing. -/
def Service.holding {I : Interface} (Z : Service I) (k : ℕ)
    (work : ℕ → HoldingState Z → List ClientRequest →
      RandomizedAlgorithm Unit) : Service I.withOrders where
  State := HoldingState Z
  start := do
    let ((commitment, published, state), firstDraws) ← Z.start.withDraws
    pure (commitment, published, { state, firstDraws })
  batch s order requests :=
    let rerun {α} (A : RandomizedAlgorithm α) (draws : List ℕ) :=
      (A.withCoins (draws.getD · 0)).toRandomized
    let shows (shown : I.BatchString ⊕ Bool)
        (package : ℕ → Option I.Package) state held :
        RandomizedAlgorithm (_ × _ × HoldingState Z) :=
      pure (shown, package, { s with
        state, held, released := s.released ++ [shown.isLeft] })
    let nothing bit := shows (.inr bit) (fun _ => none) s.state
    match order with
    | .release mode i =>
      if s.released.count true < k then
        match s.held[i]?.filter fun (job, _) =>
          Z.strings job = Z.strings (s.state, mode, requests) with
        | some (_, (proofString, package), draws) => do
          let (_, _, state) ← rerun (Z.batch s.state mode requests) draws
          shows (.inl proofString) (some ∘ package) state
            (s.held.eraseIdx i)
        | none => do
          let (proofString, package, state) ← Z.batch s.state mode requests
          shows (.inl proofString) (some ∘ package) state s.held
      else nothing false s.held
    | .prove mode => do
      let job := (s.state, mode, requests)
      nothing true (s.held ++ [(job, ← (Z.strings job).withDraws)])
    | .rerun i => s.held[i]?.elim (nothing true s.held)
        fun (job, strings, draws) => do
          nothing ((← rerun (Z.strings job) draws) = strings) s.held
    | .lose i => nothing true (s.held.eraseIdx i)
    | .work name => do
      work name s requests
      nothing true s.held
  ask s turn what :=
    if s.released[turn]? = some true then do
      let (answer, state) ←
        Z.ask s.state ((s.released.take turn).count true) what
      pure (answer, { s with state })
    else pure (none, s)

/-! **What was released.** The _released part_ of a view keeps the turns that released a batch, numbered in this order, and the asks about these turns. -/
def ServiceView.released {I : Interface}
    (view : ServiceView I.withOrders) : ServiceView I :=
  let turns := view.batches.map (·.2.1.isLeft)
  { view with
    batches := view.batches.filterMap fun
      | (.release mode _, .inl proofString, packages) =>
          some (mode, proofString,
            packages.filterMap fun own => own.2.map (own.1, ·))
      | _ => none
    asks := view.asks.filterMap fun (turn, asked) =>
      if turns[turn]? = some true
      then some ((turns.take turn).count true, asked) else none }

/-! **Held proofs stand until a renewal.** Let sets of modes, the renewals, and of proof strings, the refusals, be given. A service _keeps held proofs_ if, for each hash function, there is a set of states that it starts in and never leaves, from which the following holds after each ask and each turn that isn't a renewal. For every mode and list of requests, the algorithm for the strings (`Service.strings`) is the same as before, or it now gives only refusals. -/
def Service.KeepsHeldProofs {I : Interface} (Z : Service I)
    (renewals : Set I.Mode) (refusals : Set I.BatchString) : Prop :=
  ∀ hash : Hash, ∃ states : Set Z.State,
    (∀ made ∈ (Z.start.run hash).support, made.2.2 ∈ states) ∧
    ∀ state ∈ states,
    let Keeps next := ∀ batch,
      Z.strings (next, batch) = Z.strings (state, batch) ∨
      ∀ made ∈ ((Z.strings (next, batch)).run hash).support,
        made.1 ∈ refusals
    (∀ mode requests,
      ∀ made ∈ ((Z.batch state mode requests).run hash).support,
        made.2.2 ∈ states ∧ (mode ∉ renewals → Keeps made.2.2)) ∧
    ∀ batch what, ∀ made ∈ ((Z.ask state batch what).run hash).support,
      made.2 ∈ states ∧ Keeps made.2

end Statements
