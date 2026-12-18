-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Installations
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **The staggered interface with ties.** The _staggered interface with ties_ is the joint one (`jointInterface`), except that only a given value is published at the start. A turn may _ask for_ one service or one tie (`Ties`). Its string is then the service's commitment and proof strings, or the master commitment and the equality proof. -/
abbrev tiedInterface {ι : Type} (P : ι → HolographicProtocol)
    (ties : ℕ) (Published : Type) : Interface :=
  { jointInterface P with
    Mode := (jointInterface P).Mode ⊕ ι ⊕ Fin ties
    Published
    BatchString := (jointInterface P).BatchString ⊕
      Commitment × ProofStrings ⊕ Commitment × EqualityProof }

/-! **Staggered services with ties.** Let services with renewals be given as for staggered services (`Service.staggered`), where a part of the common value is published. Let there be an algorithm that releases each master matrix, and one that proves each tie from the first state of its service and the release of its master.
The service remembers what has been made, the latest state of each service, and which service had each turn.
It starts a service at the first turn that names it, asks for it or asks for one of its ties. It releases a master matrix and proves a tie when a turn first needs them.
An ask about a turn that names a service goes to it, and any other gets nothing. -/
def Service.staggeredWithTies {ι α Q : Type} [DecidableEq ι]
    {P : ι → HolographicProtocol} {masters ties : ℕ}
    (Z : ∀ i, Service (P i).interface.withRenewals)
    (draw : RandomizedAlgorithm (α × Q))
    (start : α → ∀ i,
      RandomizedAlgorithm (Commitment × ProofStrings × (Z i).State))
    (release : Fin masters → RandomizedAlgorithm (CommitOutput × RandomTape))
    (batchProverOf : Fin ties → ι) (masterOf : Fin ties → Fin masters)
    (prove : ∀ e, (Z (batchProverOf e)).State → CommitOutput × RandomTape →
      RandomizedAlgorithm EqualityProof) :
    Service (tiedInterface P ties Q) where
  State := α × ((∀ i, Option (Commitment × ProofStrings × (Z i).State)) ×
      (Fin masters → Option (CommitOutput × RandomTape)) ×
      (Fin ties → Option EqualityProof)) ×
    (∀ i, Option (Z i).State) × List (Option ι)
  start := do
    let (a, published) ← draw
    pure (fun _ => false, published, a,
      (fun _ => none, fun _ => none, fun _ => none), fun _ => none, [])
  batch := fun (a, (begun, released, proved), latest, turns) move
      requests =>
    let first i := (begun i).elim (start a i) pure
    match move with
    | .inl ⟨i, mode⟩ => do
      let started ← first i
      let (proofString, package, state) ←
        (Z i).batch ((latest i).getD started.2.2) mode requests
      pure (.inl proofString, package, a,
        (Function.update begun i started, released, proved),
        Function.update latest i state, turns ++ [some i])
    | .inr (.inl i) => do
      let started ← first i
      pure (.inr (.inl (started.1, started.2.1)), fun _ => none, a,
        (Function.update begun i started, released, proved),
        latest, turns ++ [none])
    | .inr (.inr e) => do
      let started ← first (batchProverOf e)
      let j := masterOf e
      let master ← (released j).elim (release j) pure
      let proof ← (proved e).elim (prove e started.2.2 master) pure
      pure (.inr (.inr (master.1.commitment, proof)), fun _ => none, a,
        (Function.update begun (batchProverOf e) started,
          Function.update released j master,
          Function.update proved e proof),
        latest, turns ++ [none])
  ask := fun (a, made, latest, turns) turn what => do
    let some (some i) := turns[turn]? | pure (none, a, made, latest, turns)
    let some state := latest i | pure (none, a, made, latest, turns)
    let (answer, state) ←
      (Z i).ask state ((turns.take turn).count (some i)) what
    pure (answer, a, made, Function.update latest i state, turns)

/-! **The staggered interface of an installation.** For an installation, the services are its servers, and the commitments and proof strings of the searches are published at the start. -/
abbrev PublicInstallation.staggeredInterface {n}
    (K : PublicInstallation n) (S : Searches) : Interface :=
  tiedInterface (fun i => (K.server i).iop) K.ties.count
    (Fin S.count → Commitment × IndexKey × Bytes × Bytes)

/-! **The staggered service of an installation.** The _staggered service_ of an installation has the parts of its service (`Installation.service`, `Ties.prove`), and makes them when they are needed (`Service.staggeredWithTies`). At the start it only draws the randomness of each commitment and proves the searches. So a tie may be proved after its co-committed service has served batches, always on the service's first copy. -/
def Installation.staggered {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (M : S.Secrets) (c : Fin (V.coServices.last + 1)) :
    Service (V.publicPart.staggeredInterface S) :=
  let H := V.provers secrets c
  let X := V.ties
  let matrix := secrets.masters.master
  let format : V.Server → Bool → CommitmentFormat := Sum.elim
    (fun i => (V.coServices.member i).verifierDescription.format)
    fun j => (V.judge j).judge.format
  let takeOver (shared : Fin n → RandomTape × Salts) i := withShared
    (V.offline i) (format i) (shared ∘ (V.server i).commitmentOf)
  Service.staggeredWithTies (P := fun i => (V.server i).iop)
    (fun i => (H i).renewingService (V.server i).bound (secrets.own i))
    (do pure (← inOrder fun _ => drawShared V.cells, ← S.prove M))
    (fun shared => fun
      | .inl i => (H (.inl i)).startWith (secrets.own _)
          (takeOver shared (.inl i))
      | .inr j => (H (.inr j)).startWith (secrets.own _)
          (takeOver shared (.inr j)))
    (fun j => (X.tie (X.maker j)).release (X.separators (X.maker j))
      (matrix j)
      (secrets.masters.masterArrays j))
    (fun e => .inl (X.setupOf e)) X.masterOf
    fun e state => (X.tie e).proveUnder (X.separators e) (secrets.coServices.own _).1
      (arrayOf (matrix (X.masterOf e))) (secrets.masters.tieArrays e)
      (state.2.releases.1, state.2.ρ false)

/-! **Serving in a staggered installation.** Under a hash function, an installation _serves in a staggered view_ with bits if there are a commitment and proof strings for each server, master commitments, and an equality proof for each tie such that the following holds.
Each turn that asks for a server or a tie shows these, and no other turn does.
The installation serves (`Installation.Serves`) in the view that has these published at the start, and has the other turns, numbered in their order, with their asks. -/
def Installation.ServesStaggered {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (M : S.Secrets) (hash : Hash)
    (view : ServiceView (V.publicPart.staggeredInterface S).withBits) :
    Prop :=
  ∃ (servers : V.Server → Commitment × ProofStrings)
    (ties : V.ties.Published),
    (∀ turn ∈ view.batches, turn.2.1.getRight? = turn.1.getRight?.map
      (Sum.map servers fun e => (ties.1 (V.ties.masterOf e), ties.2 e))) ∧
    let kept := view.batches.map (·.1.isLeft)
    V.Serves S secrets M hash { view with
      published := (servers, ties, view.published)
      batches := view.batches.filterMap fun
        | (.inl mode, .inl proofString, own) => some (mode, proofString, own)
        | _ => none
      asks := view.asks.filterMap fun (turn, asked) =>
        if kept[turn]? = some true
        then some ((kept.take turn).count true, asked) else none }

end Statements
