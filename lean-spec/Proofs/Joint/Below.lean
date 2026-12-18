-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Below
import Proofs.Earlier.PickedInstallations
import Proofs.Earlier.StaggeredInstallations
import Proofs.Sites.Part

/-! Serving at installations, where an ask gets the openings of all slots. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def Installation.ServesBelow {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (M : S.Secrets) (hash : Hash)
    (view : ServiceView (V.interface S)) : Prop :=
  let (servers, ties, searches) := view.published
  (∀ i, (V.provers secrets 0 i).ServesTurns (V.server i).bound
      (secrets.own i) hash
      (ServiceView.partBelow (P := fun i => (V.server i).iop)
        { view with published := servers } i) ∧
    ∀ g, commitmentIn (servers i) g =
      V.value servers ((V.server i).commitmentOf g)) ∧
  (V.ties.Pass hash (fun i => (servers (.inl i)).1) ties ∧
    ∀ j, ∃ r, ties.1 j = ((V.ties.tie (V.ties.maker j)).sameWeights.commit
      (secrets.masters.master j) r (V.ties.labels (V.ties.maker j)).2.1).evaluate hash) ∧
  True

def Installation.ServesStaggeredBelow {n} (V : Installation n) (S : Searches)
    (secrets : V.Secrets) (M : S.Secrets) (hash : Hash)
    (view : ServiceView (V.publicPart.staggeredInterface S)) : Prop :=
  ∃ (servers : V.Server → Commitment × ProofStrings)
    (ties : V.ties.Published),
    (∀ turn ∈ view.batches, turn.2.1.getRight? = turn.1.getRight?.map
      (Sum.map servers fun e => (ties.1 (V.ties.masterOf e), ties.2 e))) ∧
    let kept := view.batches.map (·.1.isLeft)
    V.ServesBelow S secrets M hash { view with
      published := (servers, ties, view.published)
      batches := view.batches.filterMap fun
        | (.inl mode, .inl proofString, own) => some (mode, proofString, own)
        | _ => none
      asks := view.asks.filterMap fun (turn, asked) =>
        if kept[turn]? = some true
        then some ((kept.take turn).count true, asked) else none }

def InstallationRule.ServesBelow {S} (R : InstallationRule S)
    (secrets : R.Secrets) (hash : Hash)
    (view : ServiceView R.interface) : Prop :=
  let x := view.published.1
  let turns := view.batches.map (·.1.1)
  R.values view.published = x ∧
  (R.pick x).ServesBelow S (secrets.each x) (secrets.collections x) hash
    { commitment := view.commitment
      published := view.published.2
      batches := view.batches.filterMap fun (⟨y, mode⟩, shown) =>
        if h : y = x then some (h ▸ mode, shown) else none
      asks := view.asks.filterMap fun (turn, asked) =>
        if turns[turn]? = some x
        then some ((turns.take turn).count x, asked) else none }

end Statements
