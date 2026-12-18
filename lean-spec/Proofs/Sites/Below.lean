-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Below
import Proofs.Earlier.FramedSites
import Proofs.Earlier.Staggered
import Proofs.Sites.Part

/-! Serving at co-committed services, where an ask gets the openings of all slots. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace Statements

def CoServices.ServesBelow (J : CoServices) (secrets : J.Secrets) (hash : Hash)
    (view : ServiceView (jointInterface J.iop)) : Prop :=
  (∀ i, (J.provers secrets 0 i).ServesTurns (J.member i).bound
    (secrets.own i) hash (view.partBelow i)) ∧
  ∃ C : Fin J.commitments → Commitment, ∀ i,
    (view.published i).1 = C (J.commitmentOf i false) ∧
    (view.published i).2.safeguardCommitment = C (J.commitmentOf i true)

def CoServices.ServesWithBelow (J : CoServices) (secrets : J.Secrets)
    (x : J.publicPart.Labellings) (hash : Hash)
    (view : ServiceView (jointInterface J.iop)) : Prop :=
  (∀ i, ((J.provers secrets 0 i).labelled (x.own i)).ServesTurns
    (J.member i).bound (secrets.own i) hash (view.partBelow i)) ∧
  ∃ C : Fin J.commitments → Commitment, ∀ i,
    (view.published i).1 = C (J.commitmentOf i false) ∧
    (view.published i).2.safeguardCommitment = C (J.commitmentOf i true)

def CoServices.ServesStaggeredBelow (J : CoServices) (secrets : J.Secrets)
    (hash : Hash) (view : ServiceView (staggeredInterface J.iop)) :
    Prop :=
  ∃ published : Fin J.count → Commitment × ProofStrings,
    (∀ turn ∈ view.batches,
      turn.2.1.getRight? = turn.1.getRight?.map published) ∧
    let kept := view.batches.map (·.1.isLeft)
    J.ServesBelow secrets hash { view with
      published
      batches := view.batches.filterMap fun
        | (.inl mode, .inl proofString, own) => some (mode, proofString, own)
        | _ => none
      asks := view.asks.filterMap fun (turn, asked) =>
        if kept[turn]? = some true
        then some ((kept.take turn).count true, asked) else none }

end Statements
