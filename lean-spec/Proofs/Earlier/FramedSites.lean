-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Framings
import Proofs.Earlier.PublicSites
/-! Earlier definitions, which only proofs use. -/
set_option backward.isDefEq.respectTransparency.types true
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

/-! **Labellings of co-committed services.** _Labellings of co-committed services_ (`CoServices`) are a labelling (`DomainSeparators`) for each co-committed service, such that co-committed services that share a commitment have the same commit-key label for it. This depends only on their public part (`PublicCoServices`). -/
structure PublicCoServices.Labellings (J : PublicCoServices) where
  own : Fin J.count → DomainSeparators
  same : ∀ i j g, J.commitmentOf i g = J.commitmentOf j g →
    bif g then (own i).label' = (own j).label'
    else (own i).label = (own j).label

/-! **The service of co-committed services with labellings.** The service of co-committed services _with labellings_ is their service without keys (`CoServices.service`), in which each co-committed service's honest provers have its labelling (`HonestProvers.labelled`). -/
def CoServices.serviceWith (J : CoServices) (secrets : J.Secrets)
    (x : J.publicPart.Labellings) : Service (jointInterface J.iop) :=
  .drawn none fun c =>
    let H i := (J.provers secrets c i).labelled (x.own i)
    Service.together
      (P := fun i => (J.member i).verifierDescription.iopWith (x.own i))
      (fun i => (H i).renewingService (J.member i).bound (secrets.own i))
      do
        let shared ← J.draw
        inOrder fun i => (H i).startWith (secrets.own i) <|
          withShared (J.member i).offline
            (J.member i).verifierDescription.format
            (shared ∘ J.commitmentOf i)

/-! **Serving with labellings.** Co-committed services _serve with labellings_ if they serve (`CoServices.Serves`) in the protocols with these labellings. -/
def CoServices.ServesWith (J : CoServices) (secrets : J.Secrets)
    (x : J.publicPart.Labellings) (hash : Hash)
    (view : ServiceView (jointInterface J.iop).withBits) : Prop :=
  (∀ i, ((J.provers secrets 0 i).labelled (x.own i)).ServesEveryTurn
    (J.member i).bound (secrets.own i) hash (view.part i)) ∧
  ∃ C : Fin J.commitments → Commitment, ∀ i,
    (view.published i).1 = C (J.commitmentOf i false) ∧
    (view.published i).2.safeguardCommitment = C (J.commitmentOf i true)

end Statements
