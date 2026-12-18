-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.TwinsIff
import Proofs.Bridge.Sites
import Proofs.Bridge.LateGame
import Proofs.Bridge.OnceBoxes
import Proofs.Bridge.Unlogged
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesSlots
import Proofs.Family.PublishedTwins
import Proofs.Family.Expand
import Proofs.Family.PublishedGamesTwins
open Statements Statements.Bridge
open Proofs Proofs.Family in
set_option smartUnfolding false in
theorem Bridge.publishedSameWeightsArgumentsAreKnowledgeSound : delta% Surface.New.publishedSameWeightsArgumentsAreKnowledgeSound := by
  obtain ⟨E, E', X, k⟩ := uniformlyTwins (φ := fun E E' (X : PublishedSameWeights → _) files => (publishedProtocols files).AreBindingAndSound E E' ∧
      (∀ n : PublishedSameWeights, ClosedTwin.Ties (sameWeightsProtocols files n) (E n.claim.served) (X n) ∧ AtSites ((publishedProtocols files).protocol n.claim.served) (E n.claim.served) (E' n.claim.served) ∧
        LateReady (sameWeightsProtocols files n) ((publishedProtocols files).protocol n.claim.served).iop n.claim.served.claim.spec (X n) (E' n.claim.served)) ∧
      ∀ n n' : PublishedSameWeights, n.claim.reference = n'.claim.reference → n.claim.served.claim.definition.proves = n'.claim.served.claim.definition.proves → X n = X n') fun r s => by
    refine ⟨r.bindsBatches, fun n => ⟨?_, r.extracts (φ := AtSites) _ (fun _ => Rejects.repeatedly fun _ m => m.2.2.1.1.elim) fun u w => Closed.atSites _ u w, ?_⟩, fun n n' => congrArg₂ s.found⟩
    swap
    · beta_reduce
      by_cases x : n.claim.served.Expands
      · rw [s.found_eq, (r.found _).2, s.protocol, r.protocol, show n.claim.served.claim.spec = (r.closed n.claim.served).spec.resolvedText from congrArg (·.spec) (r.claim _).1]
        exact (s.twin n).lateReady (s.whole n) _ _
      rw [s.rejects n x, r.rejects _ x]
      exact Closed.Ready.idle (·.1.elim) (·.2.1.1.elim)
    beta_reduce
    by_cases x : n.claim.served.Expands
    · rw [s.found_eq, (r.found _).1, s.protocol]; exact (s.twin n).saysSound (s.whole n) _ _ (s.twin n).steady
    rw [s.rejects n x]
    refine ⟨Rejects.repeatedly fun _ m => m.1.elim, Rejects.rarely fun _ _ _ _ a => a.2.1.elim, ?_⟩
    unfold RealizedTwins.found; split; exacts [ClosedTwin.steady _, Rejects.stable]
  refine ⟨PublishedExtractors.new ⟨E, E'⟩, fun n => X n.old, fun files => ⟨refined_iff.1 (Games2.published (k files).1).symm, fun n => ?_, fun j n => ?_⟩, shared_iff.1 (k fun _ => none).2.2⟩
  swap
  · exact (congrArg (Surface.ExplicitSameWeights.IsKnowledgeSoundForLateCommitments _ _ · _ _ _) (funext fun i => (n i).spec_eq)).mpr fun tC tP q A =>
      (late_new (lateGames fun i => ((k files).2.1 (n i).old).2.2) tC tP q A).trans_eq (by rw [Games2.many_eq])
  obtain ⟨⟨a, b, c⟩, d, -⟩ := (k files).2.1 n.old
  exact ⟨twinSound_iff.1 (Games2.twinSound a), (congrArg (Surface.ExplicitSameWeights.IsKnowledgeSoundForRequests _ _ · _ _ _) n.spec_eq).mpr (underReference a d),
    twinBinding_iff.1 (Games2.twinOpening (Twins.binds_eq.mpr b)), Games2.stable_iff.2 c⟩
theorem Bridge.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge : delta% Surface.New.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge := (twinComplete_iff Bridge.drawnTwins).1 Bridged.publishedSameWeightsArgumentsAreCompleteAndZeroKnowledge
theorem Bridge.publishedSameWeightsVerifiersAreTheVerifiers : delta% Surface.New.publishedSameWeightsVerifiersAreTheVerifiers := (twinVerifiers_iff Bridge.unlogged).1 Bridged.publishedSameWeightsVerifiersAreTheVerifiers
