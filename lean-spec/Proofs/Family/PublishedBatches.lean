-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.BatchHides
import Proofs.Family.BatchTwins
import Proofs.Stated.PublishedTwins

/-! The theorems that name the arguments for batches. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs
open Statements Proofs.Family Proofs.Family.Twins

def Family.Serve {claim} (P : ExplicitProtocol claim) : Prop := ∀ provider ∈ P.batchProviders,
  provider.QueryBound (2 ^ 55) ∧ (∀ bound, provider.Complete bound) ∧
    ∀ hash key state batch proof part next, ((proof, part), next) ∈ ((provider.prove key state batch).run hash).support → ∀ slot < 2 ^ 32, let (client, _) := part slot; slotNumber client = slot
def Family.Conceal {claim} (P : ExplicitProtocol claim) : Prop := ∀ chosen, claim.bound.Covers chosen → ∃ simulator, ∀ provider ∈ P.batchProviders, ∀ steps,
  (provider.stateful chosen).Hides P.batchArgument.index simulator steps (Batched.sharp chosen.links)

variable [Aux]
theorem Realized.bindsBatches (r : Realized) : (publishedProtocols Aux.files).AreBindingAndSound r.model r.constraints :=
  ⟨fun n => ⟨r.extracts (φ := Family.OneProof) n Rejects.oneProof fun _ _ => Closed.saysOneProof .., (r.one n).2⟩, r.binds.2⟩

set_option smartUnfolding false in
theorem RealizedTwins.batches {r} (s : RealizedTwins r) [∀ n : Published, n.Expands] : atFiles% Stated.publishedSameWeightsProofsAreCompleteAndHide := fun n m => by
  haveI := r.whole _ m
  obtain ⟨⟨N, plans, le⟩, -⟩ := s.plans n
  have v : ClosedTwin.ServesBatches (sameWeightsProtocols Aux.files n) n.claim.proofs := by rw [s.protocol, if_neg m]; exact (s.twin n).servesBatches _ plans le
  obtain ⟨⟨a, a', ⟨_, y, k, -⟩, b⟩, ⟨c, d⟩, e, f, -⟩ := s.complete n m
  refine ⟨⟨a, a', ⟨_, y, k, rfl⟩, b⟩, ⟨c, fun p u => ⟨(v.1 p u).1, (v.1 p u).2, ?_⟩⟩, ?_, f, v.2⟩
  · obtain ⟨y, k, rfl⟩ := u; exact (d _ ⟨y, k, rfl⟩).2.2
  · rintro _ ⟨y, k, rfl⟩ h keys made _ _ _ session view u C head π M head' π' key p slot x _ _ _ _ _ z
    exact accepted_new (φ := fun pub p r x => pub = (((C, head), π), (M, head'), π') → ((sameWeightsProtocols Aux.files n).accepts C M (p, r,
        ⟨⟨head.append π, x.copy, none, keys.commitKeys.weights⟩, ⟨head'.append π', x.copy', none, {}⟩, M, x.batch, x.slotString⟩, x.opening)).evaluate h = true)
      (fun _ _ s v o p r x i j => e _ ⟨y, k, rfl⟩ h keys made _ _ s v o _ _ _ _ _ _ j p r x i) session view u p slot x _ _ _ _ _ z key
end Proofs

open Proofs Proofs.Family Statements
theorem Bridged.publishedProtocolsBindAndAreSound : delta% Stated.publishedProtocolsBindAndAreSound := uniformly fun r => r.bindsBatches
theorem Bridged.publishedProtocolsAreComplete [∀ n : Published, n.Expands] : delta% Stated.publishedProtocolsAreComplete := fun files => letI : Aux := ⟨files⟩; fun n =>
  have k := realized.each (φ := (Family.Complete · (n ∉ Published.restricted))) n (fun c _ u _ => c.saysComplete u) fun m c u => c.bareComplete u (not_not.2 m)
  have some m : ((publishedProtocols files).protocol n).batchProviders.Nonempty := let ⟨_, y, m, _⟩ := k.2.1 m; ⟨_, y, m, rfl⟩
  ⟨⟨k.1.1, k.1.2.1, fun l o => (k.1.2.2 l o).imp fun _ z M B r a b => serves_eq.mpr (z M B r a b)⟩, some,
    realized.checked (φ := Family.Serve) n (fun pp u _ => Staged.serves pp _ _ u) fun _ _ _ _ _ _ _ ⟨_, m, _⟩ => m.elim⟩
theorem Bridged.publishedProtocolsHide : delta% Stated.publishedProtocolsHide := fun files => letI : Aux := ⟨files⟩; fun n => realized.net (φ := Family.Conceal) n
  (fun _ _ => let x := ((((fun _ => false), []), []), ((fun _ => false), []), []); ⟨Rejects.idle x (.inl x), fun _ ⟨_, m, _⟩ => m.elim⟩) <|
    realized.checked (φ := Family.Conceal) n (fun pp u _ => Staged.conceals pp _ _ u rfl) fun _ _ _ _ _ _ _ _ =>
      let x := ((((fun _ => false), []), []), ((fun _ => false), []), []); ⟨Rejects.idle x (.inl x), fun _ ⟨_, m, _⟩ => m.elim⟩
theorem Bridged.publishedSecretsAreMembers [∀ n : Published, n.Expands] : delta% Stated.publishedSecretsAreMembers := fun files => letI : Aux := ⟨files⟩; fun n =>
  have k := realized.each (φ := (Family.Members · (n ∉ Published.restricted))) n (fun c _ u _ => c.saysMembers u) fun m c u => c.bareMembers u (not_not.2 m)
  ⟨k.1, k.2.1, k.2.2.1, fun w g m => k.batches m w g⟩
theorem Bridged.publishedCommitProofsRejectNonSecrets [∀ n : Published, n.Expands] : delta% Stated.publishedCommitProofsRejectNonSecrets := uniformly fun r =>
  ⟨r.bindsBatches, fun n => have k : Slots.CommitProofsRejectNonSecrets _ (r.model n) (r.constraints n) :=
      (r.found n).1 ▸ (r.found n).2 ▸ r.always (φ := (Slots.CommitProofsRejectNonSecrets · _ _)) n fun u _ => Closed.rejects _ u (r.laid n) (r.lines n)
    let ⟨size, size', a, b, c, d⟩ := k; ⟨size, size', a, rarely_eq.mpr b, rarely_eq.mpr c, d⟩⟩
theorem Bridged.publishedOutputsAreOneOfFew : delta% Stated.publishedOutputsAreOneOfFew := uniformly fun r => ⟨r.bindsBatches, fun n => r.extracts (φ := fun P E _ => Slots.OutputsAreOneOfFew P E) n Rejects.oneOfFew fun u _ => Closed.oneOfFew _ u⟩
theorem Bridged.publishedSoundBesideBitsCheck : delta% Stated.publishedSoundBesideBitsCheck := uniformly fun r => ⟨r.bindsBatches, fun l =>
  repeatedly' (fun m => ⟨⟨m.1, r.live m.2.2.1⟩, m.2⟩) (r.lives (ψ := fun P E E' s =>
      RarelyFooledRepeatedly (fun (x : Commitment × (Fin l → Commitment)) (m : Σ n, ProofRequest × (P n).iop.Proof × Bytes) => let C' := m.2.2.1.strings.safeguardCommitment; do
        pure (← decides ((P m.1).iop.checkAll x.1 C' m.2.1 m.2.2.1 m.2.2.2), ← decides ((P m.1).iop.checkWithoutMessages x.1 C' ⟨slotNumber m.2.2.1.strings.slotString, m.2.1.bits, m.2.2.2⟩ m.2.2.1)))
      (fun x Q m y => let s := s m.1; let C' := m.2.2.1.strings.safeguardCommitment
        y.1 = true ∧ ¬ ∃ M ∈ E m.1 x.1 Q, KL.Eval.IsMember s M ∧ m.2.1.MeetsScore s M ∧
          (C' ∈ Set.range x.2 → ∃ B ∈ E' m.1 C' Q, ∃ z, encode s z = m.2.1 ∧ classRelation.Holds s M B z)) (errorForManyCommitments l)) (Closed.besideBits r.kin l))
    (fun ⟨_, _⟩ ⟨_, _, _, _⟩ => rfl) fun ⟨_, _⟩ _ ⟨_, _, _, _⟩ => funext fun ⟨_, _⟩ => rfl⟩
theorem Bridged.publishedChecksJoinByBatchDigest : delta% Stated.publishedChecksJoinByBatchDigest := uniformly fun r => ⟨r.bindsBatches, fun n => r.extracts (φ := Slots.ChecksJoinByBatchDigest) n Rejects.joins fun u _ => Closed.joins _ u⟩
theorem Bridged.publishedSameWeightsProofsAreSound : delta% Statements.Stated.publishedSameWeightsProofsAreSound := uniformlyTwins fun r s => open Statements in by
  refine ⟨r.bindsBatches, fun n => ?_, fun n n' => congrArg₂ s.found⟩
  let m := n.claim.served
  suffices k : ∀ T X, T = sameWeightsProtocols Aux.files n → X = s.found n.claim.reference m.claim.definition.proves →
    ClosedTwin.Ties T (r.model m) X ∧ ClosedTwin.Behind T ((publishedProtocols Aux.files).protocol m).iop m.claim.spec (r.constraints m) X from let ⟨a, b⟩ := k _ _ rfl rfl; ⟨a.1, b, Twins.binds_eq.mpr a.2.1, a.2.2⟩
  rintro _ _ rfl rfl
  by_cases x : n.claim.served.Expands
  · rw [s.found_eq, (r.found _).1, (r.found _).2, s.protocol, r.protocol, show m.claim.spec = (r.closed m).spec.resolvedText from congrArg (·.spec) (r.claim _).1]
    exact ⟨(s.twin n).saysSound (s.whole n) _ _ (s.twin n).steady, (s.twin n).saysBehind (s.whole n) _ _⟩
  rw [s.rejects n x]
  refine ⟨⟨Rejects.repeatedly fun _ m => m.1.elim, Rejects.rarely fun _ _ _ _ a => a.2.1.elim, ?_⟩, Rejects.repeatedly fun c _ => c.2.1.elim⟩
  unfold RealizedTwins.found; split; exacts [ClosedTwin.steady _, Rejects.stable]
theorem Bridged.publishedSameWeightsProofsAreCompleteAndHide [∀ n : Published, n.Expands] : delta% Stated.publishedSameWeightsProofsAreCompleteAndHide := fun files => letI : Aux := ⟨files⟩; realizedTwins.batches
set_option smartUnfolding false in
theorem Bridged.publishedSameWeightsVerifiersAreTheVerifiers [∀ n : Published, n.Expands] : delta% Stated.publishedSameWeightsVerifiersAreTheVerifiers := fun files => letI : Aux := ⟨files⟩; realizedTwins.verifies
theorem Bridged.digestsAnnouncedInStages : delta% Stated.digestsAnnouncedInStages := announced
theorem Bridged.onlyRenewalStepsChangeTheState : delta% Stated.onlyRenewalStepsChangeTheState :=
  ⟨fun _ _ _ _ _ _ _ _ bound => ⟨(keeps bound).1, (keeps bound).2, fun _ a => stateful_few a bound⟩, Single.onlyRenewalStepsChangeTheState.2⟩
