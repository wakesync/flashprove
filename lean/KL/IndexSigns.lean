-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexSigns.lean: the index is drawn at random (secret signs): the service picks one of many honest sides at the start, the simulator picks its own. -/
import KL.IndexLift
import KL.Drawn
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Spun
open FlashProve FlashProve.Compiler VerifiableInference
open _root_.KL.Guarded (asks_change)
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] (S : Spun p) (H : PairPlans) {n : ℕ} (W : Fin (n + 1) → S.Witnesses) (first : S.Mode) (ε : ℝ≥0∞) (batches queries bitChecks : ℕ)
/-- The service that scores, at an honest side drawn from W. -/
@[reducible] def signedService (since : S.model.Weights → ClientRequest → ℕ) : BitCheckedProofService :=
  { S.scoredService H (W 0) batches queries bitChecks since with service := fun (s : S.Bare) (w : S.model.Weights) => drawnService (I := (S.bitCheckKinds H).interface ()) fun i => (S.scoredService H (W i) batches queries bitChecks since).service s w }
def signedSimulators (since) : (S.signedService H W batches queries bitChecks since).Simulators :=
  ⟨fun _ => drawnSimulator (I := (S.bitCheckKinds H).interface ()) (A := List (Option ℕ) × List ℕ) (B := Unit) fun i => (S.scoredSimulators H (W i) first batches queries bitChecks since).1 (),
    fun _ => drawnSimulator (I := (S.bitCheckKinds H).interface ()) (A := List (Option ℕ) × List ℕ) (B := List ℕ) fun i => (S.scoredSimulators H (W i) first batches queries bitChecks since).2 ()⟩
/-- **With a drawn index** clients are served and bit checks answered, and show only their leaks, also if the draw is hashed by a key schedule. -/
structure OffersSigned : Prop where
  serves : ∀ since, Serves (ruledBitCheck (S.signedService H W batches queries bitChecks since)) (ruledSimulators (S.signedSimulators H W first batches queries bitChecks since)) (S.leakError H ε batches (queries + (1 + batches)) + 1 / 2 ^ 250)
  keyed : ∀ since (K : KeyPlan ((S.bitCheckKinds H).interface ()).Call), Serves (ruledBitCheck (seededBitCheck (S.signedService H W batches queries bitChecks since) fun _ => K.derivation))
    ⟨(S.signedSimulators H W first batches queries bitChecks since).1, (S.signedSimulators H W first batches queries bitChecks since).2⟩
    (S.leakError H ε batches (queries + (1 + batches)) + KeyPlan.price (queries + S.toPair.sizes.start + batches * S.toPair.batchEffort) batches + 1 / 2 ^ 250)
/-- **The same with links.** -/
def SignedLinks (L : PairLinks) (budget : LinkBudget) : Prop := ∀ since (x : S.Secrets), let trees := max S.forest S.atLink.forest; let labels := S.scores since x.1
  let service := drawnService fun i => (((S.dressed H (W i) first trees).linkingService (S.later H (W i) L first trees) x).within budget).grading labels
  let simulator := drawnSimulator fun i => (((S.dressed H (W i) first trees).linkingSimulator (S.later H (W i) L first trees) fun _ => none).within budget).grading labels.toCarrier
  let limits := (S.scoredTerms H (W 0) batches queries bitChecks since).limits.withLinks
  let Good service error := ZeroKnowledgeBy simulator service (labels.leak (leakWithLinks (S.tells (W 0) x))) limits error ∧
    HoldsInEveryRun service limits fun hash view => S.Shows H (W 0) L first trees x budget (endRule.on hash) (view.onRequests labels.tag)
  Good (service.underRule endRule) (S.linkError H ε budget batches queries + 1 / 2 ^ 250) ∧ ∀ K : KeyPlan _, Good ((service.derived K.derivation).underRule endRule)
    (S.linkError H ε budget batches queries + KeyPlan.price (queries + S.toPair.sizes.start + batches * (S.toPair.batchEffort + S.atLink.toPair.sizes.start)) batches + 1 / 2 ^ 250)
variable {S H W ε} {certs tails} (yes : S.passes) (one : S.Settled) (right : S.Rights) (h : ∀ i, S.Planned H (W i) certs tails) (same : ∀ i, (W i).admits = (W 0).admits ∧ (W i).verdict = (W 0).verdict) (some : 0 < S.classes)
include same in
theorem same_claims (i since) : (S.scoredTerms H (W i) batches queries bitChecks since).limits = (S.scoredTerms H (W 0) batches queries bitChecks since).limits ∧ S.tells (W i) = S.tells (W 0) ∧ S.reports (W i) = S.reports (W 0) := by
  have r : S.reports (W i) = S.reports (W 0) := by unfold reports; rw [(same i).2]
  exact ⟨by unfold scoredTerms; rw [(same i).1], by unfold tells; rw [r], r⟩
include yes one right h same some
theorem offersSigned : S.OffersSigned H W first (up tails.count) batches queries bitChecks := by
  have plain {I : Interface} (s : Service I) {A B} {sim : ServiceSimulator I A B} {leak limits e} : ZeroKnowledgeBy sim (s.showing id) leak limits e ↔ ZeroKnowledgeBy sim s leak limits e := by
    rw [Final.Proof.showing_id]
  have found since : ServesFound (S.signedService H W batches queries bitChecks since) (S.signedSimulators H W first batches queries bitChecks since) (S.leakError H (up tails.count) batches (queries + (1 + batches))) := by
    have k i := scoredServes first batches queries bitChecks since yes (h i).sizes.1 (h i).plans one (h i).meets (S.seldom H (W i) S.bareKinds id id first yes (h i).plans one (h i).meets (h i).hopes (h i).overflow) right (h i).sizes.2 some
    have e i : (S.scoredService H (W i) batches queries bitChecks since).limits = (S.scoredService H (W 0) batches queries bitChecks since).limits := (same_claims batches queries bitChecks same i since).1
    have e' i : (S.scoredService H (W i) batches queries bitChecks since).leakWithBits = (S.scoredService H (W 0) batches queries bitChecks since).leakWithBits :=
      funext₂ fun s w => funext fun b => by simp only [scoredService, (same_claims (H := H) batches queries bitChecks same i since).2.2]; rfl
    refine ⟨fun s w => drawn_holds fun i => ?_, fun s w => (plain (I := (S.bitCheckKinds H).interface ()) _).2 (drawn_hides fun i => ?_), fun s w => drawn_holds fun i => ?_, fun s w => drawn_hides fun i => ?_⟩
    · have := (k i).complete s w; rw [e i] at this; exact this
    · have := (plain (I := (S.bitCheckKinds H).interface ()) _).1 ((k i).hides s w); rw [e i] at this; exact this
    · have := (k i).complete' s w; rw [e i] at this; exact this
    · have := (k i).hides' s w; rw [e i, e' i] at this; exact this
  refine ⟨fun since => (found since).ruled, fun since K => ServesFound.ruled (S := seededBitCheck _ _) (simulators := ⟨_, _⟩) ?_⟩
  have k := found since
  have few s w : ((S.signedService H W batches queries bitChecks since).service s w).AsksAtMost S.toPair.sizes.start S.toPair.batchEffort 0 := drawn_asks fun i => by
    rw [scored_eq]; exact asks_change (asksAtMost first batches queries bitChecks yes s w) _
  refine ⟨fun s w => (derivedViewsAreViews _ _).2 _ (k.complete s w), fun s w => ?_, fun s w => (derivedViewsAreViews _ _).2 _ (k.complete' s w), fun s w => (derivedDrawsHide _ _ (few s w) (K.costs _ _ _)).2 _ _ _ (k.hides' s w)⟩
  have := (plain (I := (S.bitCheckKinds H).interface ()) _).1 (k.hides s w)
  exact (plain (I := (S.bitCheckKinds H).interface ()) _).2 ((derivedDrawsHide _ _ (few s w) (K.costs _ _ _)).2 _ _ _ this)
theorem signedLinks {L tails' budget} (links : L.passes S.toPair H) (hopes : (S.after H L).hopeful S.atLink.toPair certs tails') (light : ∀ second, S.atLink.toils second 32)
    (rare : up tails.count ≤ ε ∧ up tails'.count ≤ ε) (room : budget.links * L.opens ≤ H.spare) : S.SignedLinks H W first ε batches queries bitChecks L budget := by
  intro since x trees labels service simulator limits Good
  have yes' := Pair.atLink_passes yes (some_rule (h 0).plans (h 0).meets)
  have hides : ZeroKnowledgeBy simulator service (labels.leak (leakWithLinks (S.tells (W 0) x))) limits (S.linkError H ε budget batches queries) := drawn_hides fun i => by
    have a := S.seldom H (W i) S.bareKinds id id first yes (h i).plans one (h i).meets (h i).hopes (h i).overflow
    have b := S.atLink.seldom (S.after H L) ((W i).atLink S) S.bareKinds id id first yes' (of_decide_eq_true links).1 (atLink_settled one) (atLink_meets (h i).meets) hopes (h i).overflow
    have := scores_hide (H := H) batches queries bitChecks some since x.1 (zeroKnowledgeWithLinks first yes (h i).sizes.1 (h i).plans links (h i).meets ⟨fun x s c => (a.1 x s c).trans rare.1, fun x u => (a.2 x u).trans rare.1⟩
      ⟨fun x s c => (b.1 x s c).trans rare.2, fun x u => (b.2 x u).trans rare.2⟩ budget room batches queries bitChecks x)
    rwa [(same_claims batches queries bitChecks same i since).1, (same_claims (H := H) batches queries bitChecks same i since).2.1] at this
  have holds : HoldsInEveryRun service limits fun hash view => SearchesFind hash → S.Shows H (W 0) L first trees x budget hash (view.onRequests labels.tag) := drawn_holds fun i => by
    have := scores_serve (H := H) batches queries bitChecks some since x.1 (servesInRuns first trees yes (h i).plans links one (h i).meets right (h i).sizes.2 light x budget batches queries bitChecks)
    rw [(same_claims batches queries bitChecks same i since).1] at this
    exact this
  have few := drawn_asks fun i => asks_change (asksWithLinks (H := H) (W := W i) (L := L) first trees yes yes' x budget) labels.tag
  exact ⟨⟨hides.underRule endRule_rare, Compiler.Proof.underRule_of_found holds fun _ _ _ => id⟩, fun K =>
    ⟨((derivedDrawsHide _ _ few (K.costs _ _ _)).2 _ _ _ hides).underRule endRule_rare, Compiler.Proof.underRule_of_found ((derivedViewsAreViews _ _).2 _ holds) fun _ _ _ => id⟩⟩
end KL.Spun
