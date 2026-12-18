-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedCached
import Proofs.Family.PublishedGames
import Proofs.Stated.PublishedGamesSlots

/-! The theorems on slots, scores and commitments, from their earlier forms. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
open Proofs Proofs.Games2 Statements

namespace Proofs.Games2
theorem split_published {φ : AuxiliaryFiles → PublishedExtractors → Prop} {ψ : AuxiliaryFiles → _ → _ → Prop}
    (k : ∃ E E', ∀ files, (publishedProtocols files).AreBindingAndSound E E' ∧ ψ files E E') (f : ∀ files E E', ψ files E E' → φ files ⟨E, E'⟩) :
    ∃ X : PublishedExtractors, X.Interoperable ∧ ∀ files, (publishedProtocols files).AreKnowledgeSound X ∧ φ files X :=
  let ⟨E, E', k⟩ := k; ⟨⟨E, E'⟩, (published (k fun _ => none).1).2, fun files => ⟨(published (k files).1).1, f _ _ _ (k files).2⟩⟩
set_option smartUnfolding false in
theorem matrices {claim} {P : ExplicitProtocol claim} {E E' ε} {Secret} {S : Encoding Secret} {size o} :
    (∀ {value}, (P.batchExtractor E E').RarelyFooled ε (fun _ (C, _) _ => S.passesOnMatrix size o P.iop.drawString C) (fun model _ (_, M, _) => ¬ ∃ w ρ, value w ∈ model ∧ ∀ string, S.HasMatrix size w ρ M string) →
      P.iop.MatricesKnowledgeSound S size o value E fun a b => ε (a + b)) ∧
    ∀ {value}, (P.batchExtractor E E').RarelyFooled ε (fun _ _ (C, _) => S.passesOnMatrix size o P.iop.drawString C) (fun _ model (_, M, _) => ¬ ∃ w ρ, value w ∈ model ∧ ∀ string, S.HasMatrix size w ρ M string) →
      P.iop.MatricesKnowledgeSound S size o value E' fun a b => ε (a + b) :=
  ⟨fun z _ _ adv => ofRarely (A := P.batchArgument) (C := Commitment) z adv (fun c => ((c, []), (c, []))) id (fun _ => rfl) fun _ _ _ _ => rfl,
    fun z _ _ adv => ofRarely (A := P.batchArgument) (C := Commitment) z adv (fun c => ((c, []), (c, []))) id (fun _ => rfl) fun _ _ _ _ => rfl⟩
theorem left_eq {α β γ : Type} (l : List ((α ⊕ β) × γ)) : leftEntries l = l.filterMap fun (y, answer) => y.getLeft?.map (·, answer) := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> rw [leftEntries, ih] <;> rfl
theorem left_map {α β γ δ : Type} (f : γ → δ) (l : List ((α ⊕ β) × γ)) :
    (l.filterMap fun (y, answer) => y.getLeft?.map (·, f answer)) = (leftEntries l).map (Prod.map id f) := by
  induction l with
  | nil => rfl
  | cons x l ih => rcases x with ⟨_ | _, _⟩ <;> rw [leftEntries] <;> [exact congrArg _ ih; exact ih]
theorem slotDecision_eq (P : HolographicProtocol) (layout key C strings) : P.slotDecision layout key C strings = fun x =>
    layout.any fun p => (decides (P.checkWithoutMessages C strings.safeguardCommitment x (p, key, { strings with slotString := [] }))).evaluate blake2bHash :=
  funext fun _ => by cases layout <;> rfl
end Proofs.Games2

theorem Bridged.revealedValuesAreBounded : delta% Stated.revealedValuesAreBounded := Proved.revealedValuesAreFew
set_option smartUnfolding false in
theorem Bridged.acceptedOutputsAreOneOfFew : delta% Stated.acceptedOutputsAreOneOfFew := by
  refine split_published Bridged.publishedOutputsAreOneOfFew fun files E E' k n L s tC tP j adv => ?_
  rw [many_one]
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n L s tC tP j (mapB (fun x => (x.1.1, x.1.2, adv.prover x.2)) (adv.committer ())))
  unfold mapB; erw [log_map, bind_map_left]
  exact bind_congr fun (((_, _), _), _) => rfl
theorem Bridged.passingRecordGroupsBoundGaps : delta% Stated.passingRecordGroupsBoundGaps := Bridged.passingRecordGroupsHaveSmallGaps
theorem Bridged.cachedVerifierAcceptsNoMore [∀ n : Published, n.Expands] : delta% Stated.cachedVerifierAcceptsNoMore := fun files keys => by
  have k := Bridged.cachedVerifierAcceptsOnlyWhatPasses files keys
  simp only [List.map_const'] at k; exact k
theorem Bridged.requestSegmentsCover : delta% Stated.requestSegmentsCover := Bridged.segmentsCoverRequests
theorem Bridged.publishedCommitProofsAreSoundOnMatrices [∀ n : Published, n.Expands] : delta% Stated.publishedCommitProofsAreSoundOnMatrices :=
  split_published Bridged.publishedCommitProofsRejectNonSecrets fun _ _ _ k n =>
    let ⟨size, size', a, b, c, d⟩ := k n; ⟨size, size', a, matrices.1 b, matrices.2 c, d⟩
theorem Bridged.commitmentFixesCommitKeyLabel : delta% Stated.commitmentFixesCommitKeyLabel := @Bridged.digestFixesCommitKeyLabel
open Proofs.Games Proofs.Steps Proofs.Core.At Proofs.Extra.Sharp in
theorem Bridged.commitmentsAnnouncedInStages : delta% Stated.commitmentsAnnouncedInStages := by
  intro claim P i small E E' δ ε Output check Wrong both W stable rarely n adversary
  let late (c : W × W × Output) : (W × W) × Output := ((c.1, c.2.1), c.2.2)
  let other : StatefulAdversary P.iop.Keys (W × W) n (Bounded 0 Output) := ⟨Output, fun keys => mapB late (adversary keys), fun x => ⟨pure x, trivial⟩⟩
  let c := afterIndexer P.iop.generateKeys adversary
  have e' : afterIndexer P.iop.generateKeys other.committer = Option.map (Prod.map id late) <$> c := after_map ..
  have bound : c.QueryBound (i + (n + 0)) := bound_bind small fun
    | none => trivial | some keys => bound_bind (adversary keys).2 fun _ => trivial
  refine le_trans (prob_le_add fun h => ?_) (add_le_add (rarely n 0 other) (stable_iff.1 stable _ ((fun _ => ()) <$> c) ((queryBound_map ..).2 bound)))
  erw [e']
  simp only [RandomizedAlgorithm.run_bind, logged_map, PMF.bind_map]
  refine bind_le_add _ fun ⟨o, Q₁⟩ => ?_
  obtain _ | ⟨keys, ⟨C, _⟩, ⟨C', _⟩, a⟩ := o
  · exact le_trans (le_of_eq ((PMF.toOuterMeasure_pure_apply False _).trans (if_neg id))) bot_le
  simp only [late, other, Prod.map, id, Function.comp, Option.map_some, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact bot_le
  rename_i won
  by_cases wrong : Wrong (E C Q₁) (E' C' Q₁) a
  · exact le_add_right (if_pos ⟨won.1, wrong⟩).ge
  refine le_add_left (if_pos (by_contra fun k => won.2 ⟨_, _, fun Q a => congrArg Prod.fst (by_contra fun e : ¬ (E C Q, E' C Q) = _ => k ⟨_, _, a.1, a.2, e⟩),
    fun Q a => congrArg Prod.snd (by_contra fun e : ¬ (E C' Q, E' C' Q) = _ => k ⟨_, _, a.1, a.2, e⟩), wrong⟩)).ge
theorem Bridged.publishedSlotsBindRequests : delta% Stated.publishedSlotsBindRequests := Bridged.publishedRequestsAreWellFormedAndBound
theorem Bridged.publishedKnowledgeSoundBesideBitsCheck : delta% Stated.publishedKnowledgeSoundBesideBitsCheck := by
  refine split_published Bridged.publishedSoundBesideBitsCheck fun files E E' k l a b j adv => ?_
  rw [many_eq]
  refine ofRepeatedly (k l) adv id (fun c tr rs => ∃ s b', (s, (true, b')) ∈ rs ∧ ¬ (publishedProtocols files).ExtractionSucceeds ⟨E, E'⟩ c.1 c.2 tr s) (fun (_, _) _ _ => ?_) fun (_, _) _ _ => ?_
  · exact congrArg (AdaptiveAdversary.run · _ >>= _) (funext fun ⟨_, _, _, _⟩ => rfl)
  exact ⟨fun ⟨⟨_, _, _, _⟩, _, m, u⟩ => ⟨_, m, rfl, u⟩, fun ⟨(⟨n, r, π, o⟩, (_, b')), m, rfl, u⟩ => ⟨⟨n, r, π, o⟩, b', m, u⟩⟩
set_option smartUnfolding false in
theorem Bridged.publishedChecksCombineByBatchDigest : delta% Stated.publishedChecksCombineByBatchDigest := by
  refine split_published Bridged.publishedChecksJoinByBatchDigest fun files E E' k n tC tP j adv => ?_
  refine le_of_eq_of_le (congrArg (Prob · _) ?_) (k n tC tP j (joined adv id id ()))
  erw [joined_alone]
  refine bind_congr fun (((_, _), _), _) => congrArg (AdaptiveAdversary.run · _ >>= _) (funext ?_)
  rintro ⟨_, _, _ | _⟩ <;> rfl
theorem Bridged.explicitSlotVerifiersDecideAsCompiled [∀ n : Published, n.Expands] : delta% Stated.explicitSlotVerifiersDecideAsCompiled := fun files n =>
  let ⟨⟨rd, a, k⟩, q⟩ := Bridged.publishedVerifiersCheckSlots files n
  ⟨⟨rd, a, fun _ _ _ _ _ _ _ _ => by rw [decision_eq, slotDecision_eq]; exact k ..⟩, q⟩
theorem Bridged.publishedSlotOpeningIsZeroKnowledge : delta% Stated.publishedSlotOpeningIsZeroKnowledge := fun files n chosen c =>
  (Bridged.publishedBatchProversOpenSlots files n chosen c).imp fun _ k x u => ⟨(k x u).1, batchErrors (k x u).2 fun _ _ => zk_upTo⟩
theorem Bridged.publishedLateSlotOpeningIsZeroKnowledge : delta% Stated.publishedLateSlotOpeningIsZeroKnowledge := fun files n chosen c => by
  obtain ⟨a, b, S, d, e⟩ := Bridged.publishedBoundEnforcingProversOpenSlots files n chosen c
  refine ⟨a, fun x u t => ⟨(b x u t).1, fun h keys made held named C first proofs run => ?_⟩, S, d, fun x u => batchErrors (e x u) fun _ _ z i => zk_upTo (z i)⟩
  obtain ⟨y, z⟩ := (b x u t).2 h keys made held named C first proofs run
  rw [← left_eq] at y z
  refine ⟨y, fun i p slot bits answer m => ?_⟩
  obtain ⟨number, s, rest⟩ := z i p slot bits answer m
  replace s := (congrArg (·[i]?) (left_map (Option.map fun x : StepAnswer × Bytes => x.1.strings) (leftEntries proofs))).symm.trans s
  dsimp only at s; rw [List.getElem?_map] at s
  obtain ⟨⟨_, earlier⟩, s, e⟩ := Option.map_eq_some_iff.1 s
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  exact ⟨number, earlier, s, congrArg Prod.snd e, rest⟩
