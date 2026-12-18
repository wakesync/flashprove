-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Further.ReferenceLate
import Proofs.Further.ReferenceSites

/-! Ties, stability and soundness at all commitments, in one experiment. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Further.Reference
open Statements Proofs.Extra.Equal

def sendAll {M R} : List M → AdaptiveAdversary M R
  | [] => .stop
  | x :: l => .send x fun _ => sendAll l

theorem sendAll_bound {M R} (n) : ∀ l : List M, (sendAll (R := R) l).Bound n l.length
  | [] => trivial
  | _ :: l => ⟨Nat.succ_pos _, fun _ => sendAll_bound n l⟩

theorem sendAll_run {M R} (reply : M → DeterministicAlgorithm R) (h) : ∀ l : List M, ((sendAll l).run reply).run h = PMF.pure (l.map fun x => (x, (reply x).evaluate h))
  | [] => rfl
  | x :: l => by
    simp only [sendAll, AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, sendAll_run reply h l, RandomizedAlgorithm.run_pure, List.map_cons]

theorem mem_filterM {α} (p : α → DeterministicAlgorithm Bool) (h) {a} (l : List α) (m : a ∈ (l.filterM p).evaluate h) : (p a).evaluate h = true := by
  have aux (l acc : List α) (m : a ∈ (List.filterAuxM p l acc).evaluate h) : a ∈ acc ∨ (p a).evaluate h = true := by
    induction l generalizing acc with
    | nil => exact .inl m
    | cons x l ih =>
      rw [List.filterAuxM, DeterministicAlgorithm.evaluate_bind] at m
      refine (ih _ m).elim (fun k => ?_) .inr
      cases e : (p x).evaluate h <;> rw [e] at k
      · exact .inl k
      · exact (List.mem_cons.1 k).elim (fun z => .inr (z ▸ e)) .inl
  rw [List.filterM, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, List.mem_reverse] at m
  exact (aux _ _ m).resolve_left List.not_mem_nil

theorem whole {K} {T : Translator K} {L : SameWeightsChecker K} {U : SameWeightsTranslator L} {E E' : TensorExtractor} {X : ReferenceExtractor} {ε τ : ℕ → ℕ → ℕ → ℝ≥0∞} {b}
    (sound : ∀ l m, RarelyFooledRepeatedly (fun ((C, _) : (Fin m → Commitment) × (Fin l → Commitment)) ((i, π) : Fin m × AnyProof T) => π.accepted (C i))
      (fun (C, named) Q (i, π) accepted => accepted ∧ ¬ π.RequestHolds SpecOnTensors.Holds E E' (C i) (.range named) Q) (ε (l + m)))
    (own : ∀ C Q, ∀ W ∈ E C Q, W ∈ X none C Q)
    (ties : ∀ m, RarelyFooledRepeatedly (fun ((C, M) : (Fin m → Commitment) × Commitment) ((i, π) : Fin m × AnySameWeightsProof T U) => π.accepted (C i) M)
      (fun (C, M) Q (i, π) accepted => accepted ∧ ¬ ∃ W ∈ X none (C i) Q, ∃ W' ∈ X π.1.compared M Q, sameWeightsRelation.IsValid π.1.compared W W' π.2.2.1) (τ m))
    (stable : IsStable (fun M Q => (X · M Q)) b)
    (one : ∀ M Q x x', ∀ W ∈ X x M Q, ∀ W' ∈ X x' M Q, W = W' ∧ x = x') :
    SoundForReference T U E E' X fun l m n k => ε (l + m) n k + τ m n m + b n := by
  intro n n' k l m committer
  have a := sound l m n n' k ⟨(fun x => (x.1.2, x.2.2)) <$> committer.1, (Games.queryBound_map ..).2 committer.2⟩
  have c := ties m n n' m ⟨(fun x => ((x.1.2.1, x.1.1), ⟨sendAll ((List.finRange m).map fun i => (i, x.2.1 i)), by simpa using sendAll_bound n' ((List.finRange m).map fun i => (i, x.2.1 i))⟩)) <$> committer.1, (Games.queryBound_map ..).2 committer.2⟩
  have d := stable (n + n') ((fun _ => ()) <$> committer.1) ((Games.queryBound_map ..).2 (wider _ committer.2 (Nat.le_add_right ..)))
  refine le_trans ?_ (add_le_add (add_le_add a c) d)
  unfold Prob
  rw [← MeasureTheory.lintegral_add_left (measurable _ _), ← MeasureTheory.lintegral_add_right _ (measurable _ _)]
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [RandomizedAlgorithm.run_bind, Steps.logged_map, PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  refine three _ fun ⟨⟨⟨M, C, named⟩, comparison, A⟩, Q⟩ => ?_
  simp only [Function.comp, sendAll_run, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; · exact (at_most_one ..).trans (le_add_right le_add_self)
  split; · exact (at_most_one ..).trans le_add_self
  rename_i tie same
  refine le_add_right (le_add_right (Picked.bind_le _ fun run => ?_))
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨Q', pre, told, i, tied, ⟨pp', r', proof, opening⟩, mem, no⟩ := won
  refine (if_pos ⟨_, mem, rfl, fun right => no fun named => ?_⟩).ge
  obtain ⟨formed, w, g, hw, hg, holds⟩ := right named
  obtain ⟨W, a, W', b, eq⟩ : ∃ W ∈ X none (C i) Q, ∃ W' ∈ X (comparison i).1.compared M Q, sameWeightsRelation.IsValid (comparison i).1.compared W W' (comparison i).2.2.1 :=
    by_contra fun k => tie ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange i)), mem_filterM (fun i => (comparison i).accepted (C i) M) h _ tied, k⟩
  obtain ⟨rfl, -⟩ := one _ _ _ _ _ (own _ _ _ hw) _ a
  have e : (X · M Q') = (X · M Q) := by_contra fun k => same ⟨M, Q', pre, told, k⟩
  exact ⟨formed, w, g, hw, hg, holds, W', (congrFun e _).trans b, eq⟩

open Proofs.Core Proofs.Extra in
theorem _root_.Proved.sameWeightsProofsAreSound : delta% Statements.Goal.sameWeightsProofsAreSound :=
  ⟨modelExtractor, safeguardExtractor, extractor, flashProveBindsAndIsSound, scoresAlone, own_extracted, ties, Equal.stable,
    whole (τ := fun m n k => errorForManyCommitments m n (2 * k)) (fun _ _ => soundAtSites) own_extracted (fun _ => tiesAtSites) Equal.stable fun _ _ _ _ _ a _ b => (mem_extractor.1 a).one (mem_extractor.1 b),
    late, fun _ _ _ _ _ a _ b => (mem_extractor.1 a).one (mem_extractor.1 b), binds⟩

end Proofs.Further.Reference
