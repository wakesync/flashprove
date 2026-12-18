-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.TwinsLemmas
import Proofs.Closed.TwinSound
import Proofs.Family.PublishedGamesBridge
/-! Requests under a reference commitment: from several commitments to weights, and back to one. -/
set_option autoImplicit false
set_option maxRecDepth 20000
noncomputable section
open scoped ENNReal Classical
namespace Statements.Bridge
open Proofs Proofs.Picked Proofs.Extra.Equal Proofs.Further.Reference
/-- A check behind further checks, whose submissions come with the commitments. -/
theorem behindMany {Cs Ct M M' St : Type} {j n n' k} {check : Cs → M → DeterministicAlgorithm Bool} {tie : Ct → M' → DeterministicAlgorithm Bool} {R : Cs → Trace → M → Prop} {R' : Ct → Trace → M' → Prop} {ε τ}
    (a : RarelyFooledRepeatedly check (fun C Q m yes => yes = true ∧ ¬R C Q m) ε) (b : RarelyFooledRepeatedly tie (fun C Q m yes => yes = true ∧ ¬R' C Q m) τ)
    (first : Bounded n St) (c : St → Cs) (d : St → Fin j → Ct × M') (A : St → {a : AdaptiveAdversary M Bool // a.Bound n' k}) {Won : St → Trace → List (Fin j) → List (M × Bool) → Prop}
    (won : ∀ st Q linked run, (∀ i ∈ linked, R' (d st i).1 Q (d st i).2) → Won st Q linked run → ∃ x ∈ run, x.2 = true ∧ ¬ R (c st) Q x.1) : Prob (do
      let y ← first.1.withTrace
      let linked ← ((List.finRange j).filterM fun i => tie (d y.1 i).1 (d y.1 i).2).toRandomized
      let run ← (A y.1).1.run (check (c y.1))
      pure (Won y.1 y.2 linked run)) {won | won} ≤ ε (n + n') k + j * τ (n + n') 1 := by
  replace a := a n n' k ⟨(fun x => (c x, A x)) <$> first.1, (Games.queryBound_map ..).2 first.2⟩
  replace b (i : Fin j) := b n n' 1 ⟨(fun x => ((d x i).1, ⟨sendAll [(d x i).2], sendAll_bound n' _⟩)) <$> first.1, (Games.queryBound_map ..).2 first.2⟩
  have all := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => b i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  refine le_trans ?_ (add_le_add a all)
  unfold Prob
  rw [← MeasureTheory.lintegral_finset_sum _ fun _ _ => measurable _ _, ← MeasureTheory.lintegral_add_left (measurable _ _)]
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [RandomizedAlgorithm.run_bind, Steps.logged_map, PMF.bind_map, PMF.toOuterMeasure_bind_apply (p := RandomizedAlgorithm.run h first.1.withTrace)]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ⟨st, Q⟩ => ?_
  rw [← Finset.mul_sum, ← mul_add]; refine mul_le_mul' le_rfl ?_
  simp only [Function.comp, sendAll_run, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  by_cases bad : ∃ i, (tie (d st i).1 (d st i).2).evaluate h = true ∧ ¬R' (d st i).1 Q (d st i).2
  · obtain ⟨i, bad⟩ := bad
    refine (at_most_one ..).trans (le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))))
    exact (if_pos ⟨_, .head _, bad⟩).ge
  refine le_add_right (bind_le _ fun run => ?_)
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  next k => exact (if_pos (won st Q _ run (fun i m => by_contra fun no => bad ⟨i, mem_filterM (fun i => tie (d st i).1 (d st i).2) h _ m, no⟩) k)).ge
variable {T : ExplicitSameWeights} {P : HolographicProtocol} {s : KL.Dsl.Spec} {E X : Commitment → Trace → Option KL.Eval.LanguageModel} {E' : Commitment → Trace → Option KL.Eval.ConstraintSet}
attribute [local irreducible] Prob decides RarelyFooledRepeatedly ExplicitSameWeights.accepts Surface.ExplicitSameWeights.accepts HolographicProtocol.checkAll Surface.HolographicIOP.checkAll in
theorem underReference (tie : RarelyFooledRepeatedly (fun (C, M) => T.accepts C M) (fun (C, M) Q _ accepted => accepted ∧ ¬ ∃ N ∈ X M Q, N ∈ E C Q) (errorForManyCommitments 1))
    (sites : ∀ j, RarelyFooledRepeatedly (fun (x : (Fin j → Commitment) × Commitment) (m : Fin j × ProofRequest × P.Proof × Bytes) => decides (P.checkAll (x.1 m.1) x.2 m.2.1 m.2.2.1 m.2.2.2))
      (fun x Q m y => y = true ∧ ¬ ∃ M ∈ E (x.1 m.1) Q, ∃ B ∈ E' x.2 Q, ∃ z, encode s z = m.2.1 ∧ classRelation.Holds s M B z) (errorForManyCommitments (1 + j))) :
    T.slim.IsKnowledgeSoundForRequests P.slim s X E' Surface.knowledgeErrorUnderReference := fun j tC tP k A => by
  let m (C' : Commitment) (x : Fin j × ProofRequest × P.slim.Proof × Surface.SlotProof) : Fin j × ProofRequest × P.Proof × Bytes := (x.1, x.2.1, oldProof (x.2.2.1.old C' x.2.2.2.1), x.2.2.2.2)
  let bad (C₀ C' tr r) := ¬ ∃ M ∈ X C₀ tr, ∃ B ∈ E' C' tr, ∃ x, encode s x = r ∧ classRelation.Holds s M B x
  have := behindMany (tie := fun C : Commitment × Commitment => T.accepts C.1 C.2) (R' := fun C Q _ => ∃ N ∈ X C.2 Q, N ∈ E C.1 Q) (sites j) tie (A.firstStage ()) (fun y => (y.1.2.1, y.1.2.2.2)) (fun y i => ((y.1.2.1 i, y.1.1), T.oldProof ((y.1.2.2.1 i).old y.1.1)))
    (fun y => ⟨(A.secondStage y.2).1.old (m y.1.2.2.2), (bound_old _).2 (A.secondStage y.2).2⟩) (Won := fun y Q linked run => ∃ x, (x, true) ∈ run ∧ x.1 ∈ linked ∧ bad y.1.1 y.1.2.2.2 Q x.2.1)
    fun _ _ _ _ good ⟨x, u, v, no⟩ => ⟨_, u, rfl, fun ⟨M, a, b⟩ => let ⟨N, c, d⟩ := good _ v; no ⟨M, Option.mem_unique d a ▸ c, b⟩⟩
  rw [Surface.knowledgeErrorUnderReference, Games2.many_eq, Games2.many_eq, Nat.add_comm j]
  refine le_of_eq_of_le (congrArg (Prob · _) (bind_congr fun (((C₀, C, π₀, C'), st), tr) => ?_)) this
  simp only [accepts_eq, run_old, bind_map_left, Surface.lift_eq]
  refine bind_congr fun linked => ?_
  congr 1
  · congr 1; funext (_, _, _, _, _); exact congrArg decides (checkAll_slim ..)
  funext l
  refine congrArg pure (propext ⟨fun ⟨i, a, r, rest, b, c⟩ => ⟨m C' (i, r, rest), List.mem_map_of_mem (f := Prod.map (m C') id) b, a, c⟩, fun ⟨x, a, b, c⟩ => ?_⟩)
  obtain ⟨⟨⟨i, r, rest⟩, _⟩, a, ⟨⟩⟩ := List.mem_map.1 a; exact ⟨i, b, r, rest, a, c⟩
theorem under_one : Surface.knowledgeErrorUnderReference 1 = knowledgeErrorUnderReference := by
  funext a b k; simp [Surface.knowledgeErrorUnderReference, knowledgeErrorUnderReference, knowledgeErrorForMany]
/-- One commitment to weights, whose same-weights proof is checked with each request. -/
theorem underReference_back {ε} (z : T.slim.IsKnowledgeSoundForRequests P.slim s X E' ε) : T.KnowledgeSoundForRequests P s X E' (ε 1) := fun tC tP k A => by
  let m (x : ProofRequest × P.Proof × Bytes) : Fin 1 × ProofRequest × P.slim.Proof × Surface.SlotProof := (0, x.1, (newProof x.2.1).new, x.2.1.2.2.slotString, x.2.2)
  let ok (C' : Commitment) (x : ProofRequest × P.Proof × Bytes) := x.2.1.2.2.safeguardCommitment = C'
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (z 1 tC tP k ⟨_, fun _ => ⟨(fun y => ((y.1.1.1, fun _ => y.1.1.2.1, fun _ => (T.newProof y.1.2).new, y.1.1.2.2), y.1.1.2.2, y.2)) <$> (A.committer ()).1, (Games.queryBound_map ..).2 (A.committer ()).2⟩,
    fun st => ⟨((A.prover st.2).1.new id).guarded (ok st.1) m, Surface.AdaptiveAdversary.guarded_bound ((bound_new id).2 (A.prover st.2).2)⟩⟩)
  simp only [trace_map, bind_map_left, RandomizedAlgorithm.run_bind]
  refine bind_le _ fun ((((C₀, C, C'), π₀), st), tr) => ?_
  have e (x : ProofRequest × P.Proof × Bytes) : decides (P.checkAll C C' x.1 x.2.1 x.2.2) = if ok C' x then decides (P.slim.checkAll C C' x.1 (m x).2.2.1 (m x).2.2.2) else pure false :=
    (congrArg decides ((checkAll_eq C C' x.1 (newProof x.2.1) x.2.2).symm.trans (Surface.checkAll_new ..))).trans (Surface.decides_guard.trans (by congr))
  simp only [Prod.map, id, Surface.lift_eq]
  erw [Surface.AdaptiveAdversary.guarded_submissions (v := fun x => decides (P.checkAll C C' x.1 x.2.1 x.2.2)) fun x => (e x).trans (by congr)]
  simp only [Prod.map, id, submissions_new, bind_map_left, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, Functor.map_map]
  have same {M} (B : AdaptiveAdversary M Bool) {f g : M → DeterministicAlgorithm Bool} (e : ∀ m, (f m).evaluate h = (g m).evaluate h) : (B.run f).run h = (B.run g).run h := by
    induction B with
    | stop => rfl
    | query _ _ ih => exact ih _
    | sample _ _ ih => exact congrArg (PMF.bind _) (funext ih)
    | send m _ ih => simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, e, ih]
  have replies {M} {f : M → DeterministicAlgorithm Bool} (B : AdaptiveAdversary M Bool) : ∀ l ∈ ((B.run f).run h).support, ∀ x ∈ l, x.2 = (f x.1).evaluate h := by
    induction B with
    | stop => rintro _ m; cases (PMF.mem_support_pure_iff ..).1 m; nofun
    | query _ _ ih => exact ih _
    | sample _ _ ih => exact fun l m => let ⟨x, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih x l m
    | send m _ ih =>
      simp only [AdaptiveAdversary.run, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, RandomizedAlgorithm.run_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
      rintro _ ⟨l, u, rfl⟩; exact List.forall_mem_cons.2 ⟨rfl, ih _ l u⟩
  cases t : (T.accepts C C₀ π₀).evaluate h
  · refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    rintro _ ⟨l, u, rfl⟩ ⟨r, π, o, y, -⟩
    have := replies _ l u _ y
    simp [t] at this
  have t' : (T.slim.accepts C C₀ (T.newProof π₀).new).evaluate h = true := by
    have := t; rw [show T.accepts C C₀ π₀ = _ from (accepts₁_eq C C₀ (T.newProof π₀)).symm, Surface.accepts_new] at this
    split at this; exacts [this, nomatch this]
  erw [same (A.prover st).1 (g := (fun x => decides (P.checkAll C C' x.1 x.2.1 x.2.2)) ∘ id) fun (r, π, o) => ?_]
  · erw [RandomizedAlgorithm.run_map, PMF.bind_map]
    simp only [PMF.toOuterMeasure_bind_apply]
    refine ENNReal.tsum_le_tsum fun run => ?_
    by_cases u : run ∈ (((A.prover st).1.run ((fun x => decides (P.checkAll C C' x.1 x.2.1 x.2.2)) ∘ id)).run h).support
    swap; · rw [(PMF.apply_eq_zero_iff ..).2 u, zero_mul]; exact zero_le
    refine mul_le_mul' le_rfl ?_
    simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
    split; swap; · exact zero_le
    next won =>
      obtain ⟨r, π, o, y, no⟩ := won
      have good : ok C' (r, π, o) := by
        have := replies _ run u _ y
        simp only [Function.comp, id, e (r, π, o)] at this; by_contra bad; rw [if_neg bad] at this; cases this
      refine (if_pos ⟨0, ?_, r, (m (r, π, o)).2.2, List.mem_map_of_mem (f := Prod.map m id) (a := ((r, π, o), true)) (List.mem_filter.2 ⟨List.mem_map_of_mem (f := Prod.map id id) y, @decide_eq_true _ (_) good⟩), no⟩).ge
      simp [List.finRange_succ, List.filterM, List.filterAuxM, t']
  · simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, t, Bool.true_and, Function.comp, id]
end Statements.Bridge
