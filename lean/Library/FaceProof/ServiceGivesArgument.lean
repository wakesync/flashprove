-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ServiceGivesArgument.lean: the proofs of Face/ServiceGivesArgument.lean.
-/
import FaceProof.ProofServiceArgument
import VerifiableInference.ManyProofs

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.Proof
open AtEveryRequest ManyProofsKit

theorem soundForWith_mono {system : ArgumentSystem} {extractor : Commitment → QueryLog → Option system.Weights}
    {claim claim' : system.Weights → List Token → List Token → Prop} {ε : ℕ → ℝ≥0∞}
    (sound : SoundForWith system extractor claim ε) (weaker : ∀ weights prompt output, claim weights prompt output → claim' weights prompt output) :
    SoundForWith system extractor claim' ε := fun cq pq State committer hc prover hp => by
  refine le_trans (MeasureTheory.lintegral_mono fun hash => ?_) (sound cq pq State committer hc prover hp)
  refine PMF.toOuterMeasure_mono _ ?_
  rintro ⟨e, p, o, a⟩ ⟨⟨ha, hn⟩, -⟩
  exact ⟨ha, fun ⟨w, hw, r⟩ => hn ⟨w, hw, weaker w p o r⟩⟩

theorem soundAndBinding_of {system : ArgumentSystem} {extractor : Commitment → QueryLog → Option system.Weights} {ε : ℕ → ℝ≥0∞}
    (sound : SoundForWith system extractor system.IsModelOutput ε) (binds : BindsWith system extractor ε) : SoundAndBinding system ε :=
  ⟨extractor, fun cq pq State committer hc => ⟨sound cq pq State committer hc, binds cq pq State committer hc⟩⟩

/-- Every honest proof of this request is accepted. -/
def Yes (system : ArgumentSystem) (weights : system.Weights) (prompt output : List Token) : Prop :=
  ∀ hash : Hash, ∀ randomness ∈ (system.sampleCommitmentRandomness.run hash).support,
    ∀ proof ∈ ((system.prove weights randomness prompt output).run hash).support,
      system.accepts hash ((system.commit weights randomness).evaluate hash) prompt output proof = true

theorem completeOn_zero {system : ArgumentSystem} {domain : system.Weights → List Token → List Token → Prop}
    (yes : ∀ weights prompt output, domain weights prompt output → system.IsModelOutput weights prompt output → Yes system weights prompt output) :
    CompleteOn system domain 0 := by
  intro weights prompt output inside isOutput
  refine le_of_eq ((MeasureTheory.lintegral_congr fun hash => ?_).trans MeasureTheory.lintegral_zero)
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun answer mem bad => ?_)
  have mem : answer ∈ (RandomizedOracleAlgorithm.run hash (system.sampleCommitmentRandomness.bind fun randomness =>
      (system.commit weights randomness).asExperimentStep.bind fun commitment => (system.prove weights randomness prompt output).bind fun proof =>
        (system.verify commitment prompt output proof).asExperimentStep)).support := mem
  rw [run_bind, PMF.mem_support_bind_iff] at mem
  obtain ⟨randomness, sampled, mem⟩ := mem
  rw [run_bind, run_step, PMF.pure_bind, run_bind, PMF.mem_support_bind_iff] at mem
  obtain ⟨proof, proved, mem⟩ := mem
  rw [run_step, PMF.mem_support_pure_iff] at mem
  have accepted := yes weights prompt output inside isOutput hash randomness sampled proof proved
  exact Bool.false_ne_true ((show answer = false from bad).symm.trans (mem.trans accepted))

/-! ## Many outputs for one prompt -/

theorem modelOutput_unique {system : ArgumentSystem} {weights : system.Weights} {prompt first second : List Token}
    (length : first.length = second.length) (one : system.IsModelOutput weights prompt first) (two : system.IsModelOutput weights prompt second) :
    first = second := by
  have upTo : ∀ n ≤ first.length, first.take n = second.take n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro le
        have a := one n le
        have b := two n (length ▸ le)
        rw [ih (Nat.le_of_succ_le le), b] at a
        rw [List.take_succ_eq_append_getElem le, List.take_succ_eq_append_getElem (length ▸ le), ih (Nat.le_of_succ_le le), Option.some.inj a]
  have := upTo first.length le_rfl
  rwa [List.take_length, length, List.take_length] at this

theorem mem_log {α : Type} (hash : Hash) : ∀ (a : RandomizedOracleAlgorithm α) (y : α × QueryLog), y ∈ (a.withQueryLog.run hash).support → y.1 ∈ (a.run hash).support
  | .done _, _, mem => (PMF.mem_support_pure_iff _ _).2 (congrArg Prod.fst ((PMF.mem_support_pure_iff _ _).1 mem))
  | .query input next, y, mem => by
    have mem : y ∈ (RandomizedOracleAlgorithm.run hash ((next (hash input)).withQueryLog.bind fun rest => .done (rest.1, (input, hash input) :: rest.2))).support := mem
    rw [run_bind, PMF.mem_support_bind_iff] at mem
    obtain ⟨rest, inner, mem⟩ := mem
    rw [(PMF.mem_support_pure_iff _ _).1 mem]
    exact mem_log hash (next (hash input)) rest inner
  | .sample bound next, y, mem => by
    obtain ⟨draw, drawn, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    exact (PMF.mem_support_bind_iff _ _ _).2 ⟨draw, drawn, mem_log hash (next draw) y mem⟩

theorem oracle_univ : uniformRandomOracle Set.univ = 1 := by
  unfold uniformRandomOracle
  exact MeasureTheory.measure_univ

theorem qb_step_done {α β : Type} {a : RandomizedOracleAlgorithm α} {n : ℕ} (q : a.QueryBound n) (f : α → β) : (a.bind fun x => .done (f x)).QueryBound n :=
  qb_bind (n := 0) q fun _ => trivial

theorem soundnessError_ge {system : ArgumentSystem} {relation : system.Weights → List Token → List Token → Prop} {ε : ℕ → ℝ≥0∞} {budget : ℕ}
    (sound : SoundFor system relation ε) (within : WithinBudget system budget)
    (weights : system.Weights) (prompt : List Token) (only : ∀ w output, relation w prompt output → system.IsModelOutput w prompt output) (outputs : Finset (List Token)) (length : ℕ) (lengths : ∀ output ∈ outputs, output.length = length)
    (yes : ∀ output ∈ outputs, Yes system weights prompt output) :
    (outputs.card : ℝ≥0∞) ≤ outputs.card * ε budget + 1 := by
  classical
  obtain ⟨extractor, sound⟩ := sound
  obtain ⟨s, c, p, le, hs, hc, hp⟩ := within
  let committer : RandomizedOracleAlgorithm (Commitment × system.CommitmentRandomness) :=
    system.sampleCommitmentRandomness.bind fun r => (system.commit weights r).asExperimentStep.bind fun k => .done (k, r)
  have bound : committer.QueryBound (budget - p) :=
    qb_mono (by omega) (qb_bind hs fun r => qb_step_done (hc weights r) _)
  let prover (output : List Token) (r : system.CommitmentRandomness) : RandomizedOracleAlgorithm (List Token × List Token × system.Proof) :=
    (system.prove weights r prompt output).bind fun proof => .done (prompt, output, proof)
  let isOutput (output : List Token) : Set ((Commitment × system.CommitmentRandomness) × QueryLog) :=
    {made | ∃ w, extractor made.1.1 made.2 = some w ∧ system.IsModelOutput w prompt output}
  have each : ∀ output ∈ outputs, Prob committer.withQueryLog (isOutput output)ᶜ ≤ ε budget := fun output mem => by
    have h := sound (budget - p) p _ committer bound (prover output) fun r => qb_step_done (hp weights r prompt output) _
    rw [Nat.sub_add_cancel (by omega)] at h
    refine le_trans (MeasureTheory.lintegral_mono fun hash => ?_) h
    show eventProbability (committer.withQueryLog.run hash) _ ≤ eventProbability (RandomizedOracleAlgorithm.run hash (committer.withQueryLog.bind fun made =>
      (prover output made.1.2).bind fun sent => (system.verify made.1.1 sent.1 sent.2.1 sent.2.2).asExperimentStep.bind fun accepted =>
        .done (extractor made.1.1 made.2, sent.1, sent.2.1, accepted))) _
    rw [run_bind]
    unfold eventProbability
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun made => ?_
    by_cases zero : committer.withQueryLog.run hash made = 0
    · exact le_trans (Set.indicator_le_self _ _ _) (zero.le.trans zero_le)
    by_cases bad : made ∈ (isOutput output)ᶜ
    swap
    · rw [Set.indicator_of_notMem bad]; exact zero_le
    rw [Set.indicator_of_mem bad]
    refine le_of_eq (Eq.symm ((congrArg _ ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun result mem' => ?_)).trans (mul_one _)))
    have honest := mem_log hash committer made ((PMF.mem_support_iff _ _).2 zero)
    rw [run_bind, PMF.mem_support_bind_iff] at honest
    obtain ⟨r, sampled, honest⟩ := honest
    rw [run_bind, run_step, PMF.pure_bind] at honest
    have is : made.1 = ((system.commit weights r).evaluate hash, r) := (PMF.mem_support_pure_iff _ _).1 honest
    rw [run_bind, PMF.mem_support_bind_iff] at mem'
    obtain ⟨sent, proved, mem'⟩ := mem'
    rw [run_bind, PMF.mem_support_bind_iff] at proved
    obtain ⟨proof, proved, same⟩ := proved
    obtain rfl : sent = (prompt, output, proof) := (PMF.mem_support_pure_iff _ _).1 same
    rw [run_bind, run_step, PMF.pure_bind] at mem'
    rw [(PMF.mem_support_pure_iff _ _).1 mem']
    rw [is] at proved
    refine ⟨?_, fun ⟨w, e, holds⟩ => bad ⟨w, e, only w output holds⟩⟩
    rw [is]
    exact yes output mem hash r sampled proof proved
  have atHash : ∀ hash : Hash, (outputs.card : ℝ≥0∞) ≤ ∑ output ∈ outputs, eventProbability (committer.withQueryLog.run hash) (isOutput output)ᶜ + 1 := fun hash => by
    set law := committer.withQueryLog.run hash
    have total : ∑' made, law made = 1 := law.tsum_coe
    calc (outputs.card : ℝ≥0∞) = ∑' made, law made * outputs.card := by rw [ENNReal.tsum_mul_right, total, one_mul]
      _ ≤ ∑' made, (∑ output ∈ outputs, (isOutput output)ᶜ.indicator law made + law made) := ENNReal.tsum_le_tsum fun made => by
        have few : (outputs.filter fun output => made ∈ isOutput output).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
          obtain ⟨ha, w, e, one⟩ := Finset.mem_filter.1 ha
          obtain ⟨hb, w', e', two⟩ := Finset.mem_filter.1 hb
          obtain rfl := Option.some.inj (e.symm.trans e')
          exact modelOutput_unique ((lengths a ha).trans (lengths b hb).symm) one two
        have split := Finset.card_filter_add_card_filter_not (s := outputs) fun output => made ∈ isOutput output
        have sum : ∑ output ∈ outputs, (isOutput output)ᶜ.indicator law made = (outputs.filter fun output => ¬ made ∈ isOutput output).card * law made := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          exact Finset.sum_congr rfl fun output _ => by by_cases h : made ∈ isOutput output <;> simp [h]
        rw [sum, ← add_one_mul, mul_comm]
        refine mul_le_mul_left ?_ _
        exact_mod_cast (by omega)
      _ = _ := by
        rw [ENNReal.tsum_add, total, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        simp only [eventProbability, PMF.toOuterMeasure_apply]
  calc (outputs.card : ℝ≥0∞) = ∫⁻ _ : Hash, (outputs.card : ℝ≥0∞) ∂uniformRandomOracle := by
        rw [MeasureTheory.lintegral_const, oracle_univ, mul_one]
    _ ≤ ∫⁻ hash, (∑ output ∈ outputs, eventProbability (committer.withQueryLog.run hash) (isOutput output)ᶜ + 1) ∂uniformRandomOracle :=
        MeasureTheory.lintegral_mono atHash
    _ = ∑ output ∈ outputs, Prob committer.withQueryLog (isOutput output)ᶜ + 1 := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_finsetSum _ fun _ _ => measurable_eventProbability_run _ _,
          MeasureTheory.lintegral_const, oracle_univ, mul_one]
        rfl
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ each

end VerifiableInference.Proof
