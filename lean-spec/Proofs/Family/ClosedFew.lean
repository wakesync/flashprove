-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Closed.Scores

/-! Few outputs, with any extractor that keeps the tensors of weights. -/

set_option exponentiation.threshold 400
set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal Proofs.Conditions
namespace Proofs.Closed
open Statements MeasureTheory Proofs.Front Proofs.Core Proofs.Picked Proofs.Extra.Sharp Proofs.Steps Proofs.Extra.Transport Proofs.Extra.FewReplies
open KL.Final.Once.Proof (Kin)

open KL in
/-- With one extractor for the weights, at any protocol of the model class that the committer names. -/
theorem oneOfFewKept {ι : Type} {c : ι → Closed} (kin : Kindred c) {E : TensorExtractor} (one : ∀ i C Q w, (c i).separated.weights w ∈ (c i).tensors false C Q → (c i).separated.weights w ∈ E C Q) (Λ : Set Eval.Run) (L s n n' k : ℕ)
    (committer : Bounded n (Commitment × Statements.Spec × List ℕ × ((seed : ℕ) → {a : AdaptiveAdversary (Sent c) Bool // a.Bound n' k}))) :
    Prob (do
        let ((C, spec, prompt, adversary), Q) ← committer.val.withTrace
        let seed ← RandomizedAlgorithm.sample (2 ^ 256 - 1) fun draw => .done draw.val
        let run ← (adversary seed).val.run (·.accepted C)
        let S := spec.onTensors tensorReaders
        pure (∃ π, (π, true) ∈ run ∧ ((c π.1).spec = spec ∧ ∀ w, let W := (c π.1).separated.weights w; W ∈ E C Q → S.run W ∈ Λ) ∧
          ∃ r, π.2.1.Carries r ∧ (r.prompt = prompt ∧ r.seed = seed ∧ r.temperature = 256 ∧ r.text.length ≤ L) ∧
          ∃ a ∈ r.score.sum_level, a ∈ [4, 8, 16, 32, 64] ∧ ¬ ∃ W ∈ E C Q, S.IsModel W ∧ let m := r.reply.length
            let close := closeReplies (S.run W) (Eval.noiseNumber seed) prompt m a
            r.reply ∈ close ∧ close.ncard < 2 ^ s * replyBound m a))
      {won | won} ≤ errorForAnyProtocol (n + n') k + permissiveShare Λ L s Eval.noiseNumber := by
  have d := Proofs.Extra.FewReplies.drawn
  generalize 2 ^ 256 - 1 = top at d ⊢
  refine le_trans ?_ (add_le_add (scoresAreSoundAlone kin n n' k ⟨committer.1 >>= fun x => pure (x.1, ⟨.sample top fun y => (x.2.2.2 y).1, fun y => (x.2.2.2 y).2⟩),
    bound_map _ committer.2⟩) le_rfl)
  generalize hδ : permissiveShare .. = δ
  have u : δ = ∫⁻ _, δ ∂Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure := by simp
  rw [Prob, Prob, u, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun h => ?_
  simp only [Proofs.Extra.FewReplies.log_map, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine (KL.Ends.bind_le (δ := fun _ => δ) ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl)
  rintro ⟨⟨C, spec, text, adversary⟩, Q⟩
  let S := spec.onTensors tensorReaders
  let Poor (seed : ℕ) := ∃ R ∈ (E C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab) ∧ ∃ a ∈ [4, 8, 16, 32, 64], ∃ m,
    text.length + m ≤ L ∧ 2 ^ s * replyBound m a ≤ (closeReplies R (Eval.noiseNumber seed) text m a).ncard
  have split : (AdaptiveAdversary.sample top fun y => (adversary y).1).run (fun π : Sent c => π.accepted C) =
      (RandomizedAlgorithm.sample top fun d => .done d.val) >>= fun seed => (adversary seed).1.run (fun π => π.accepted C) := rfl
  dsimp only
  rw [split, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine (Proofs.Extra.FewReplies.bind_le {seed | Poor seed} fun seed good => outer_bind_le _ fun run => ?_).trans (add_le_add le_rfl ?_)
  · simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split; swap; · exact bot_le
    rename_i k
    obtain ⟨π, m, ⟨rfl, among⟩, r, carries, ⟨rfl, rfl, warm, short⟩, a, level, listed, wrong⟩ := k
    refine le_of_eq (if_pos ⟨_, m, rfl, ?_⟩).symm
    rintro ⟨-, w, e, -, x, y, well, met, none⟩
    obtain rfl := Further.Few.carried_eq y carries
    obtain ⟨-, -, member, standard⟩ := tells (c π.1)
    obtain ⟨D, rule⟩ : ∃ D, (c π.1).onTensors.IsRule D := by_contra fun no => by rw [none no] at level; cases level
    replace e := one _ _ _ w e
    exact wrong ⟨_, e, member w, close_of_meets (standard D rule) ⟨well.1, well.2.1, well.2.2.1, nofun, well.2.2.2.2⟩ (met D rule) warm level, not_le.1 fun many =>
      good ⟨_, Option.mem_map_of_mem _ e, among w e, ⟨well.1, fun u m => well.2.2.1 u (List.mem_append_left _ m)⟩, a, listed, _, List.length_append ▸ short, many⟩⟩
  rw [d, ← hδ]
  by_cases some : ∃ R ∈ (E C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab)
  · obtain ⟨R, a, mem, ok⟩ := some
    refine le_iSup₂_of_le R mem (le_iSup₂_of_le text ok (ENNReal.div_le_div_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun seed p => ?_) (Set.toFinite _))) _))
    obtain ⟨R', a', -, -, k⟩ := p
    rw [Option.mem_unique a' a] at k; exact k
  · rw [show {seed : Fin (2 ^ 256) | Poor seed} = ∅ from Set.eq_empty_of_forall_notMem fun seed ⟨R, a, b, c, _⟩ => some ⟨R, a, b, c⟩]
    simp

end Proofs.Closed

