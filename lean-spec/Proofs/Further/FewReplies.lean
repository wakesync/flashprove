-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Spec
import Proofs.Extra.Decoding
import Proofs.Extra.FewReplies
import Proofs.Goals.ExtraFewReplies

/-! An accepted reply is one of few, for proofs under any parameters. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Further.Few
open Statements MeasureTheory Finset KL Proofs.Extra.FewReplies Proofs.Core

theorem carried_eq {r : ProofRequest} {x y : Eval.Request} (a : r.Carries x) (b : r.Carries y) : x = y := by
  have e {z : Eval.Request} (c : r.Carries z) : Eval.Request.ofWire (Ends.request (r.score :: r.prompt) r.output) = z := by
    have some : (encode { families := [] } { z with bits := [] }).output ≠ [] := by have := c.1; rw [c.2] at this; exact this
    have k := (Eval.ofWire_toWire (spec := { families := [] }) (r := z) (bits := []) some).1
    rw [← Proofs.Tie.words_eq some] at k
    rw [c.2]; exact k
  exact (e a).symm.trans (e b)

theorem close_of_score {C Q} {π : AnyProof flashProveTranslator} (k : π.MeetsScore modelExtractor C Q) {r} (carries : π.request.Carries r) (warm : r.temperature = 256) {a} (level : a ∈ r.score.sum_level) :
    ∃ w, let W := π.parameters.translated.weights w; let R := π.parameters.onTensors.run W
      W ∈ modelExtractor C Q ∧ π.parameters.onTensors.IsModel W ∧ (r.prompt ≠ [] ∧ ∀ u ∈ r.prompt, u < R.vocab) ∧ r.reply ∈ closeReplies R (Eval.noiseNumber r.seed) r.prompt r.reply.length a := by
  obtain ⟨pp, y, proof, opening⟩ := π
  obtain ⟨-, w, e, -, x, c, well, met, none⟩ := k
  obtain rfl := carried_eq c carries
  obtain ⟨-, -, -, ⟨member, -⟩, -, -, standard⟩ := Proved.iopMatchesSpec pp
  obtain ⟨D, rule⟩ : ∃ D, pp.onTensors.IsRule D := by_contra fun no => by rw [none no] at level; cases level
  exact ⟨w, e, member w, ⟨well.1, fun u m => well.2.2.1 u (List.mem_append_left _ m)⟩,
    close_of_meets (standard D rule) ⟨well.1, well.2.1, well.2.2.1, nofun, well.2.2.2.2⟩ (met D rule) warm level⟩

theorem _root_.Proved.acceptedOutputIsOneOfFew : delta% Statements.Goal.acceptedOutputIsOneOfFew := by
  refine ⟨modelExtractor, safeguardExtractor, flashProveBindsAndIsSound, fun Λ L s n n' k committer => ?_⟩
  have d := Proofs.Extra.FewReplies.drawn
  generalize 2 ^ 256 - 1 = top at d ⊢
  refine le_trans ?_ (add_le_add (Proofs.Extra.scoresAlone n n' k ⟨committer.1 >>= fun x => pure (x.1, ⟨.sample top fun y => (x.2.2.2 y).1, fun y => (x.2.2.2 y).2⟩),
    bound_map _ committer.2⟩) le_rfl)
  generalize hδ : permissiveShare .. = δ
  have c : δ = ∫⁻ _, δ ∂Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure := by simp
  rw [Prob, Prob, c, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun h => ?_
  simp only [log_map, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine (KL.Ends.bind_le (δ := fun _ => δ) ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl)
  rintro ⟨⟨C, spec, text, adversary⟩, Q⟩
  let S := spec.onTensors flashProveTranslator.read
  let Poor (seed : ℕ) := ∃ R ∈ (modelExtractor C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab) ∧ ∃ a ∈ [4, 8, 16, 32, 64], ∃ m,
    text.length + m ≤ L ∧ 2 ^ s * replyBound m a ≤ (closeReplies R (Eval.noiseNumber seed) text m a).ncard
  have split : (AdaptiveAdversary.sample top fun y => (adversary y).1).run (fun π : AnyProof flashProveTranslator => π.accepted C) =
      (RandomizedAlgorithm.sample top fun d => .done d.val) >>= fun seed => (adversary seed).1.run (fun π => π.accepted C) := rfl
  dsimp only
  rw [split, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine (bind_le {seed | Poor seed} fun seed good => outer_bind_le _ fun run => ?_).trans (add_le_add le_rfl ?_)
  · simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split; swap; · exact bot_le
    rename_i k
    obtain ⟨π, m, ⟨rfl, among⟩, r, carries, ⟨rfl, rfl, warm, short⟩, a, level, listed, wrong⟩ := k
    refine le_of_eq (if_pos ⟨_, m, rfl, fun meets => ?_⟩).symm
    obtain ⟨w, e, member, well, close⟩ := close_of_score meets carries warm level
    exact wrong ⟨_, e, member, close, not_le.1 fun many => good ⟨_, Option.mem_map_of_mem _ e, among w e, well, a, listed, _, List.length_append ▸ short, many⟩⟩
  rw [d, ← hδ]
  by_cases some : ∃ R ∈ (modelExtractor C Q).map S.run, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab)
  · obtain ⟨R, a, mem, ok⟩ := some
    refine le_iSup₂_of_le R mem (le_iSup₂_of_le text ok (ENNReal.div_le_div_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun seed p => ?_) (Set.toFinite _))) _))
    obtain ⟨R', a', -, -, k⟩ := p
    rw [Option.mem_unique a' a] at k; exact k
  · rw [show {seed : Fin (2 ^ 256) | Poor seed} = ∅ from Set.eq_empty_of_forall_notMem fun seed ⟨R, a, b, c, _⟩ => some ⟨R, a, b, c⟩]
    simp

theorem _root_.Proved.soundChecksAcceptOneOfFew : delta% Statements.Goal.soundChecksAcceptOneOfFew := by
  intro Cs Sub check request Λ D standard extract ε sound L s n n' k committer
  have d := Proofs.Extra.FewReplies.drawn
  generalize 2 ^ 256 - 1 = top at d ⊢
  refine le_trans ?_ (add_le_add (sound n n' k ⟨committer.1 >>= fun x => pure (x.1, ⟨.sample top fun y => (x.2.2 y).1, fun y => (x.2.2 y).2⟩),
    bound_map _ committer.2⟩) le_rfl)
  generalize hδ : permissiveShare .. = δ
  have c : δ = ∫⁻ _, δ ∂Measure.infinitePi fun _ : BitString => (PMF.uniformOfFintype Digest).toMeasure := by simp
  rw [Prob, Prob, c, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun h => ?_
  simp only [log_map, bind_assoc, pure_bind, RandomizedAlgorithm.run_bind]
  refine (KL.Ends.bind_le (δ := fun _ => δ) ?_).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl)
  rintro ⟨⟨C, text, adversary⟩, Q⟩
  let Poor (seed : ℕ) := ∃ R ∈ extract C Q, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab) ∧ ∃ a ∈ [4, 8, 16, 32, 64], ∃ m,
    text.length + m ≤ L ∧ 2 ^ s * replyBound m a ≤ (closeReplies R (Eval.noiseNumber seed) text m a).ncard
  have split : (AdaptiveAdversary.sample top fun y => (adversary y).1).run (check C) =
      (RandomizedAlgorithm.sample top fun d => .done d.val) >>= fun seed => (adversary seed).1.run (check C) := rfl
  dsimp only
  rw [split, RandomizedAlgorithm.run_bind, PMF.bind_bind]
  refine (bind_le {seed | Poor seed} fun seed good => outer_bind_le _ fun run => ?_).trans (add_le_add le_rfl ?_)
  · simp only [RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split; swap; · exact bot_le
    rename_i k
    obtain ⟨x, m, ⟨rfl, rfl, warm, short⟩, a, level, among, wrong⟩ := k
    refine le_of_eq (if_pos ⟨_, m, rfl, fun ⟨R, e, mem, well, meets⟩ => wrong ⟨R, e, close_of_meets standard well meets warm level, not_le.1 fun many =>
      good ⟨R, e, mem, ⟨well.1, fun u m => well.2.2.1 u (List.mem_append_left _ m)⟩, a, among, _, List.length_append ▸ short, many⟩⟩⟩).symm
  rw [d, ← hδ]
  by_cases some : ∃ R ∈ extract C Q, R ∈ Λ ∧ (text ≠ [] ∧ ∀ a ∈ text, a < R.vocab)
  · obtain ⟨R, a, mem, ok⟩ := some
    refine le_iSup₂_of_le R mem (le_iSup₂_of_le text ok (ENNReal.div_le_div_right (Nat.cast_le.2 (Set.ncard_le_ncard (fun seed p => ?_) (Set.toFinite _))) _))
    obtain ⟨R', a', -, -, k⟩ := p
    rw [Option.mem_unique a' a] at k; exact k
  · rw [show {seed : Fin (2 ^ 256) | Poor seed} = ∅ from Set.eq_empty_of_forall_notMem fun seed ⟨R, a, b, c, _⟩ => some ⟨R, a, b, c⟩]
    simp

end Proofs.Further.Few
