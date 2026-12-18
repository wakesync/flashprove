-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FewReplies.lean: under ideal noise few replies are within a class, for all logits; without noise that fails. -/
import KL.Request
import FaceProof.IdealNoiseNumerals
import FaceProof.IdealNoiseEnds
namespace KL.Ends
open Finset FlashProve FlashProve.Final
variable (V : ℕ) (logits : List ℕ → Row) (source : ℕ → ℕ → ℕ) (T : ℕ) (text : List ℕ)
/-- The gap of a word after a text, with noise from any source of 32-bit numbers. -/
def gapFrom (word : ℕ) : ℤ := let noise v : ℤ := (noiseOfNumber 10 (source (text.length - 1) v) * T / 256 : ℕ)
  largest V fun v => logits text v - logits text word + (noise v - noise word + if v < word then 1 else 0)
/-- The replies of n words whose gaps, cut at the clip, add up to at most the limit. -/
def within (n limit : ℕ) : Set (List ℕ) := {reply | reply.length = n ∧ (∀ word ∈ reply, word < V) ∧ ∑ i ∈ range n, min (gapFrom V logits source T (text ++ reply.take i) (reply.getD i 0)) Request.clip ≤ limit}
/-- **A scored reply is counted**, at the numbers of its seed. -/
theorem scored_within {c seed : ℕ} {reply} (some : text ≠ []) (words : ∀ word ∈ reply, word < V) : let r : Request := ⟨c, seed, T, text.length, text ++ reply⟩
    r.Scored V logits → reply ∈ within V logits (noiseNumber (keyAt 256 (seed % 2 ^ 256))) T text reply.length r.G := fun h => by
  have pos := List.length_pos_iff.2 some
  refine ⟨rfl, words, le_of_eq_of_le ?_ h.1⟩
  simp only [Request.judged, Request.length, List.length_append, sum_Ico_eq_sum_range, show text.length + reply.length - 1 - (text.length - 1) = reply.length by omega]
  refine sum_congr rfl fun i m => congrArg (min · _) ?_
  have lt := mem_range.1 m
  have a : (text ++ reply).take (text.length - 1 + i + 1) = text ++ reply.take i := by rw [show text.length - 1 + i + 1 = text.length + i by omega, List.take_length_add_append]
  have b : (text ++ reply).getD (text.length - 1 + i + 1) 0 = reply.getD i 0 := by rw [show text.length - 1 + i + 1 = text.length + i by omega, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left]
  simp only [gapFrom, Request.gap, Request.lead, Request.noise, Request.token, noiseAt, a, b, List.length_append, List.length_take, min_eq_left lt.le, show text.length + i - 1 = text.length - 1 + i by omega, Proof.plainNoise_eq]
def scaled : LanguageModel := { positions := 0, usedVocabulary := V, layers := 0, logitUnit := 1, logits := fun tokens _ word => 64 * logits tokens word, probeReading := fun _ _ _ _ => 0, cappedAt := fun _ _ _ => false }
theorem noise_div (w : ℕ) : noiseOfNumber 10 w = noiseOfNumber 16 w / 64 := (Nat.div_div_eq_div_mul _ (2 ^ 32) 64).symm
theorem noise_le (w : ℕ) : 64 * (noiseOfNumber 10 w * T / 256) ≤ noiseOfNumber 16 w * T / 256 := by
  rw [noise_div]; generalize noiseOfNumber 16 w = n
  have a := Nat.mul_le_mul_right T (Nat.mul_div_le n 64); rw [mul_assoc] at a; omega
theorem noise_ge (w : ℕ) (warm : T ≤ 320) : noiseOfNumber 16 w * T / 256 ≤ 64 * (noiseOfNumber 10 w * T / 256) + if T = 256 then 63 else 143 := by
  rw [noise_div]; generalize noiseOfNumber 16 w = n
  have b := Nat.mul_le_mul_right T (show n ≤ 64 * (n / 64) + 63 by omega); rw [add_mul, mul_assoc] at b; split_ifs with h; · subst h; omega
  omega
/-- **Few replies**, for all logits: a bound on their mean number, where the numbers behind the noise are independent and uniform and all else is fixed before them. Noise of 10 bits costs up to 143 / 2^16 nat a word. -/
theorem mean_within {positions n c : ℕ} {tilt : ℝ} (some : text ≠ []) (room : text.length + n ≤ positions) (warm : 256 < tilt * T) (most : T ≤ 320) : let σ := if T = 256 then 63 else 143
    idealMean positions V (fun source => (within V logits source T text n ((n + 128) * c)).ncard) ≤ idealBound V n T (11 / 4) (((64 * c + σ) * (n + 128) : ℕ) / 2 ^ 16) 0 tilt 1 := by
  intro σ
  have near w : _ ≤ _ + σ := noise_ge T w most
  clear_value σ
  let numbers : ReleasedNumbers := ⟨0, 0, 0, 16, 180224, 14, 128, 1024, [64 * c + σ], [], [], true⟩
  have all := IdealNoise.count_le (positions := positions) (vocabulary := V) (sumClass := 0) (countClass := 0) (s := 1) (f := 0) numbers le_rfl (by decide : 16 ≤ 48) 180224 rfl (scaled V logits) one_pos le_rfl text some rfl warm n room
    ⟨zero_le_one, le_rfl, .inl one_pos, .inl rfl⟩
  rw [show ((180224 : ℕ) : ℝ) / 2 ^ numbers.noiseBits = 11 / 4 by norm_num [numbers], show _ * 2 ^ numbers.shift / 2 ^ 14 = _ from Nat.mul_div_cancel _ (by norm_num)] at all
  refine le_trans (IdealNoise.idealMean_mono fun source => Nat.cast_le.2 (Set.ncard_le_ncard ?_ (Proof.outputsWithin_finite ..))) all
  rintro reply ⟨long, words, sum⟩
  refine ⟨long, words, fun edge e => ?_, nofun⟩
  have each i (m : i ∈ range n) : min (gapUnder numbers ((scaled V logits).withNoise 16 source T) none (text ++ reply.take i) (reply.getD i 0)) 180224 ≤
      64 * min (gapFrom V logits source T (text ++ reply.take i) (reply.getD i 0)) Request.clip + σ := by
    have y : reply.getD i 0 < V := by rw [List.getD_eq_getElem _ _ (long ▸ mem_range.1 m)]; exact words _ (List.getElem_mem _)
    generalize text ++ reply.take i = x, reply.getD i 0 = w at *
    have : gapUnder numbers ((scaled V logits).withNoise 16 source T) none x w ≤ 64 * gapFrom V logits source T x w + σ := largest_le (Nat.zero_lt_of_lt y) fun v lt => by
      have a := le_largest (fun v => logits x v - logits x w + ((noiseOfNumber 10 (source (x.length - 1) v) * T / 256 : ℕ) - (noiseOfNumber 10 (source (x.length - 1) w) * T / 256 : ℕ) + if v < w then 1 else 0)) lt
      have b := near (source (x.length - 1) v); have c := noise_le T (source (x.length - 1) w)
      simp only [Proof.scoresUnder_none, LanguageModel.withNoise, scaled, one_mul, gapFrom] at a ⊢
      generalize largest V _ = g at *
      split_ifs at a ⊢ <;> omega
    unfold Request.clip; omega
  have all := sum_le_sum each
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range] at all
  subst long; cases e
  refine le_trans all ?_
  show _ ≤ 1 * (((64 * c + σ) * (reply.length + 128) * 2 ^ 14 / 2 ^ 14 : ℕ) : ℤ)
  rw [Nat.mul_div_cancel _ (by norm_num), nsmul_eq_mul]; push_cast at sum ⊢; nlinarith [Int.natCast_nonneg σ]
open IdealNoise Real in
/-- A certificate for up to 2^18 words. -/
theorem certified {S tilt : ℝ} {d p k x B : ℕ} (few : V ≤ 2 ^ 18) (warm : 1 < tilt) (clip : exp (-(tilt * (11 / 4))) ≤ d / 2 ^ 70)
    (base : (1105321610496 : ℕ) / 2 ^ 40 * (tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256)) + 2 ^ 18 * (d / 2 ^ 70 + (1 + (1105321610496 : ℕ) / 2 ^ 40 * (tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256))) / 2 ^ 31) ≤ (p : ℝ) / 2 ^ 40)
    (sum : exp (tilt * S) ≤ 2 ^ k * (x / 2 ^ 20)) (last : p ^ 1000 * x * 2 ^ k ≤ 2 ^ (B + 40 * 1000 + 20)) : idealBound V 1000 256 (11 / 4) S 0 tilt 1 ≤ 2 ^ B := by
  have ratio : 0 < tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256) := div_pos (by push_cast; linarith) (by push_cast; linarith)
  have factor : tokenFactor 256 tilt ≤ _ := mul_le_mul_of_nonneg_right slack256 ratio.le
  have factor0 : 0 < tokenFactor 256 tilt := mul_pos (exp_pos _) ratio
  have rest0 : 0 ≤ tokenRest 256 (11 / 4) tilt 1 := by unfold tokenRest; positivity
  have rest : tokenRest 256 (11 / 4) tilt 1 ≤ d / 2 ^ 70 + (1 + (1105321610496 : ℕ) / 2 ^ 40 * (tilt * (256 : ℕ) / (tilt * (256 : ℕ) - 256))) / 2 ^ 31 := by unfold tokenRest; rw [one_mul]; gcongr
  have := mul_le_mul (show (V : ℝ) ≤ 2 ^ 18 by exact_mod_cast few) rest rest0 (by norm_num)
  unfold idealBound; rw [pow_zero, mul_one]
  exact combine sum (add_nonneg factor0.le (mul_nonneg (Nat.cast_nonneg V) rest0)) (le_trans (by linarith) base) (by exact_mod_cast last)
open IdealNoise in
/-- **In bits**, at temperature 1, for 1,000 words and classes 1 to 5 of the sum. -/
theorem few_within {positions} (few : V ≤ 2 ^ 18) (some : text ≠ []) (room : text.length + 1000 ≤ positions) : ∀ q ∈ [(1, 226), (2, 303), (3, 417), (4, 596), (5, 912)],
    idealMean positions V (fun source => (within V logits source 256 text 1000 ((1000 + 128) * 2 ^ (q.1 + 1))).ncard) ≤ 2 ^ q.2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (mean_within V logits 256 text (tilt := 112 / 8) some room (by norm_num) (by norm_num)).trans (certified V (d := 22504) (p := 1190625873453) (k := 110) (x := 1959514) few (by norm_num)
      (exp_neg_le_of (k := 55) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 85 / 8) some room (by norm_num) (by norm_num)).trans (certified V (d := 241321657) (p := 1220443441366) (k := 151) (x := 1712790) few (by norm_num)
      (exp_neg_le_of (k := 42) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 63 / 8) some room (by norm_num) (by norm_num)).trans (certified V (d := 464521911299) (p := 1266497842027) (k := 212) (x := 1548914) few (by norm_num)
      (exp_neg_le_of (k := 31) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 52 / 8) some room (by norm_num) (by norm_num)).trans (certified V (d := 20421741866695) (p := 1311568629723) (k := 340) (x := 1737870) few (by norm_num)
      (exp_neg_le_of (k := 25) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
  · exact (mean_within V logits 256 text (tilt := 48 / 8) some room (by norm_num) (by norm_num)).trans (certified V (d := 80777356574013) (p := 1346403096992) (k := 619) (x := 1643796) few (by norm_num)
      (exp_neg_le_of (k := 23) (by norm_num) (by norm_num)) (by norm_num) (exp_le_of (by norm_num) (by norm_num)) (by decide +kernel))
/-- **Without noise no such bound holds**: under flat logits every reply is within every class but the exact ones. -/
theorem flat_scored (r : Request) (cold : r.temperature = 0) (flat : ∀ x v, logits x v = 0) (some : 0 < V) (loose : r.scoreClass % 7 ≠ 0) (long : r.judged.card ≤ r.replyLength) : r.Scored V logits := by
  have g t : r.gap V logits t ≤ 1 := largest_le some fun v _ => by simp only [flat, Request.lead, Request.noise, noiseAt, cold]; split_ifs <;> simp
  refine ⟨(sum_le_sum fun t _ => (min_le_left _ _).trans (g t)).trans ?_, ?_, fun _ => (g _).trans_lt (by norm_num)⟩
  · have : r.replyLength ≤ r.G := by
      have : r.scoreClass % 7 < 7 := Nat.mod_lt _ (by omega)
      unfold Request.G Request.clip; generalize r.scoreClass % 7 = k at *; interval_cases k <;> simp at * <;> omega
    simpa using long.trans this
  · rw [filter_false_of_mem fun t _ => not_lt.2 ((g t).trans (by unfold Request.clip; norm_num))]; exact Nat.zero_le _
end KL.Ends
