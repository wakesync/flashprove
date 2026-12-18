-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Bar
import KL.FewSeeds
import Proofs.Earlier.Digests
import Proofs.Earlier.FewOutputs
import Proofs.Standard.Requests
open Statements Finset
open scoped BigOperators
namespace ScoresEq
theorem size_eq (n : ℕ) : n.size = FlashProve.bitLength n := by
  unfold FlashProve.bitLength
  split_ifs with h
  · simp [h]
  · exact le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h))
theorem bits_eq (n m f) : logarithmBits n m f = FlashProve.logarithmBits n m f := by
  induction n generalizing m f with
  | zero => rfl
  | succ n ih => simp only [logarithmBits, FlashProve.logarithmBits, ih]
theorem round_eq : roundTo24Bits = FlashProve.roundTo24Bits := by funext y; simp only [roundTo24Bits, FlashProve.roundTo24Bits, size_eq]
theorem log_eq : logarithmBelow = FlashProve.logarithmBelow := by funext k y; simp only [logarithmBelow, FlashProve.logarithmBelow, size_eq, bits_eq]
theorem gumbel_eq : gumbel = FlashProve.gumbel := by funext x; unfold gumbel FlashProve.gumbel; rw [round_eq, log_eq]

theorem noise_eq (w) : noiseOfNumber w = FlashProve.noiseOfNumber 10 w := by
  simp only [Statements.noiseOfNumber, FlashProve.noiseOfNumber, size_eq, gumbel_eq, Nat.div_div_eq_div_mul]; rfl
theorem noiseAt_eq (s t u) : noiseAt s 256 t u = noiseOfNumber (noiseNumber (s % 2 ^ 256) t u) := by
  simp only [noiseAt_mod, Statements.noiseOfNumber]; exact Nat.mul_div_cancel _ (by norm_num)
theorem four (c : ℕ) : 4 ∣ [0, 4, 8, 16, 32, 64].getD (c % 7) 2816 := by
  have : c % 7 < 7 := Nat.mod_lt _ (by omega)
  generalize c % 7 = k at this; interval_cases k <;> decide
private theorem largest_src (n) (f : ℕ → ℤ) : largestOf n f = FlashProve.largest n f := by
  unfold largestOf; rw [firstMaximum_eq_old]; rfl
theorem close_eq (n logits N) (text : List ℕ) (some : text ≠ []) (m g) : closeOutputs n logits N text m g = KL.Ends.replies n logits N text m g := by
  have p := List.length_pos_iff.2 some
  ext y
  simp only [closeOutputs, KL.Ends.replies, KL.Ends.within, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have e (i) : gap n (fun tokens u => logits tokens u + noiseOfNumber (N (tokens.length - 1) u)) ⟨0, 0, 0, text.length, text ++ y⟩ (text.length - 1 + i) = KL.Ends.gapFrom n logits N 256 (text ++ y.take i) (y.getD i 0) := by
    have a : text.length - 1 + i + 1 = text.length + i := by omega
    have b : (text ++ y).getD (text.length + i) 0 = y.getD i 0 := by rw [List.getD_append_right _ _ _ _ (by omega)]; simp
    simp only [gap, KL.Ends.gapFrom, a, b, List.take_length_add_append, noiseAt_mod, Nat.mul_zero, Nat.zero_div, noise_eq, Nat.mul_div_cancel _ (by norm_num : 0 < 256)]
    have L : ∀ (row : ℕ → ℤ) (N : ℕ → ℕ) (a : ℕ), (let lead (u : ℕ) : ℤ := row u + N u + (0 : ℕ) - (row a + N a + (0 : ℕ)) + if u < a then 1 else 0; lead (firstMaximum n lead)) =
        FlashProve.largest n fun v => row v - row a + ((N v : ℤ) - N a + if v < a then 1 else 0) := fun row N a =>
      (largest_src ..).trans <| congrArg (FlashProve.largest n) (a₁ := fun u : ℕ => row u + N u + (0 : ℕ) - (row a + N a + (0 : ℕ)) + if u < a then 1 else 0) (funext fun u => by push_cast; ring)
    exact L (logits (text ++ y.take i)) (fun u => FlashProve.noiseOfNumber 10 (N ((text ++ y.take i).length - 1) u)) (y.getD i 0)
  simp only [e, KL.Ends.Request.clip]; push_cast; rw [mul_comm]
theorem levels (g) (h : g ∈ Set.Icc 1 5) : ∃ q ∈ KL.Ends.levels, q.1 = g ∧ ∀ m, outputBound m g = 2 ^ KL.Ends.bitsAt q m := by
  obtain ⟨a, b⟩ := h; interval_cases g
  exacts [⟨(1, 214, 14), by decide, rfl, fun _ => rfl⟩, ⟨(2, 286, 19), by decide, rfl, fun _ => rfl⟩, ⟨(3, 393, 26), by decide, rfl, fun _ => rfl⟩, ⟨(4, 557, 40), by decide, rfl, fun _ => rfl⟩, ⟨(5, 844, 72), by decide, rfl, fun _ => rfl⟩]
theorem poor_eq (Φ : Parameters) (s N) : poorShare Φ s N = KL.Ends.manyShare Φ.tokens (Φ.longest + 1) Φ.logits N s := by
  unfold poorShare KL.Ends.manyShare KL.Ends.share
  generalize (2 : ℕ) ^ 256 = M
  refine iSup_congr fun w => iSup_congr fun text => ?_
  by_cases h : text ≠ [] ∧ ∀ a ∈ text, a < Φ.tokens
  · rw [iSup_pos h]
    refine congrArg (fun S : Set (Fin M) => (S.ncard : ENNReal) / 2 ^ 256) (Set.ext fun seed => ?_)
    simp only [Set.mem_ofPred_eq, close_eq _ _ _ _ h.1]
    constructor
    · rintro ⟨g, l, m, a, b⟩
      obtain ⟨q, mem, rfl, bits⟩ := levels g l
      exact ⟨h, m, a, q, mem, by rwa [pow_add, mul_comm, ← bits]⟩
    · rintro ⟨-, m, a, q, mem, b⟩
      have : q.1 ∈ Set.Icc 1 5 ∧ outputBound m q.1 = 2 ^ KL.Ends.bitsAt q m := by
        simp only [KL.Ends.levels, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩
      exact ⟨q.1, this.1, m, a, by rwa [this.2, mul_comm, ← pow_add]⟩
  · rw [iSup_neg h]; simp only [h, false_and]; simp
end ScoresEq
