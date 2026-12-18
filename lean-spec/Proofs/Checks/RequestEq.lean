-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.Race
import Proofs.Standard.Oracle
import Proofs.Standard.Requests
open Statements
namespace Check
/-- The page's BLAKE2b is the implementation's. Proofs/Hash/SameBlake proves it. -/
def SameBlake : Prop := ∀ bytes : List UInt8, KL.Eval.blake2b bytes = (Run.Blake2b.Spec.blake2b #[] bytes.toArray 64).toList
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
theorem number_eq (b : SameBlake) (k t v) (h : k < 2 ^ 256) : noiseNumber k t v = FlashProve.noiseNumber (FlashProve.keyAt 256 k) t v := by
  have p : (2 : ℕ) ^ 266 = 2 ^ 256 * 1024 := by decide +kernel
  rw [FlashProve.noiseNumber,
    show FlashProve.keyIn (FlashProve.keyAt 256 k) = k by unfold FlashProve.keyIn FlashProve.keyAt; rw [p]; omega, noiseNumber, b, number_eq_old]
  rfl
theorem noise_eq (b : SameBlake) : noiseAt = KL.Ends.noiseAt := by
  funext s T t v
  simp only [noiseAt_mod, noiseOfNumber, KL.Ends.noiseAt, FlashProve.plainNoise, number_eq b _ _ _ (Nat.mod_lt s (by positivity)), size_eq, gumbel_eq, Nat.div_div_eq_div_mul]
  rfl
theorem gap_eq (b : SameBlake) (n logits x y) : gap n logits (request x y) = (KL.Ends.request x y).gaps (.plain n logits) := by
  funext t
  have L : ∀ (row : ℕ → ℤ) (N : ℕ → ℕ) (a : ℕ), (let lead (u : ℕ) : ℤ := row u + N u - (row a + N a) + if u < a then 1 else 0; lead (firstMaximum_old n lead)) =
      FlashProve.largest n fun v => row v - row a + ((N v : ℤ) - N a + if v < a then 1 else 0) := fun row N a =>
    congrArg (FlashProve.largest n) (a₁ := fun u : ℕ => row u + N u - (row a + N a) + if u < a then 1 else 0) (funext fun u => by ring)
  unfold gap largestOf; rw [noise_eq b, firstMaximum_eq_old, request_eq_old]
  exact L (logits ((request_old x y).text.take (t + 1))) (KL.Ends.noiseAt (request_old x y).seed (request_old x y).temperature t) ((request_old x y).text.getD (t + 1) 0)
theorem meets_eq (x y g) : (request x y).MeetsScore g ↔ (KL.Ends.request x y).ScoredBy g := by
  simp only [DecodedRequest.MeetsScore, scoreNumbers, Nat.mul_comm 2816]; rfl
end Check
