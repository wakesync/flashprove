-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Requests
import Proofs.Standard.Basic

/-! Written-out forms of definitions. -/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace Statements

theorem noiseNumber_mod (k t u) : noiseNumber (k % 2 ^ 256) t u = noiseNumber k t u := by
  have e : littleEndian 32 (k % 2 ^ 256) = littleEndian 32 k := List.map_congr_left (l := List.range 32) (f := fun i => ((k % 2 ^ 256) >>> (8 * i)).toUInt8) (g := fun i => (k >>> (8 * i)).toUInt8) fun i m => by
    have m := List.mem_range.1 m
    refine UInt8.toNat_inj.1 ?_
    show _ % 2 ^ 8 = _ % 2 ^ 8
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases h : j < 8
    · rw [decide_eq_true (show 8 * i + j < 256 by omega), Bool.true_and]
    · simp only [h, decide_false, Bool.false_and]
  unfold noiseNumber; rw [e]

theorem noiseAt_mod (seed temperature t u) :
    noiseAt seed temperature t u = noiseOfNumber (noiseNumber (seed % 2 ^ 256) t u) * temperature / 256 := by
  rw [noiseNumber_mod, noiseAt]

def request_old (prompt output : List Token) : DecodedRequest :=
  { score := prompt.headD 0
    seed := (prompt.tail.take 8).foldr
      (fun digit rest => digit + 2 ^ 32 * rest) 0
    temperature := prompt.getD 9 0
    promptLength := prompt.length - 10
    text := prompt.drop 10 ++ output }

theorem request_eq_old : @request = @request_old := by
  unfold request request_old; simp only [Standard.ofDigits_eq, List.foldr_map, List.foldr_reverse, Nat.add_comm]

def firstMaximum_old (n : ℕ) (value : ℕ → ℤ) : ℕ :=
  (List.range n).foldl
    (fun best i => if value i > value best then i else best) 0

theorem firstMaximum_eq_old : @firstMaximum = @firstMaximum_old := by
  unfold firstMaximum firstMaximum_old; simp only [Standard.argmax_eq_foldl]

end Statements
