-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.Stated.Noise
/-! The concrete hash reads its input back as bytes. -/
open Statements
theorem Statements.Bridge.bytes_back (x : Bytes) : let bits := x.flatMap fun byte => (List.range 8).map byte.toNat.testBit
    (List.range (bits.length / 8)).map (fun j => (Nat.ofBits fun k : Fin 8 => bits.getD (8 * j + k) false).toUInt8) = x := by
  have len (x : Bytes) : (x.flatMap fun byte => (List.range 8).map byte.toNat.testBit).length = 8 * x.length := by
    induction x with | nil => rfl | cons b x ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range, List.length_cons]; omega
  induction x with
  | nil => rfl
  | cons b x ih =>
    dsimp only at ih ⊢
    rw [len, Nat.mul_div_cancel_left _ (by omega)] at ih ⊢
    rw [List.length_cons, List.range_succ_eq_map (n := x.length), List.map_cons, List.map_map, List.flatMap_cons]
    congr 1
    · have : (fun k : Fin 8 => ((List.range 8).map b.toNat.testBit ++ x.flatMap fun byte => (List.range 8).map byte.toNat.testBit).getD (8 * 0 + k) false) = fun k : Fin 8 => b.toNat.testBit k := by
        funext k; rw [List.getD_append _ _ _ _ (by simp)]; simp
      rw [this, Nat.ofBits_testBit, Nat.mod_eq_of_lt b.toNat_lt]; simp
theorem Statements.Bridge.little_bits (n : ℕ) : littleEndian 32 (Nat.ofBits fun i : Fin 256 => n.testBit i) = littleEndian 32 n := by
  rw [Nat.ofBits_testBit]
  unfold littleEndian; dsimp only
  refine List.map_congr_left fun i m => ?_
  have := List.mem_range.1 m
  refine UInt8.toNat_inj.1 ?_
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  refine Nat.eq_of_testBit_eq fun j => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases j < 8 <;> simp [*]; omega
attribute [local irreducible] KL.Eval.blake2b number littleEndian Nat.ofBits in
theorem Bridge.hashInputsMissNoiseInputs : delta% Surface.New.hashInputsMissNoiseInputs := fun x => by
  have e : concreteHash x = littleEndian 32 (number (KL.Eval.blake2b (if x.length % 2 = 1 ∧ x.getLast? = some 64 then x ++ List.replicate 41 0 ++ [64] else x))) := by
    rw [← Bridge.little_bits]
    show littleEndian 32 (Nat.ofBits (blake2bHash (x.flatMap fun byte => (List.range 8).map byte.toNat.testBit))) = _
    refine congrArg (fun d => littleEndian 32 (Nat.ofBits d)) (funext fun i => ?_)
    unfold blake2bHash; dsimp only; rw [Bridge.bytes_back x]
  by_cases h : x.length % 2 = 1 ∧ x.getLast? = some 64
  · rw [if_pos h] at e
    exact ⟨_, .tail _ (.head _), e, fun k => by have := k.1; have := h.1; simp only [List.length_append, List.length_replicate, List.length_singleton] at *; omega⟩
  · rw [if_neg h] at e; exact ⟨_, .head _, e, fun k => h ⟨by rw [k.1], k.2⟩⟩
