-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.RequestEq
import Proofs.Checks.RunEq
open Statements
noncomputable section
namespace Check
scoped instance big : KL.Big modulus := inferInstanceAs (KL.Big HashCore.F128.p128)
scoped[Proofs] attribute [instance] Check.big

theorem box_length (s) : (indicesWithin s).length = KL.volume s := by
  induction s with
  | nil => rfl
  | cons n s ih => simp [indicesWithin, List.length_flatMap, ih, KL.volume]
theorem box_at (vs : List KL.Var) : indicesWithin (vs.map (·.top)) = (List.range (KL.volume (KL.tops vs))).map (KL.Even.digits vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, indicesWithin, ih, show KL.volume (KL.tops (v :: vs)) = (v.top + 1) * KL.volume (KL.tops vs) from List.prod_cons]
    simp only [KL.Even.digits]
    generalize KL.volume (KL.tops vs) = m
    induction v.top + 1 with
    | zero => simp
    | succ n k =>
      rw [List.range_succ, List.flatMap_append, k, Nat.succ_mul, List.range_add, List.map_append]
      refine congrArg _ ?_
      simp only [List.flatMap_singleton, List.map_map]
      refine List.map_congr_left fun i h => ?_
      have h := List.mem_range.1 h
      simp only [Function.comp_apply]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.zero_add]
theorem tensors_eq (laid) (w : List ℕ → Scalar) : tensorsOf laid w = KL.Bridge.tensors .weight laid w := by
  funext layer name index
  unfold tensorsOf KL.Bridge.tensors KL.Bridge.read
  generalize List.find? _ laid = o
  rcases o with _ | x
  · simp
  simp only [Option.elim_some, box_at, List.length_map, List.length_range]
  split_ifs with h
  · have z : x.groups.zipWith (fun group i => ((List.range (KL.volume (KL.tops group))).map (KL.Even.digits group)).getD i []) index = x.groups.zipWith KL.Even.digits index := by
      generalize x.groups = gs at h
      induction h with
      | nil => rfl
      | cons a _ ih => simp only [List.zipWith_cons_cons, ih]; simp [a]
    rw [z]
    exact congrArg _ (terms_eq (RingHom.id Scalar) _ _ _ _)
  · simp

theorem rev_eq (n t) : HashCore.bitrev n t = ∑ b ∈ Finset.range n, if t.testBit b then 2 ^ (n - 1 - b) else 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [HashCore.bitrev, List.range_succ, List.foldl_append, ← HashCore.bitrev, ih, Finset.sum_range_succ, List.foldl_cons, List.foldl_nil, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b m => ?_
      have m := Finset.mem_range.1 m
      rw [show n + 1 - 1 - b = n - 1 - b + 1 by omega]; split_ifs <;> ring
    · rw [Nat.testBit_eq_decide_div_mod_eq]; rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ n) with h | h <;> simp [h]
theorem domain_eq (i) : codePoint i = KL.Word.point i := by
  have e : (HashCore.F128.p128 - 1) / 2 ^ 32 = 2 ^ 96 - 9 := by decide +kernel
  have s : HashCore.bitrev 32 (i % 2 ^ 32) = ∑ b ∈ Finset.range 32, if i.testBit b then 2 ^ (31 - b) else 0 :=
    (rev_eq ..).trans (Finset.sum_congr rfl fun b m => by rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 m), Bool.true_and])
  unfold KL.Word.point HashCore.F128.root codePoint
  rw [e, s]
  generalize (2 ^ 96 - 9 : ℕ) = a, (∑ b ∈ Finset.range 32, if i.testBit b then 2 ^ (31 - b) else 0) = b, i / 2 ^ 32 = c
  rfl
end Check
