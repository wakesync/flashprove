-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public dyadic numbers. -/
import Modular.TensorAlgebra
import Dyadic.Body
noncomputable section
namespace Readable.Direct.Mod
open KL
variable [Setting] {ω : World}
def LeafV.limbs (x : LeafV) (n g : ℕ) : Values := fun l => KL.limbed x.raw l n * oneHalf ^ g
@[denM] theorem den_asLimbs {x y n g} (h : den ω x y) : den ω (asLimbs x n g) (pure (y.limbs n g)) := by
  intro ω le s st a s' k last result m run go
  ran [asLimbs, parameters] at run
  split at run <;> obtain ⟨rfl, rfl⟩ := ok_pure.1 run <;> refine go _ le_rfl _ _ (fun _ l is ns d => ?_) m <;> replace h := Sem.mono (le.trans l) h
  · have may : late ∨ Direct.Setting.parameters.lazy := by first | exact .inl trivial | exact .inr (by rwa [← m.parameters])
    have := reads_reading (R := F) 2 (.inr rfl) may h.1 (List.rel_append d (.cons (den_num (n := n)) (.cons (den_num (n := g)) .nil)))
    exact reads.2 (by simpa [ints, List.dropLast_append_of_ne_nil] using! this)
  · refine den_mul ?_ den_half
    have : (KL.limbed y.raw ns n : F) = ((List.range n).map fun j => y (ns ++ [j]) * (2 ^ (64 * j) : ℤ)).sum := by
      rw [KL.limbed, Int.cast_sum, h.2]; simp only [Int.cast_mul]; rfl
    exact this ▸ den_total (den_map (den_lam_same fun j => den_mul (den_leaf h _ le_rfl _ _ (den_append d (.cons den_num .nil))) den_number) (den_refl ..))
twinM exactEntries
theorem makes_exactEntries {shape values} : Makes (exactEntries.V shape values) fun e => (∀ c ∈ values, Dyad c) ∧
    ∀ is, In is (tops shape) → KL.flat (tops shape) is < values.length → e is = values.getD (KL.flat (tops shape) is) 0 := by
  unfold exactEntries.V; extract_lets g whole bits n
  refine .bind .require fun _ d => ?_
  replace d : ∀ c ∈ values, Dyad c := by simpa using d
  have val i (lt : i < values.length) : (values.getD i 0 : F) = whole.getD i 0 * oneHalf ^ g ∧ whole.getD i 0 ∈ whole := by
    have m := List.getElem_mem lt; obtain ⟨k, e⟩ := d _ m
    obtain ⟨j, u⟩ := Nat.exists_eq_add_of_le (show k ≤ g from le_foldMax (.inr (List.mem_map.2 ⟨_, m, by rw [e, Nat.log2_two_pow]⟩)))
    have : values[i] * 2 ^ g = (values[i].num * 2 ^ j : ℤ) := by push_cast; rw [← Rat.mul_den_eq_num, e, u]; push_cast; ring
    rw [show whole.getD i 0 = (values[i] * 2 ^ g).num by simp [whole, lt], List.getD_eq_getElem _ _ lt]
    exact ⟨Halved.cast_of (by rw [this, Rat.num_intCast]), List.mem_map_of_mem m⟩
  have size x (m : x ∈ whole) : x.natAbs.size ≤ bits := le_foldMax (.inr (List.mem_map_of_mem m))
  have len : whole.length = values.length := List.length_map _
  have at' (l : List ℤ) i : (l.map signed).toArray.getD i 0 = signed (l.getD i 0) := by
    simp; cases l[i]? <;> rfl
  split <;> rename_i c
  · refine makes_given_dense.bind fun y h => .pure ⟨d, fun is a b => ?_⟩
    have := Nat.size_le.1 ((size _ (val _ b).2).trans c.2); zify at this
    rw [h.2 is a, at', signed_signed, signed_of this.le, (val _ b).1, c.1, pow_zero, mul_one]
  refine Makes.given.bind fun y h => .pure ⟨d, fun is a b => ?_⟩
  rw [LeafV.limbs, (val _ b).1, ← limbs_fit (s := whole.any (· < 0)) (size _ (val _ b).2) fun u => List.any_eq_true.2 ⟨_, (val _ b).2, decide_eq_true u⟩]
  refine congrArg (Int.cast · * _) (Finset.sum_congr rfl fun j m => congrArg (· * _) ?_)
  replace m := Finset.mem_range.1 m
  have i : In (is ++ [j]) (tops shape ++ [(bits + 2) / 64]) := List.rel_append a (.cons (by omega) .nil)
  simp only [h, n, LeafV.of, listed, datumOf, KL.Bridge.Datum.val, tops, List.map_append, List.map_singleton, Nat.add_sub_cancel] at a b i ⊢
  rw [if_pos i, least_signed, at', signed_signed, KL.Late.flat_last _ _ a, getD_runs m (len ▸ b), signed_of]
  generalize whole.any _ = s
  refine abs_le.2 ((KL.digit_within _ 64 _ s j).imp (le_trans ?_) (le_trans · ?_)) <;> cases s <;> decide
end Readable.Direct.Mod
