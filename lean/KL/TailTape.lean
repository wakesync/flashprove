-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TailTape.lean: chances over the prover's tape. -/
import KL.ProverWords
import FaceProof.IopSound
namespace KL
open Finset Function FlashProve HashCore
open scoped ENNReal NNRat Classical
theorem dropped_one {α : Type} (P : Iop.Prover ℕ α) : P.dropped ≤ 1 := by
  induction P <;> simp only [Iop.Prover.dropped, *]
  exacts [by split <;> simp, (Iop.Proof.mean_le ‹_›).trans_eq (Iop.Proof.mean_fixed _ _)]
theorem mean_pair {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (f : A → ℝ≥0∞) (g : B → ℝ≥0∞) :
    ∑' x : A × B, PMF.uniformOfFintype _ x * (f x.1 + g x.2) = ∑' a, PMF.uniformOfFintype A a * f a + ∑' b, PMF.uniformOfFintype B b * g b := by
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum, sum_add_distrib, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp), mul_add, mul_assoc, ENNReal.inv_mul_cancel_left (by simp) (by simp), mul_comm (_ : ℝ≥0∞)⁻¹ _⁻¹, mul_assoc, ENNReal.inv_mul_cancel_left (by simp) (by simp)]
variable {p slots size s n : ℕ} [Big p]
/-- A number of n bits is seldom among the largest. -/
theorem high_rare (h1 : s < slots) (h2 : n / 64 < size) (h3 : size ≤ 2 ^ 64) :
    ∑' t, PMF.uniformOfFintype (Tape p slots size) t * (if 2 ^ n < longOf n (tapeLeaf t s) + 2 ^ 126 then 1 else 0) ≤ up (2 ^ 126 / 2 ^ n) := by
  let X (t : Tape p slots size) := long (n / 64) (wordsOf (tapeLeaf t s) [n / 64])
  let set (t : Tape p slots size) (y : ℕ) : Tape p slots size := update t ⟨s, h1⟩ fun i => ((t ⟨s, h1⟩ i).1, if i.1 ≤ n / 64 then .ofNat (y / (2 ^ 64) ^ i.1) else (t ⟨s, h1⟩ i).2)
  have word (t : Tape p slots size) (i) (m : i ≤ n / 64) : wordsOf (tapeLeaf t s) [n / 64] [i] = ((t ⟨s, h1⟩ ⟨i, by omega⟩).2.toNat : ℕ) := by
    rw [words_at t h1 (by simp [volume]; omega) h3 (In.single m)]; simp [flat, volume]
  have back t y (lt : y < (2 ^ 64) ^ (n / 64 + 1)) : X (set t y) = y := Eq.trans (sum_congr rfl fun i m => by
    have m := Nat.le_of_lt_succ (mem_range.1 m); rw [word _ _ m, clip_in _ (In.single m)]; simp only [set, update_self, m, if_true, List.headD_cons]) (long_words (p := p) lt)
  have count : #{t : Tape p slots size | 2 ^ n < longOf n (tapeLeaf t s) + 2 ^ 126} * 2 ^ (n - 126) ≤ Fintype.card (Tape p slots size) := by
    rw [← card_range (2 ^ (n - 126)), ← card_product]
    refine card_le_card_of_injOn (fun q => set q.1 (X q.1 - q.2 * 2 ^ 126)) (fun _ _ => mem_univ _) fun ⟨t, c⟩ a ⟨t', c'⟩ b e => ?_
    simp only [coe_product, coe_filter, mem_univ, true_and, coe_range, Set.mem_prod, Set.mem_ofPred, Set.mem_Iio] at a b e
    have x := congrArg X e
    rw [back _ _ ((Nat.sub_le ..).trans_lt (long_lt ..)), back _ _ ((Nat.sub_le ..).trans_lt (long_lt ..))] at x
    change X t - _ = X t' - _ at x
    obtain ⟨rfl, same⟩ : c = c' ∧ X t = X t' := by
      by_cases k : n < 126; · rw [show n - 126 = 0 by omega] at a b; omega
      have M : 2 ^ n = 2 ^ (n - 126) * 2 ^ 126 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have u : 2 ^ n * _ + longOf n (tapeLeaf t s) = X t := Nat.div_add_mod ..; have v : 2 ^ n * _ + longOf n (tapeLeaf t' s) = X t' := Nat.div_add_mod ..
      have := longOf_lt n (tapeLeaf t s); have := longOf_lt n (tapeLeaf t' s)
      have y := x; rw [← u, ← v, Nat.add_sub_assoc (by omega), Nat.add_sub_assoc (by omega), digit_eq (by omega) (by omega)] at y
      omega
    refine Prod.ext (funext₂ fun j i => ?_) rfl
    have e := congrFun₂ e j i
    by_cases q : j = ⟨s, h1⟩; swap; · simpa only [set, update_of_ne q] using e
    simp only [q, set, update_self, Prod.ext_iff] at e ⊢
    refine ⟨e.1, if m : i.1 ≤ n / 64 then ?_ else by simpa only [m, if_false] using e.2⟩
    have := places_inj _ (fun _ _ => Nat.mod_lt _ (by norm_num)) (fun _ _ => Nat.mod_lt _ (by norm_num)) same _ (Nat.lt_succ_of_le m)
    rw [word _ _ m, word _ _ m, val_word, val_word, Bf.toNat, Bf.toNat, Nat.mod_eq_of_lt (Bf.v_lt _), Nat.mod_eq_of_lt (Bf.v_lt _)] at this
    exact word_inj (p := p) (congrArg _ this)
  simp only [tsum_fintype, PMF.uniformOfFintype_apply, ← mul_sum, sum_boole]
  rw [← ENNReal.div_eq_inv_mul, ← up_div _ _ Fintype.card_ne_zero]
  refine up_mono ((div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by positivity)).2 ?_)
  have := (Nat.mul_le_mul_left _ (show 2 ^ n ≤ 2 ^ (n - 126) * 2 ^ 126 from pow_add 2 _ _ ▸ Nat.pow_le_pow_right two_pos (by omega))).trans ((mul_assoc ..).ge.trans (Nat.mul_le_mul_right (2 ^ 126) count))
  rw [mul_comm (2 ^ 126)]; exact_mod_cast this
end KL
