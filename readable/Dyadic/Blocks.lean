-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums of squares over blocks of at most 4096 entries. -/
import Direct.TensorForms
import Direct.IndexBits
import KL.Bf16Sizes
namespace Readable.Direct.Dy
open Finset Function KL.Bf16
variable {A B S : Axes} {η : Place} {f g ψ : Place → ℚ} {per n first p : ℕ}
theorem sumOn_mono (r : InRange η) (h : ∀ ξ, InRange ξ → f ξ ≤ g ξ) : sumOn A f η ≤ sumOn A g η := by
  induction A generalizing η with
  | nil => exact h η r
  | cons a A ih => exact sum_le_sum fun i m => ih (r.update (mem_range.1 m))
theorem grid_sumOn (r : InRange η) (h : ∀ ξ, InRange ξ → KL.Bf16.Grid p (f ξ)) : KL.Bf16.Grid p (sumOn A f η) := by
  induction A generalizing η with
  | nil => exact h η r
  | cons a A ih => exact Grid.sum fun i m => ih (r.update m)
/-- So many indices on S in a row share a block, whose number lies on B. -/
structure InBlocks (B A S : Axes) (per n : ℕ) : Prop where
  (proper : Proper A) (nodup : S.Nodup) (sub : S ⊆ A) (apart : ∀ v ∈ B, v ∉ A)
  (few : per * Readable.volume (A.diff S) ≤ 4096) (room : Readable.volume S ≤ per * n)
def inBlock (B S : Axes) (per first : ℕ) (ξ : Place) : ℚ := if index B ξ = index S ξ / per + first then 1 else 0
def blockSum (B A S : Axes) (per first : ℕ) (ψ : Place → ℚ) : Place → ℚ := sumOn A fun ξ => inBlock B S per first ξ * (ψ ξ * ψ ξ - 1 / 4)
theorem inBlock_nonneg : 0 ≤ inBlock B S per first η := by unfold inBlock; split <;> norm_num
namespace InBlocks
variable (h : InBlocks B A S per n) (r : InRange η)
include h
theorem pos : 0 < per := Nat.pos_of_mul_pos_right ((h.proper.of_sub h.nodup h.sub).volume_pos.trans_le h.room)
include r
theorem lt : index S η / per < n := Nat.div_lt_of_lt_mul ((index_lt r (h.proper.of_sub h.nodup h.sub).volume_pos).trans_le h.room)
theorem count : sumOn A (inBlock B S per first) η ≤ 4096 := by
  have same {ξ} (u : ∀ v ∉ A, ξ v = η v) : index B ξ = index B η := index_congr fun v m => u v (h.apart v m)
  rw [← sumOn_perm (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 (List.subperm_of_subset h.nodup h.sub))), sumOn_append,
    sumOn_index (R := ℚ) (g := fun i => Readable.volume (A.diff S) * if index B η = i / per + first then 1 else 0) h.nodup r fun ξ s u => by
      rw [sumOn_const fun a b e => ?_, inBlock, same fun v m => u v (mt (h.sub ·) m)]
      rw [inBlock, inBlock, index_congr fun v m => e v (mt (List.diff_subset _ _ ·) (h.apart v m)),
        index_congr (A := S) fun v m => e v fun c => (h.proper.1.mem_sdiff_iff.1 c).2 m], ← mul_sum, sum_boole]
  have : #{i ∈ range (Readable.volume S) | index B η = i / per + first} ≤ per := by
    refine (card_le_card (t := Ico (per * (index B η - first)) (per * (index B η - first) + per)) fun i m => ?_).trans (by simp)
    rw [(mem_filter.1 m).2, Nat.add_sub_cancel]; exact mem_Ico.2 ⟨Nat.mul_div_le .., Nat.lt_mul_div_succ i h.pos⟩
  exact_mod_cast (Nat.mul_le_mul_left _ this).trans ((Nat.mul_comm ..).trans_le h.few)
theorem off (o : ¬(first ≤ index B η ∧ index B η < first + n)) : blockSum B A S per first ψ η = 0 :=
  (sumOn_congr r fun ξ s u => by
    rw [inBlock, index_congr fun v m => u v (h.apart v m), if_neg fun e => o (by simp [e, add_comm first, h.lt s]), zero_mul]).trans sumOn_zero
theorem least (f) (k : ∀ ξ, InRange ξ → f ξ ≤ inBlock B S per first ξ * (ψ ξ * ψ ξ)) : sumOn A f η - 1024 ≤ blockSum B A S per first ψ η := by
  have a := sumOn_mono (A := A) r k; have b := h.count (first := first) r
  have : blockSum B A S per first ψ η = _ + -1 / 4 * _ :=
    (sumOn_congr r fun ξ _ _ => by ring).trans (sumOn_add (f := fun ξ => inBlock B S per first ξ * (ψ ξ * ψ ξ))
      (g := fun ξ => -1 / 4 * inBlock B S per first ξ)) |>.trans (congrArg _ (sumOn_smul _))
  linarith
theorem sized (e : index B η = index S η / per + first) (z : blockSum B A S per first ψ η ≤ 0) : |ψ η| ≤ 32 := by
  have := h.least r (first := first) (ψ := ψ) (fun ξ => if ∀ v ∈ A, ξ v = η v then inBlock B S per first ξ * (ψ ξ * ψ ξ) else 0) fun ξ _ => by
    split; exacts [le_rfl, mul_nonneg inBlock_nonneg (mul_self_nonneg _)]
  rw [sumOn_single h.proper.1 η fun v m => r v (h.proper.2.2 v m)] at this
  simp only [ite_self, inBlock, if_pos e] at this
  exact abs_le_of_sq_le_sq' (by linarith) (by norm_num) |> abs_le.2
theorem tight (k : ∀ ξ, InRange ξ → |2 * ψ ξ| ≤ 1 ∧ KL.Bf16.Grid (p + 1) (ψ ξ)) : let x := blockSum B A S per first ψ η
    (-1024 ≤ x ∧ x ≤ 0) ∧ KL.Bf16.Grid (2 * p + 2) x := by
  refine ⟨⟨by simpa [sumOn_zero] using h.least r (fun _ => 0) fun _ _ => mul_nonneg inBlock_nonneg (mul_self_nonneg _),
    (sumOn_mono r fun ξ s => mul_nonpos_of_nonneg_of_nonpos inBlock_nonneg ?_).trans_eq sumOn_zero⟩, grid_sumOn r fun ξ s => ?_⟩
  · have := abs_le.1 (k ξ s).1; nlinarith
  · unfold inBlock; split; swap; · exact ⟨0, by simp⟩
    rw [one_mul]; exact ((k ξ s).2.mul (k ξ s).2).mono.sub (.mono (p := 2) ⟨1, by norm_num⟩)
end InBlocks
variable {α : Type}
theorem sum_one {l : List α} {P : α → Prop} {G : α → ℚ} (h : l.Pairwise fun a b => ¬(P a ∧ P b)) (z : ∀ a ∈ l, ¬P a → G a = 0) {q}
    (m : q ∈ l) (p : P q) : (l.map G).sum = G q := by
  induction h with
  | nil => cases m
  | @cons a l h _ ih =>
    rw [List.forall_mem_cons] at z; rw [List.map_cons, List.sum_cons]
    by_cases c : P a
    · rw [List.sum_eq_zero (List.forall_mem_map.2 fun b u => z.2 b u fun d => h b u ⟨c, d⟩), add_zero, (List.mem_cons.1 m).resolve_right fun u => h q u ⟨c, p⟩]
    · rw [z.1 c, zero_add, ih z.2 ((List.mem_cons.1 m).resolve_left (by rintro rfl; exact c p))]
theorem runs (c : α → ℕ) (l : List α) (a : ℕ) : let z := l.zip ((starts (l.map c) a).zip (l.map c))
    (∀ q ∈ z, a ≤ q.2.1 ∧ q.2.1 + q.2.2 ≤ a + (l.map c).sum) ∧ (z.Pairwise fun q u => q.2.1 + q.2.2 ≤ u.2.1) ∧ z.map (·.1) = l := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih =>
    obtain ⟨u, v, w⟩ := ih (a + c y)
    simp only [List.map_cons, starts_cons, List.zip_cons_cons, List.forall_mem_cons, List.pairwise_cons, List.sum_cons, w]
    exact ⟨⟨by omega, fun q m => by have := u q m; omega⟩, ⟨fun q m => (u q m).1, v⟩, trivial⟩
theorem spelt_bits (N m : ℕ) : ∑ k ∈ range m, N / 2 ^ k % 2 * 2 ^ k = N % 2 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]
end Readable.Direct.Dy
