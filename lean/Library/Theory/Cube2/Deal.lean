-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/Deal.lean: n items dealt into blocks of c by a uniform bijection.
-/
import Theory.Cube2.Defs
import Theory.Cube.TkpPat

set_option autoImplicit false

namespace Cube2
open Finset HZ Cube
open scoped Classical

section Slots
variable {MB c : ℕ}

/-- The slots of block b that Y holds. -/
def slots (Y : Finset (Fin MB × Fin c)) (b : Fin MB) : Finset (Fin c) := {i | (b, i) ∈ Y}

/-- A set of slots from its blocks. -/
def ofSlots (A : Fin MB → Finset (Fin c)) : Finset (Fin MB × Fin c) := {y | y.2 ∈ A y.1}

/-- Sets of slots, block by block. -/
def slotE : Finset (Fin MB × Fin c) ≃ (Fin MB → Finset (Fin c)) where
  toFun := slots
  invFun := ofSlots
  left_inv Y := by
    ext y
    simp [slots, ofSlots]
  right_inv A := by
    funext b
    ext i
    simp [slots, ofSlots]

theorem card_slots (Y : Finset (Fin MB × Fin c)) (b : Fin MB) : #{y ∈ Y | y.1 = b} = #(slots Y b) := by
  refine card_bij (fun y _ => y.2) ?_ ?_ ?_
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    simp only [slots, mem_filter, mem_univ, true_and]
    rw [← h2]
    exact h1
  · intro y hy y' hy' e
    obtain ⟨-, h2⟩ := mem_filter.1 hy
    obtain ⟨-, h2'⟩ := mem_filter.1 hy'
    exact Prod.ext (h2.trans h2'.symm) e
  · intro i hi
    simp only [slots, mem_filter, mem_univ, true_and] at hi
    exact ⟨(b, i), mem_filter.2 ⟨hi, rfl⟩, rfl⟩

theorem mem_image_iff (Y : Finset (Fin MB × Fin c)) (b : Fin MB) : b ∈ Y.image Prod.fst ↔ slots Y b ≠ ∅ := by
  rw [← nonempty_iff_ne_empty]
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    exact ⟨y.2, by simpa [slots] using hy⟩
  · rintro ⟨i, hi⟩
    simp only [slots, mem_filter, mem_univ, true_and] at hi
    exact mem_image.2 ⟨(b, i), hi, rfl⟩

theorem card_eq_sum_slots (Y : Finset (Fin MB × Fin c)) : #Y = ∑ b ∈ Y.image Prod.fst, #(slots Y b) := by
  rw [card_eq_sum_card_image Prod.fst Y]
  exact sum_congr rfl fun b _ => card_slots Y b

/-- The sets of slots with exactly the blocks T, by the product of a weight of each block. -/
theorem sum_exact (f : ℕ → ℝ) (T : Finset (Fin MB)) :
    ∑ Y : Finset (Fin MB × Fin c), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) =
      (∑ A ∈ (univ : Finset (Finset (Fin c))).erase ∅, f #A) ^ #T := by
  obtain ⟨g, hg⟩ : ∃ g : Fin MB → Finset (Fin c) → ℝ, g = fun b A => if b ∈ T then (if A = ∅ then 0 else f #A) else
      (if A = ∅ then 1 else 0) := ⟨_, rfl⟩
  have h1 : ∀ A : Fin MB → Finset (Fin c), (if (ofSlots A).image Prod.fst = T then ∏ b ∈ T, f #(slots (ofSlots A) b) else 0) =
      ∏ b, g b (A b) := fun A => by
    have hs : ∀ b, slots (ofSlots A) b = A b := fun b => congrFun (slotE.right_inv A) b
    have hi : (ofSlots A).image Prod.fst = T ↔ ∀ b, (b ∈ T ↔ A b ≠ ∅) := by
      constructor
      · intro e b
        rw [← e, mem_image_iff, hs]
      · intro e
        ext b
        rw [mem_image_iff, hs, e b]
    by_cases hc : (ofSlots A).image Prod.fst = T
    · rw [if_pos hc]
      have e := hi.1 hc
      rw [← prod_filter_mul_prod_filter_not univ (· ∈ T)]
      have e1 : ∏ b ∈ univ.filter (· ∉ T), g b (A b) = 1 := prod_eq_one fun b hb => by
        have hbT := (mem_filter.1 hb).2
        have hA : A b = ∅ := by
          by_contra hne
          exact hbT ((e b).2 hne)
        rw [hg]
        simp [hbT, hA]
      rw [e1, mul_one, filter_mem_eq_inter, univ_inter]
      refine prod_congr rfl fun b hb => ?_
      rw [hs, hg]
      simp [hb, (e b).1 hb]
    · rw [if_neg hc]
      obtain ⟨b, hb⟩ : ∃ b, ¬ (b ∈ T ↔ A b ≠ ∅) := by
        by_contra hno
        exact hc (hi.2 fun b => by_contra fun hb => hno ⟨b, hb⟩)
      symm
      refine prod_eq_zero (mem_univ b) ?_
      rw [hg]
      by_cases hT : b ∈ T
      · have hA : A b = ∅ := by
          by_contra hne
          exact hb ⟨fun _ => hne, fun _ => hT⟩
        simp [hT, hA]
      · have hA : A b ≠ ∅ := by
          intro hne
          exact hb ⟨fun h => absurd h hT, fun h => absurd hne h⟩
        simp [hT, hA]
  calc ∑ Y : Finset (Fin MB × Fin c), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0)
      = ∑ A : Fin MB → Finset (Fin c), ∏ b, g b (A b) := by
        rw [← Equiv.sum_comp (slotE (MB := MB) (c := c)).symm]
        exact sum_congr rfl fun A _ => h1 A
    _ = ∏ b, ∑ A, g b A := (Fintype.prod_sum _).symm
    _ = _ := by
        rw [← prod_filter_mul_prod_filter_not univ (· ∈ T)]
        have e1 : ∏ b ∈ univ.filter (· ∉ T), ∑ A, g b A = 1 := prod_eq_one fun b hb => by
          have hbT := (mem_filter.1 hb).2
          rw [hg]
          simp [hbT]
        have e2 : ∏ b ∈ univ.filter (· ∈ T), ∑ A, g b A = ∏ _b ∈ T, ∑ A ∈ (univ : Finset (Finset (Fin c))).erase ∅, f #A := by
          rw [filter_mem_eq_inter, univ_inter]
          refine prod_congr rfl fun b hb => ?_
          rw [hg, ← add_sum_erase univ _ (mem_univ (∅ : Finset (Fin c)))]
          simp only [hb, if_true, zero_add]
          refine sum_congr rfl fun A hA => ?_
          simp [(mem_erase.1 hA).1]
        rw [e1, mul_one, e2, prod_const]

/-- Non-empty subsets of c slots, by size: the series Q. -/
theorem sum_nonempty (c : ℕ) (f : ℕ → ℝ) :
    ∑ A ∈ (univ : Finset (Finset (Fin c))).erase ∅, f #A = ∑ j ∈ Icc 1 c, (c.choose j : ℝ) * f j := by
  have h1 : ∑ A : Finset (Fin c), f #A = ∑ j ∈ range (c + 1), (c.choose j : ℝ) * f j := by
    have := sum_powerset_apply_card (fun j => f j) (x := (univ : Finset (Fin c)))
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
  have h2 := add_sum_erase univ (fun A : Finset (Fin c) => f #A) (mem_univ ∅)
  rw [h1, sum_range_succ', Nat.choose_zero_right] at h2
  simp only [card_empty] at h2
  have h3 : ∑ j ∈ range c, (c.choose (j + 1) : ℝ) * f (j + 1) = ∑ j ∈ Icc 1 c, (c.choose j : ℝ) * f j := by
    rw [range_eq_Ico, sum_Ico_add' (fun j => (c.choose j : ℝ) * f j) 0 c 1]
    rfl
  rw [← h3]
  push_cast at h2
  linarith

end Slots

/-- Z goes to a uniform set of n slots; the blocks it meets pay by their counts. -/
theorem deal {J : Type} [Fintype J] [DecidableEq J] {MB c : ℕ} (hc : Fintype.card J = MB * c) (h : ℕ → ℝ) (hh : ∀ j, 0 ≤ h j) {z : ℝ} (hz : 0 < z)
    (Z : Finset J) (τ : ℕ) :
    (avg fun e : J ≃ Fin MB × Fin c => if #(Z.image fun o => (e o).1) = τ then
        ∏ b ∈ Z.image (fun o => (e o).1), h #{o ∈ Z | (e o).1 = b} else 0) ≤
      z⁻¹ ^ #Z / ((MB * c).choose #Z : ℝ) * (MB.choose τ * serQ c h z ^ τ) := by
  have hne : Nonempty (J ≃ Fin MB × Fin c) := ⟨Fintype.equivOfCardEq (by
    rw [hc, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Fin MB × Fin c) → ℝ, G = fun Y => if #(Y.image Prod.fst) = τ then
      ∏ b ∈ Y.image Prod.fst, h #{y ∈ Y | y.1 = b} else 0 := ⟨_, rfl⟩
  have hG0 : ∀ Y, 0 ≤ G Y := fun Y => by
    rw [hG]
    dsimp only
    split_ifs
    · exact prod_nonneg fun b _ => hh _
    · exact le_rfl
  have hmap : ∀ e : J ≃ Fin MB × Fin c, (if #(Z.image fun o => (e o).1) = τ then
      ∏ b ∈ Z.image (fun o => (e o).1), h #{o ∈ Z | (e o).1 = b} else 0) = G (Z.map e.toEmbedding) := fun e => by
    have hi : (Z.map e.toEmbedding).image Prod.fst = Z.image fun o => (e o).1 := by
      ext b
      simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨o, ho, rfl⟩, rfl⟩
        exact ⟨o, ho, rfl⟩
      · rintro ⟨o, ho, rfl⟩
        exact ⟨e o, ⟨o, ho, rfl⟩, rfl⟩
    rw [hG]
    dsimp only
    rw [hi]
    have hcnt : ∀ b, #{y ∈ Z.map e.toEmbedding | y.1 = b} = #{o ∈ Z | (e o).1 = b} := fun b => by
      rw [filter_map, card_map]
      rfl
    simp only [hcnt]
  rw [avg_congr hmap]
  have hm := Tkp.mean_map hne Z G
  rw [hc] at hm
  have hZ : #Z ≤ MB * c := by
    rw [← hc]
    exact card_le_univ Z
  have hch : (0 : ℝ) < ((MB * c).choose #Z : ℝ) := by exact_mod_cast Nat.choose_pos hZ
  rw [div_mul_eq_mul_div, le_div_iff₀ hch, hm]
  obtain ⟨n, hn⟩ : ∃ n, n = #Z := ⟨_, rfl⟩
  rw [← hn]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun j => h j * z ^ j := ⟨_, rfl⟩
  have hf0 : ∀ j, 0 ≤ f j := fun j => by
    rw [hf]
    exact mul_nonneg (hh j) (pow_nonneg hz.le j)
  have hpoint : ∀ Y ∈ powersetCard n (univ : Finset (Fin MB × Fin c)), G Y ≤ z⁻¹ ^ n *
      ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) := fun Y hY => by
    have hYn : #Y = n := (mem_powersetCard.1 hY).2
    rw [hG]
    dsimp only
    have hnn : 0 ≤ ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) :=
      sum_nonneg fun T _ => by
        split_ifs
        · exact prod_nonneg fun b _ => hf0 _
        · exact le_rfl
    split_ifs with hτ
    · have hmem : Y.image Prod.fst ∈ powersetCard τ (univ : Finset (Fin MB)) := mem_powersetCard.2 ⟨subset_univ _, hτ⟩
      have e1 : ∏ b ∈ Y.image Prod.fst, f #(slots Y b) = z ^ n * ∏ b ∈ Y.image Prod.fst, h #{y ∈ Y | y.1 = b} := by
        rw [hf]
        dsimp only
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_slots, hYn, mul_comm]
        congr 1
        exact prod_congr rfl fun b _ => by rw [card_slots]
      have e2 : (if Y.image Prod.fst = Y.image Prod.fst then ∏ b ∈ Y.image Prod.fst, f #(slots Y b) else 0) ≤
          ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) :=
        single_le_sum (f := fun T => if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) (fun T _ => by
          split_ifs
          · exact prod_nonneg fun b _ => hf0 _
          · exact le_rfl) hmem
      rw [if_pos rfl, e1] at e2
      have hzn : 0 ≤ z⁻¹ ^ n := by positivity
      calc ∏ b ∈ Y.image Prod.fst, h #{y ∈ Y | y.1 = b} =
          z⁻¹ ^ n * (z ^ n * ∏ b ∈ Y.image Prod.fst, h #{y ∈ Y | y.1 = b}) := by
            rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hz.ne', one_pow, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left e2 hzn
    · exact mul_nonneg (by positivity) hnn
  have hQ : ∑ A ∈ (univ : Finset (Finset (Fin c))).erase ∅, f #A = serQ c h z := by
    rw [sum_nonempty, serQ]
    refine sum_congr rfl fun j _ => ?_
    rw [hf]
    ring
  have hall : ∀ T ∈ powersetCard τ (univ : Finset (Fin MB)), ∑ Y : Finset (Fin MB × Fin c),
      (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) = serQ c h z ^ τ := fun T hT => by
    rw [sum_exact, hQ, (mem_powersetCard.1 hT).2]
  calc ∑ Y ∈ powersetCard n (univ : Finset (Fin MB × Fin c)), G Y
      ≤ ∑ Y ∈ powersetCard n (univ : Finset (Fin MB × Fin c)), z⁻¹ ^ n *
          ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) :=
        sum_le_sum hpoint
    _ ≤ ∑ Y : Finset (Fin MB × Fin c), z⁻¹ ^ n *
          ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) := by
        refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun Y _ _ => mul_nonneg (by positivity) (sum_nonneg fun T _ => ?_)
        split_ifs
        · exact prod_nonneg fun b _ => hf0 _
        · exact le_rfl
    _ = z⁻¹ ^ n * ∑ T ∈ powersetCard τ (univ : Finset (Fin MB)), ∑ Y : Finset (Fin MB × Fin c),
          (if Y.image Prod.fst = T then ∏ b ∈ T, f #(slots Y b) else 0) := by
        rw [← mul_sum, sum_comm]
    _ = _ := by
        rw [sum_congr rfl hall, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Cube2
