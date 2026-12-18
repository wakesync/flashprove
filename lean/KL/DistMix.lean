-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistMix.lean: the mix of two sides' first sums over the blocks (MATRIX.md). -/
import KL.DistStage
import Theory.Cube2.Chain
import Theory.Cube2.Deal
import Theory.Cube.Moment
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat

variable {J₀ J : Type} [Fintype J₀] [DecidableEq J₀] [Fintype J] [DecidableEq J] {B c : ℕ} {h : ℕ → ℝ} {η : ℝ}

theorem choose_ratio {a N : ℕ} (ha : a ≤ N) (t : ℕ) : a.choose t * N ^ t ≤ N.choose t * a ^ t := by
  refine Nat.le_of_mul_le_mul_left ?_ t.factorial_pos
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction t with
  | zero => simp
  | succ t ih =>
    have : (a - t) * N ≤ (N - t) * a := by
      rw [Nat.sub_mul, Nat.sub_mul, mul_comm N a]; exact Nat.sub_le_sub_left (Nat.mul_le_mul_left t ha) _
    calc _ = ((a - t) * N) * (a.descFactorial t * N ^ t) := by rw [Nat.descFactorial_succ]; ring
      _ ≤ ((N - t) * a) * (N.descFactorial t * a ^ t) := Nat.mul_le_mul this ih
      _ = _ := by rw [Nat.descFactorial_succ]; ring

/-- The lighter side's inputs fall on the other's. -/
theorem overlay (h0 : 0 ≤ η) (h1 : η ≤ 1) (A Z : Finset J₀) :
    (avg fun τ : J₀ ≃ J₀ => η ^ #(Z.map τ.toEmbedding \ A)) ≤ ((1 - η) * (#A / Fintype.card J₀) + η) ^ #Z := by
  have e : ∀ τ : J₀ ≃ J₀, η ^ #(Z.map τ.toEmbedding \ A) =
      ∑ T ∈ Z.powerset, (if T.map τ.toEmbedding ⊆ A then (1 : ℝ) else 0) * ((1 - η) ^ #T * η ^ #(Z \ T)) := fun τ => by
    have : η ^ #(Z.map τ.toEmbedding \ A) = ∏ o ∈ Z, ((if τ o ∈ A then 1 else 0) * (1 - η) + η) := by
      rw [prod_congr rfl (g := fun o => if τ o ∈ A then 1 else η) fun o _ => by split_ifs <;> ring, prod_ite, prod_const_one, one_mul, prod_const,
        sdiff_eq_filter, filter_map, card_map]
      rfl
    rw [this, prod_add]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib, prod_const, prod_const, prod_boole, mul_assoc]
    congr 2
    simp only [subset_iff, mem_map, Equiv.coe_toEmbedding, eq_iff_iff]
    exact ⟨fun h _ ⟨o, ho, e⟩ => e ▸ h o ho, fun h o ho => h ⟨o, ho, rfl⟩⟩
  rw [avg_congr e, avg_sum, ← prod_const, prod_add]
  refine sum_le_sum fun T _ => ?_
  rw [← avg_mul_right, prod_const, prod_const, mul_pow, mul_comm ((1 - η) ^ _) ((_ / _) ^ _), mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _))
  have hm := Tkp.mean_map ⟨Equiv.refl J₀⟩ T fun Y => if Y ⊆ A then (1 : ℝ) else 0
  have hc : (0 : ℝ) < (Fintype.card J₀).choose #T := by exact_mod_cast Nat.choose_pos (card_le_univ T)
  have hp : (0 : ℝ) < (Fintype.card J₀ : ℝ) ^ #T := by
    rcases Nat.eq_zero_or_pos #T with h | h
    · simp [h]
    · have := card_le_univ T
      exact pow_pos (by exact_mod_cast (by omega)) _
  rw [sum_boole, show (powersetCard #T univ).filter (· ⊆ A) = powersetCard #T A by ext Y; simp [mem_powersetCard, and_comm], card_powersetCard] at hm
  rw [eq_div_of_mul_eq hc.ne' hm, div_pow, div_le_div_iff₀ hc hp, mul_comm (_ ^ _)]
  exact_mod_cast choose_ratio (card_le_univ A) _

/-- mix(n) of the text. -/
noncomputable def mix (B c : ℕ) (h : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 else z⁻¹ ^ n / ((B * c).choose n : ℝ) * ((1 + serQ c h z) ^ B - 1)

theorem deal_all (hc : Fintype.card J₀ = B * c) (hh : ∀ j, 0 ≤ h j) {z : ℝ} (hz : 0 < z) (U : Finset J₀) :
    (avg fun e : J₀ ≃ Fin B × Fin c => ∏ b ∈ U.image (fun o => (e o).1), h #{o ∈ U | (e o).1 = b}) ≤ mix B c h z #U := by
  have : Nonempty (J₀ ≃ Fin B × Fin c) := ⟨Fintype.equivOfCardEq (by simp [hc])⟩
  unfold mix
  split_ifs with h0
  · rw [card_eq_zero.1 h0]; simp [avg_const]
  · rw [add_comm, add_pow, sum_range_succ', pow_zero, one_pow, Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, add_sub_cancel_right, mul_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun τ _ => (deal hc h hh hz U (τ + 1)).trans_eq (by ring))
    rw [← avg_sum]
    refine avg_congr fun e => ?_
    have h1 : 0 < #(U.image fun o => (e o).1) := card_pos.2 ((card_pos.1 (by omega)).image _)
    have h2 : #(U.image fun o => (e o).1) ≤ B := by simpa using card_le_univ (U.image fun o => (e o).1)
    rw [sum_eq_single (#(U.image fun o => (e o).1) - 1) (fun τ _ hτ => if_neg (by omega)) (fun hτ => absurd (mem_range.2 (by omega)) hτ), if_pos (by omega)]

/-- Where a first sum of either side lies in the mix. -/
def spot {X : Type} (emb : J ↪ J₀) (μ : (J₀ ≃ X) × (J₀ ≃ X)) : J ⊕ J → X := Sum.elim (fun o => μ.1 (emb o)) fun o => μ.2 (emb o)
/-- The inputs that are live on either side number lo to hi. -/
def Rng {X : Type} (emb : J ↪ J₀) (lo hi : ℕ) (μ : (J₀ ≃ X) × (J₀ ≃ X)) (z : J ⊕ J → Bool) : Prop := #((zs z).image (spot emb μ)) ∈ Icc lo hi

/-- **The mix of two sides.** -/
theorem mixW_le (hc : Fintype.card J₀ = B * c) (hh : ∀ j, 0 ≤ h j) (ha : Antitone h) (emb : J ↪ J₀) {lo hi : ℕ} {η' G : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h' : (1 - η) * (hi / (B * c : ℕ)) + η ≤ η') (G0 : 0 ≤ G) (hG : ∀ n ∈ Icc lo hi, ∃ z, 0 < z ∧ mix B c h z n ≤ G * η ^ n) (z : J ⊕ J → Bool) :
    mixW h (fun (μ : (J₀ ≃ Fin B × Fin c) × (J₀ ≃ Fin B × Fin c)) o => (spot emb μ o).1) (Rng emb lo hi) z ≤
      G * (wtu η (z ∘ Sum.inl) * wtu η' (z ∘ Sum.inr)) := by
  have hw : ∀ (u : ℝ) (y : J → Bool), wtu u y = u ^ #((zs y).map emb) := fun u y => by rw [wtu, prod_ite, prod_const_one, mul_one, prod_const, card_map, zs]
  rw [hw, hw]
  set A := (zs (z ∘ Sum.inl)).map emb
  set Z := (zs (z ∘ Sum.inr)).map emb
  have hU : ∀ τ : J₀ ≃ J₀, (zs z).image (spot emb (Equiv.refl _, τ)) = A ∪ Z.map τ.toEmbedding := fun τ => by
    ext y; simp [A, Z, zs, spot, Equiv.eq_symm_apply]
  have hs : ∀ (e : J₀ ≃ Fin B × Fin c) (τ : J₀ ≃ J₀) o, spot emb (e, τ.trans e) o = e (spot emb (Equiv.refl _, τ) o) := fun e τ o => by cases o <;> rfl
  rw [mixW, avg_prod, avg_congr fun e => (avg_equiv (Equiv.equivCongr (Equiv.refl J₀) e) _).symm, avg_swap]
  refine (avg_mono (g := fun τ => (if #A ≤ hi then G * η ^ #A else 0) * η ^ #(Z.map τ.toEmbedding \ A)) fun τ => ?_).trans ?_
  · have hR : ∀ e : J₀ ≃ Fin B × Fin c, Rng emb lo hi (e, τ.trans e) z ↔ #(A ∪ Z.map τ.toEmbedding) ∈ Icc lo hi := fun e => by
      rw [Rng, funext (hs e τ), ← hU, ← card_image_of_injective _ e.injective, image_image]; congr!
    show (avg fun e : J₀ ≃ Fin B × Fin c => if Rng emb lo hi (e, τ.trans e) z then
      ∏ b ∈ (zs z).image (fun o => (spot emb (e, τ.trans e) o).1), h #{o ∈ zs z | (spot emb (e, τ.trans e) o).1 = b} else 0) ≤ _
    by_cases hn : #(A ∪ Z.map τ.toEmbedding) ∈ Icc lo hi
    · obtain ⟨x, hx, hm⟩ := hG _ hn
      rw [if_pos ((card_le_card subset_union_left).trans (mem_Icc.1 hn).2), mul_assoc, ← pow_add, add_comm, card_sdiff_add_card, union_comm]
      refine (avg_mono fun e => ?_).trans ((deal_all hc hh hx _).trans hm)
      rw [if_pos ((hR e).2 hn), ← hU, image_image]
      simp only [hs]
      refine prod_le_prod (fun b _ => hh _) fun b _ => ha ?_
      rw [filter_image]
      exact card_image_le
    · rw [avg_congr fun e => if_neg fun h => hn ((hR e).1 h), avg_zero]
      split_ifs <;> positivity
  · rw [← avg_mul_left]
    have p0 : 0 ≤ (1 - η) * (#A / Fintype.card J₀) + η := add_nonneg (mul_nonneg (by linarith) (by positivity)) h0
    have p1 : 0 ≤ η' := le_trans (add_nonneg (mul_nonneg (by linarith) (by positivity)) h0) h'
    split_ifs with hA
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left ((overlay h0 h1 A Z).trans (pow_le_pow_left₀ p0 (le_trans ?_ h') _)) (by positivity)
      rw [hc]; gcongr
    · rw [zero_mul]; positivity
end KL.Dist
