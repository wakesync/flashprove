-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HalfPair.lean: two uniform folds of the rows at half the distance. -/
import KL.HalfRound
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat Classical
variable {F : Type} [Field F] {r y K x x' : List ℕ → F} {n m e top : ℕ} {rows : List ℕ}
/-- At most one matrix is near. -/
theorem near_unique (far : distF K n m (2 * e)) (a : sumsF x K y n m rows) (a' : sumsF x' K y n m rows) (b : closeF x r n rows e) (b' : closeF x' r n rows e)
    (i) (hi : i < n) (l) (hl : In l rows) : x (i :: l) = x' (i :: l) := by
  obtain ⟨B, hB, b⟩ := b
  obtain ⟨C, hC, b'⟩ := b'
  refine sub_eq_zero.1 (far (fun i => x (i :: l) - x' (i :: l)) (B ∪ C) ((card_union_le ..).trans (by omega)) (fun t ht => ?_) (fun j hj out => ?_) i hi)
  · simp only [sub_mul, sum_sub_distrib, ← a t ht l hl, ← a' t ht l hl, sub_self]
  · rw [mem_union, not_or] at out
    rw [b j hj out.1 l hl, b' j hj out.2 l hl, sub_self]
namespace Pair
def fold (c : Fin (top + 1) → F) (f : List ℕ → F) (l : List ℕ) : F := ∑ j, c j * f (l.headD 0 :: j :: l.tail)
variable (r y K n m rows) in
/-- x explains the fold under c by changes inside B. -/
def By (B : Finset ℕ) (c : Fin (top + 1) → F) (x : List ℕ → F) : Prop := sumsF x K (fold c y) n m rows ∧ ∀ i < n, i ∉ B → ∀ l, In l rows → x (i :: l) = fold c r (i :: l)
variable {B : Finset ℕ} {c c' : Fin (top + 1) → F}
theorem fold_mix (s t : F) (f l) : fold (s • c + t • c') f l = s * fold c f l + t * fold c' f l := by
  simp [fold, mul_sum, ← sum_add_distrib, add_mul, mul_assoc]
theorem By.mix (h : By r y K n m rows B c x) (h' : By r y K n m rows B c' x') (s t : F) : By r y K n m rows B (s • c + t • c') (s • x + t • x') :=
  ⟨fun o ho l hl => by simp [fold_mix, h.1 o ho l hl, h'.1 o ho l hl, mul_sum, ← sum_add_distrib, add_mul, mul_assoc],
    fun i hi out l hl => by simp [fold_mix, h.2 i hi out l hl, h'.2 i hi out l hl]⟩
variable [Fintype F]
/-- The folds that one set explains are a proper subspace. -/
theorem thin (no : ¬ nearF r y K n m (top :: rows) e) (hB : #B ≤ e) : #{c : Fin (top + 1) → F | ∃ x, By r y K n m rows B c x} * Fintype.card F ≤ Fintype.card (Fin (top + 1) → F) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (top + 1), ¬ ∃ x, By r y K n m rows B (Pi.single j 1) x := by
    refine not_forall.1 fun all => no ?_
    choose X hX using all
    have unit (j : Fin (top + 1)) (f : List ℕ → F) (i l) : fold (Pi.single j 1) f (i :: l) = f (i :: j :: l) := by simp [fold, Pi.single_apply]
    refine ⟨fun l => X (Fin.ofNat _ (l.getD 1 0)) (l.headD 0 :: l.drop 2), fun o ho l hl => ?_, B, hB, fun i hi out l hl => ?_⟩
    all_goals obtain _ | @⟨j, _, l, _, hj, hl⟩ := hl
    all_goals lift j to Fin (top + 1) using Nat.lt_succ_of_le hj
    · simpa [unit] using (hX j).1 o ho l hl
    · simpa [unit] using (hX j).2 i hi out l hl
  rw [← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun q => q.1 + q.2 • Pi.single j 1) (fun _ _ => mem_univ _) fun ⟨c, s⟩ h ⟨c', t⟩ h' eq => ?_
  obtain ⟨x, hx⟩ := (mem_filter.1 (mem_product.1 h).1).2
  obtain ⟨x', hx'⟩ := (mem_filter.1 (mem_product.1 h').1).2
  obtain rfl : s = t := by_contra fun ne => hj ⟨_, by
    convert hx.mix hx' (t - s)⁻¹ (-(t - s)⁻¹) using 1
    have := sub_ne_zero.2 (Ne.symm ne)
    funext i
    have e := congrFun eq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e ⊢
    field_simp; linear_combination -e⟩
  exact Prod.ext (add_right_cancel eq) rfl
theorem count (far : distF K n m (2 * e)) (no : ¬ nearF r y K n m (top :: rows) e) :
    #{q : (Fin (top + 1) → F) × (Fin (top + 1) → F) | ∃ B x x', #B ≤ e ∧ By r y K n m rows B q.1 x ∧ By r y K n m rows B q.2 x'} * (Fintype.card F - e) ≤
      Fintype.card (Fin (top + 1) → F) * Fintype.card (Fin (top + 1) → F) := by
  obtain ⟨J, small, hJ⟩ : ∃ J : (Fin (top + 1) → F) → Finset ℕ, (∀ c, #(J c) ≤ e) ∧ ∀ c B x, #B ≤ e → By r y K n m rows B c x → ∃ x, By r y K n m rows (J c) c x := by
    have (c : Fin (top + 1) → F) : ∃ J : Finset ℕ, #J ≤ e ∧ ∀ B x, #B ≤ e → By r y K n m rows B c x → ∃ x, By r y K n m rows J c x := by
      by_cases h : ∃ B x, #B ≤ e ∧ By r y K n m rows B c x
      · obtain ⟨B, x, a, b⟩ := h; exact ⟨B, a, fun _ _ _ _ => ⟨x, b⟩⟩
      · exact ⟨∅, by simp, fun B x a b => absurd ⟨B, x, a, b⟩ h⟩
    choose J a b using this
    exact ⟨J, a, b⟩
  let U (c) : Finset (Fin (top + 1) → F) := {c' | ∃ x, By r y K n m rows (J c) c' x}
  refine (card_mul_le_card_mul (t := univ) (n := ∑ c, #(U c)) (fun q (t : F) => q.2 ∈ U ((1 : F) • q.1 + t • q.2)) (Prod.forall.2 fun c c' h => ?_) fun t _ => ?_).trans ?_
  · obtain ⟨B, x, x', hB, a, b⟩ := (mem_filter.1 h).2
    have : ∀ i, ∃ s : F, ∀ t, (∀ l, In l rows → ((1 : F) • x + t • x') (i :: l) = fold ((1 : F) • c + t • c') r (i :: l)) → t ≠ s → ∀ l, In l rows → x' (i :: l) = fold c' r (i :: l) := fun i => by
      by_cases h : ∃ l, In l rows ∧ x' (i :: l) ≠ fold c' r (i :: l)
      · obtain ⟨l, hl, ne⟩ := h
        refine ⟨(fold c r (i :: l) - x (i :: l)) / (x' (i :: l) - fold c' r (i :: l)), fun t ht u => absurd (eq_div_of_mul_eq (sub_ne_zero.2 ne) ?_) u⟩
        have := ht l hl
        simp only [fold_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linear_combination this
      · exact ⟨0, fun _ _ _ l hl => not_not.1 fun ne => h ⟨l, hl, ne⟩⟩
    choose s hs using this
    refine le_trans ?_ (card_le_card (s := univ \ B.image s) fun t ht => (mem_bipartiteAbove _).2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, x', b.1, fun i hi out => ?_⟩⟩)
    · rw [card_univ_sdiff]; exact Nat.sub_le_sub_left (card_image_le.trans hB) _
    · by_cases mem : i ∈ B
      swap; · exact b.2 i hi mem
      obtain ⟨u, hu⟩ := hJ _ _ _ hB (a.mix b 1 t)
      exact hs i t (fun l hl => (near_unique far (a.mix b 1 t).1 hu.1 ⟨B, hB, (a.mix b 1 t).2⟩ ⟨_, small _, hu.2⟩ i hi l hl).trans (hu.2 i hi out l hl))
        fun eq => (mem_sdiff.1 ht).2 (mem_image.2 ⟨i, mem, eq.symm⟩)
  · rw [← card_sigma]
    refine card_le_card_of_injOn (fun q => ⟨(1 : F) • q.1 + t • q.2, q.2⟩) (fun q h => mem_sigma.2 ⟨mem_univ _, ((mem_bipartiteBelow _).1 h).2⟩) fun ⟨a, b⟩ _ ⟨a', b'⟩ _ eq => ?_
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 eq
    obtain rfl := eq_of_heq e2
    simpa using e1
  · rw [mul_comm, sum_mul]
    exact sum_le_card_nsmul _ _ _ fun c _ => thin no (small c)
end Pair

variable {p : ℕ} [Big p] {counts : List ℕ}
/-- **Two folds.** -/
theorem half_pair (l top : ℕ) (inside : 2 * (top + 1) ≤ counts.getD l 0) (few : counts.sum ≤ 2 ^ 60) {r y K : List ℕ → ZMod p} (M) {n m e : ℕ} (rows) (low : e < p) (far : distF K n m (2 * e)) :
    Pr counts (fun raw => nearF (cornersF M (coinsOf p raw l) top r) (cornersF M (coinsOf p raw l) top y) K n m (1 :: 1 :: rows) e ∧ ¬ nearF r y K n m (top :: rows) e) ≤ up (errPair p e) := by
  refine Pr_unless fun no => ?_
  refine (Pr_mono fun raw h => ?_).trans ((law_field (p := p) (ι := Fin (top + 1) ⊕ Fin (top + 1)) (fun j => (l, finSumFinEquiv j))
    (fun s s' e => finSumFinEquiv.injective (Fin.ext (congrArg Prod.snd e))) (fun j => (finSumFinEquiv j).2.trans_le (by dsimp only; omega)) few
    fun c => ∃ B x x', #B ≤ e ∧ Pair.By r y K n m rows B (c ∘ .inl) x ∧ Pair.By r y K n m rows B (c ∘ .inr) x').trans (up_mono ?_))
  · obtain ⟨x, a, B, hB, b⟩ := h
    have half (s : ℕ) (hs : s ≤ 1) : Pair.By r y K n m rows B (fun j : Fin (top + 1) => coinsOf p raw l ((top + 1) * (s % 2) + j)) fun l => x (l.headD 0 :: s :: 1 :: l.tail) :=
      ⟨fun o ho l hl => by simpa [cornersF, Pair.fold, sum_range] using a o ho _ (.cons hs (.cons le_rfl hl)),
        fun i hi out l hl => by simpa [cornersF, Pair.fold, sum_range] using b i hi out _ (.cons hs (.cons le_rfl hl))⟩
    exact ⟨B, _, _, hB, by simpa [comp_def] using half 0 zero_le_one, by simpa [comp_def, add_comm (top + 1)] using half 1 le_rfl⟩
  · have := Pair.count far no
    rw [Fintype.card_fun, ZMod.card, ← pow_add, ← Fintype.card_sum, ← card_equiv (Equiv.sumArrowEquivProdArrow ..) (s := {c | ∃ B x x', #B ≤ e ∧ Pair.By r y K n m rows B (c ∘ .inl) x ∧ Pair.By r y K n m rows B (c ∘ .inr) x'})
      fun x => by simp [Equiv.sumArrowEquivProdArrow]] at this
    rw [errPair, div_le_div_iff₀ (pow_pos (by exact_mod_cast Nat.zero_lt_of_lt low) _) (by exact_mod_cast Nat.sub_pos_of_lt low), mul_assoc]
    refine mul_le_mul_right ?_ _
    norm_cast
    convert this
end KL
