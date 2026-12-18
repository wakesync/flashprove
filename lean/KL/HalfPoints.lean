-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HalfPoints.lean: samples of the held sums tell near matrices apart, at all later coins. -/
import KL.HalfPair
import KL.Zero
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat Classical
section
variable {F : Type} [Field F] {ι : Type}
theorem deg_line {f : (ι → F) → F} (h : Deg 1 f) (j : ℕ) : Deg 1 fun c => lineWeights (f c) j := by
  unfold lineWeights; split
  · exact h
  · simpa [sub_eq_add_neg] using (Deg.const 1).add ((Deg.const (d := 0) (-1)).mul h)
theorem deg_eq {w : (ι → F) → ℕ → F} (hw : ∀ b, Deg 1 (w · b)) (h : ℕ) : ∀ g, Deg g fun c => eqF (w c) g h
  | 0 => .const 1
  | g + 1 => by simpa only [eqF, prod_range_succ] using (deg_eq hw h g).mul (deg_line (hw g) _)
theorem deg_folds {w : (ι → F) → ℕ → F} (hw : ∀ b, Deg 1 (w · b)) (l) : ∀ (js : List ℕ) {d} {f : (ι → F) → List ℕ → F}, (∀ l, Deg d (f · l)) → Deg (js.length + d) fun c => foldsF (js.map (w c)) (f c) l
  | [], _, _, h => by simpa [foldsF] using h l
  | j :: js, _, _, h => (deg_folds hw l js fun _ => Deg.sum (fun _ => (deg_line (hw j) _).mul (h _)) _).mono (by simp; omega)
theorem folds_bits (i : ℕ) : ∀ {l : List ℕ} (_ : ∀ b ∈ l, b ≤ 1) (x : List ℕ → F), foldsF (l.map (↑)) x [i] = x (i :: l)
  | [], _, _ => rfl
  | b :: l, h, x => by
    rw [List.map_cons, folds_cons, folds_bits i fun c hc => h c (.tail _ hc), fold_line]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by have := h b (.head _); omega
    all_goals simp
theorem eq_bits {g h h₀ : ℕ} (a : h < 2 ^ g) (a₀ : h₀ < 2 ^ g) {w : ℕ → F} (hw : ∀ b < g, w b = (h₀ / 2 ^ b % 2 : ℕ)) : eqF w g h = if h = h₀ then 1 else 0 := by
  have each b (hb : b ∈ range g) : lineWeights (w b) (h / 2 ^ b % 2) = if h.testBit b = h₀.testBit b then 1 else 0 := by
    rw [hw b (mem_range.1 hb), Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (h / 2 ^ b) with u | u <;> rcases Nat.mod_two_eq_zero_or_one (h₀ / 2 ^ b) with v | v <;> simp [u, v, lineWeights]
  rw [eqF, prod_congr rfl each, prod_boole]
  refine if_congr ⟨fun all => Nat.eq_of_testBit_eq fun b => ?_, fun e _ _ => e ▸ rfl⟩ rfl rfl
  by_cases hb : b < g
  · exact all b (mem_range.2 hb)
  · have := Nat.pow_le_pow_right two_pos (not_lt.1 hb)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
def widen {n : ℕ} (w : Fin n → F) (b : ℕ) : F := if h : b < n then w ⟨b, h⟩ else 0
end

variable {p : ℕ} [Big p] {counts : List ℕ} {r y K : List ℕ → ZMod p} {n m e held g k count : ℕ}
/-- A sample of a matrix whose held sums aren't 0 seldom is. -/
theorem sample_zeros (fits : held ≤ 2 ^ g) {D : List ℕ → ZMod p} {i h : ℕ} {l : List ℕ} (hi : i < k + 2) (hl : In l (.replicate (k + 2 - (i + 1)) 1)) (hh : h < held) (ne : ∑ j ∈ range n, D (j :: l) * K [j, m + h] ≠ 0) :
    ∃ b : Fin 2, (#{w : Fin (g + k) → ZMod p | sampleF (heldF K m held g (widen w)) n ((pointF g k (widen w) b).drop (i + 1)) D = 0} / p ^ (g + k) : ℚ≥0) ≤ (g + k : ℕ) / p := by
  have len : l.length = k + 2 - (i + 1) := by simpa using hl.length_eq
  have bits b (hb : b ∈ l) : b ≤ 1 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    simpa using List.forall₂_iff_get.1 hl |>.2 j hj (by simp; omega)
  obtain ⟨b, l', full⟩ := List.exists_cons_of_length_pos (l := .replicate i 0 ++ l) (by simp; omega)
  have len' : l'.length = k := by have := congrArg List.length full; simp at this; omega
  have hb : b < 2 := by
    rcases List.mem_append.1 (full ▸ List.mem_cons_self) with a | a
    exacts [by rw [List.eq_of_mem_replicate a]; omega, Nat.lt_succ_of_le (bits b a)]
  have hw (j) : Deg 1 fun w : Fin (g + k) → ZMod p => widen w j := by unfold widen; split; exacts [.var _, .const _]
  refine ⟨⟨b, hb⟩, Deg.zeros (x0 := fun j => (if j.1 < g then h / 2 ^ j.1 % 2 else l'.getD (j - g) 0 : ℕ)) (Deg.sum (fun j => (Deg.mul ?_ (Deg.sum (fun _ => (deg_eq hw _ g).mul (.const (d := 0) _)) _)).mono (add_comm k g).le) _) ?_⟩
  · cases i with
    | zero => simpa [pointF, folds_cons] using deg_folds (fun j => hw (g + j)) [j] (.range k) (d := 0) (f := fun _ => foldF (lineWeights (b : ZMod p)) 1 D) fun _ => .const _
    | succ i => simpa [pointF] using (deg_folds (fun j => hw (g + j)) [j] ((List.range k).drop i) (d := 0) (f := fun _ => D) fun _ => .const _).mono (d' := k) (by simp)
  · refine mt (Eq.trans (sum_congr rfl fun j _ => ?_)) ne
    rw [← folds_bits j bits D, heldF, sum_congr rfl fun h' a => by rw [eq_bits ((mem_range.1 a).trans_le fits) (hh.trans_le fits) fun c hc => by simp [widen, hc, hc.trans_le]]]
    congr 2
    · rw [← List.drop_left' (l₂ := l) (List.length_replicate (n := i) (a := 0)), full, List.map_drop, pointF, List.drop_succ_cons, List.map_cons]
      congr 2
      exact List.ext_getElem (by simp [len']) fun j a _ => by simp at a; simp [widen, ← len', a]
    · simp [hh]
theorem points_count (near : distF K n m (2 * e)) (far : distF K n (m + held) (3 * e)) (fits : held ≤ 2 ^ g) :
    (#{w : Fin count → Fin (g + k) → ZMod p | ¬ tellsF r y K n m e (k + 2) (fun s : Fin count × Fin 2 => heldF K m held g (widen (w s.1))) fun s => pointF g k (widen (w s.1)) s.2} / p ^ (count * (g + k)) : ℚ≥0) ≤
      (k + 2) * p ^ (k + 4) * ((g + k : ℕ) / p) ^ count := by
  let E (ts : List (ZMod p)) (t : Fin 3 → ZMod p) : Finset (Fin count → Fin (g + k) → ZMod p) := {w | ∃ x : Fin 3 → List ℕ → ZMod p, (∀ j, levelF r y K n m e (k + 2) (ts ++ [t j]) (x j)) ∧
    let D := (t 2 - t 0) • (x 1 - x 0) - (t 1 - t 0) • (x 2 - x 0)
    (∀ s : Fin count × Fin 2, sampleF (heldF K m held g (widen (w s.1))) n ((pointF g k (widen (w s.1)) s.2).drop (ts.length + 1)) D = 0) ∧ ¬ ∀ i < n, ∀ l, In l (.replicate (k + 2 - (ts.length + 1)) 1) → D (i :: l) = 0}
  have each ts t (low : ts.length < k + 2) : (#(E ts t) / p ^ (count * (g + k)) : ℚ≥0) ≤ ((g + k : ℕ) / p) ^ count := by
    obtain h | ⟨w₀, h⟩ := (E ts t).eq_empty_or_nonempty
    · simp [h]
    obtain ⟨x, hx, -, ne⟩ := (mem_filter.1 h).2
    simp only [levelF, List.length_append, List.length_singleton] at hx
    generalize hD : (t 2 - t 0) • (x 1 - x 0) - (t 1 - t 0) • (x 2 - x 0) = D at ne
    replace hD l : D l = (t 2 - t 0) * (x 1 l - x 0 l) - (t 1 - t 0) * (x 2 l - x 0 l) := hD ▸ rfl
    obtain ⟨l, hl, h, hh, ne⟩ : ∃ l, In l (.replicate (k + 2 - (ts.length + 1)) 1) ∧ ∃ h < held, ∑ j ∈ range n, D (j :: l) * K [j, m + h] ≠ 0 := by
      refine by_contra fun no => ne fun i hi l hl => ?_
      choose B hB same using fun j => (hx j).2
      refine far (fun i => D (i :: l)) (univ.biUnion B) (card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun j _ => hB j).trans (by simp))) (fun o ho => ?_) (fun i hi out => ?_) i hi
      · by_cases a : o < m
        · simp only [hD, sub_mul (_ * _), mul_assoc, sub_mul (x _ _), sum_sub_distrib, ← mul_sum, ← (hx _).1 o a l hl, folds_last]; ring
        · exact not_not.1 fun b => no ⟨l, hl, o - m, by omega, by rwa [Nat.add_sub_cancel' (not_lt.1 a)]⟩
      · simp only [hD, same _ i hi (fun a => out (mem_biUnion.2 ⟨_, mem_univ _, a⟩)) l hl, folds_last]; ring
    obtain ⟨b, hb⟩ := sample_zeros fits low hl hh ne
    refine le_trans ?_ (pow_le_pow_left₀ zero_le hb count)
    rw [div_pow, ← pow_mul, mul_comm count, ← Nat.cast_pow (#_), ← Fintype.card_piFinset_const]
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 (card_le_card fun w hw => Fintype.mem_piFinset.2 fun j => mem_filter.2 ⟨mem_univ _, ?_⟩)) zero_le
    obtain ⟨x', hx', zero, -⟩ := (mem_filter.1 hw).2
    simp only [levelF, List.length_append, List.length_singleton] at hx'
    rw [sample_mix (x₁ := 0) (x₂ := 0) 1 0 0 fun i hi l hl => ?_, zero (j, b)]
    · simp
    · simp [hD, near_unique near (hx _).1 (hx' _).1 (hx _).2 (hx' _).2 i hi l (by simpa [pointF] using hl)]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.2 ((card_le_card fun w hw => ?_).trans (card_biUnion_le (s := univ)
    (t := fun u : Fin (k + 2) × (Fin (k + 1) → ZMod p) × (Fin 3 → ZMod p) => E ((List.ofFn u.2.1).take u.1) u.2.2)))) zero_le) ?_
  · have := (mem_filter.1 hw).2
    simp only [tellsF, not_forall] at this
    obtain ⟨ts, t, x, low, hx, zero, ne⟩ := this
    refine mem_biUnion.2 ⟨(⟨_, low⟩, fun j => ts.getD j 0, t), mem_univ _, ?_⟩
    rw [show List.take _ _ = ts from List.ext_getElem (by simp; omega) fun j _ a => by simp [a, -List.ofFn_succ]]
    exact mem_filter.2 ⟨mem_univ _, x, hx, zero, by simpa only [not_forall] using ne⟩
  · rw [Nat.cast_sum, sum_div]
    refine (sum_le_card_nsmul _ _ _ fun u _ => each _ _ ((List.length_take_le ..).trans_lt u.1.2)).trans_eq ?_
    simp [← pow_add]
/-- An event that is rare in some coins, whatever the others are. -/
theorem law_given {ι κ : Type} [Fintype ι] [Fintype κ] (place : ι ⊕ κ → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0) (few : counts.sum ≤ 2 ^ 60)
    (E : (ι → ZMod p) → (κ → ZMod p) → Prop) {q : ℚ≥0} (h : ∀ c, (#{w | E c w} / p ^ Fintype.card κ : ℚ≥0) ≤ q) :
    Pr counts (fun raw => E (fun i => coinsOf p raw (place (.inl i)).1 (place (.inl i)).2) fun i => coinsOf p raw (place (.inr i)).1 (place (.inr i)).2) ≤ up (slack * q) := by
  refine (law_field (p := p) place inj inside few fun x => E (x ∘ .inl) (x ∘ .inr)).trans (up_mono ?_)
  have pos : (0 : ℚ≥0) < p := by exact_mod_cast (Big.prime (p := p)).pos
  rw [mul_div_assoc, card_equiv ((Equiv.sumArrowEquivProdArrow ..).trans (Equiv.sigmaEquivProd ..).symm) (t := univ.sigma fun c => {w | E c w}) fun x => by simp [Equiv.sumArrowEquivProdArrow],
    card_sigma, Nat.cast_sum, Fintype.card_sum, pow_add, mul_comm (_ ^ _), ← div_div, sum_div]
  refine mul_le_mul_right ((div_le_iff₀' (by positivity)).2 ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans_eq (by simp))) _
/-- **The points**, drawn with the corners' coins. -/
theorem half_points (l top : ℕ) (label : ℕ → ℕ → ℕ) (inside : 2 * (top + 1) ≤ counts.getD l 0) (each : ∀ j < count, ∀ b < g + k, 0 < counts.getD (label j b) 0)
    (apart : (l :: (List.range count ×ˢ List.range (g + k)).map (uncurry label)).Nodup) (few : counts.sum ≤ 2 ^ 60) (M) (near : distF K n m (2 * e)) (far : distF K n (m + held) (3 * e)) (fits : held ≤ 2 ^ g) :
    Pr counts (fun raw => ¬ tellsF (cornersF M (coinsOf p raw l) top r) (cornersF M (coinsOf p raw l) top y) K n m e (k + 2)
      (fun s : Fin count × Fin 2 => heldF K m held g fun b => coinsOf p raw (label s.1 b) 0) fun s => pointF g k (fun b => coinsOf p raw (label s.1 b) 0) s.2) ≤ up (errPoints p k g count) := by
  have mem (s : Fin count × Fin (g + k)) : (s.1.1, s.2.1) ∈ List.range count ×ˢ List.range (g + k) := by simp
  rw [List.nodup_cons] at apart
  refine (Pr_mono fun raw h => ?_).trans (law_given (ι := Fin (counts.getD l 0)) (κ := Fin count × Fin (g + k)) (Sum.elim (fun i => (l, i)) fun s => (label s.1 s.2, 0))
    (Injective.sumElim (fun _ _ e => Fin.ext (congrArg Prod.snd e)) (fun s s' e => ?_) fun _ s e => apart.1 (List.mem_map.2 ⟨_, mem s, (congrArg Prod.fst e).symm⟩))
    (Sum.forall.2 ⟨(·.2), fun s => each _ s.1.2 _ s.2.2⟩) few (fun c w => ¬ tellsF (cornersF M (widen c) top r) (cornersF M (widen c) top y) K n m e (k + 2)
      (fun s : Fin count × Fin 2 => heldF K m held g (widen (curry w s.1))) fun s => pointF g k (widen (curry w s.1)) s.2) fun c => ?_)
  · have this (f) : cornersF M (coinsOf p raw l) top f = cornersF M (widen fun i : Fin (counts.getD l 0) => coinsOf p raw l i) top f := funext fun x => sum_congr rfl fun j hj => by
      rw [widen, dif_pos (by have := mem_range.1 hj; rcases Nat.mod_two_eq_zero_or_one (x.getD 1 0) with a | a <;> rw [a] <;> omega)]
    simp only [Sum.elim_inl, Sum.elim_inr, ← this]
    convert h using 3
    · exact funext fun i => sum_congr rfl fun _ _ => congrArg (· * _) (prod_congr rfl fun b hb => congrArg (lineWeights · _) (dif_pos (by have := mem_range.1 hb; omega)))
    · exact congrArg (_ :: _ :: ·) (List.map_congr_left fun b hb => dif_pos (by have := List.mem_range.1 hb; omega))
  · have := List.inj_on_of_nodup_map apart.2 (mem s) (mem s') (congrArg Prod.fst e)
    exact Prod.ext (Fin.ext (congrArg Prod.fst this)) (Fin.ext (congrArg Prod.snd this))
  · convert points_count (count := count) (k := k) near far fits using 3
    · exact card_equiv (Equiv.curry ..) fun w => by simp only [mem_filter, mem_univ]; rfl
    · simp
end KL
