-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Law.lean. -/
import KL.Math
import FaceProof.JoinedSound
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {counts : List ℕ}
theorem Pr_mono {E E' : Raw → Prop} (h : ∀ raw, E raw → E' raw) : Pr counts E ≤ Pr counts E' := chance_le_of_imp fun _ _ => h _
theorem Pr_or (E E' : Raw → Prop) : Pr counts (fun raw => E raw ∨ E' raw) ≤ Pr counts E + Pr counts E' :=
  MeasureTheory.measure_union_le (μ := PMF.toOuterMeasure _) _ _
theorem Pr_false : Pr counts (fun _ => False) = 0 := le_antisymm (chance_never fun _ => id) zero_le
theorem up_add (a b : ℚ≥0) : up (a + b) = up a + up b := by simp [up]
theorem up_mono {a b : ℚ≥0} (h : a ≤ b) : up a ≤ up b := by simpa [up] using h
theorem up_div (a b : ℕ) (hb : b ≠ 0) : up (a / b) = (a : ℝ≥0∞) / b := by
  rw [up, NNRat.cast_div, ENNReal.coe_div (by simpa using hb)]; simp
theorem Pr_list {α : Type} (l : List α) (E : α → Raw → Prop) (err : α → ℚ≥0) (h : ∀ a ∈ l, Pr counts (E a) ≤ up (err a)) :
    Pr counts (fun raw => ∃ a ∈ l, E a raw) ≤ up (l.map err).sum := by
  induction l with
  | nil => simp [Pr_false]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, up_add]
    refine (Pr_mono fun raw => ?_).trans ((Pr_or (E a) _).trans (add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))))
    simp
theorem coinOf_val (x : ℕ) : (coinOf p x).val = 2 + x % (p - 2) := by
  have := Big.low (p := p)
  have := Nat.mod_lt x (show 0 < p - 2 by omega)
  exact ZMod.val_cast_of_lt (by omega)
theorem coinOf_ne (x : ℕ) : coinOf p x ≠ 0 ∧ coinOf p x ≠ 1 := by
  have h := coinOf_val (p := p) x
  constructor <;> intro e <;> rw [e] at h
  · rw [ZMod.val_zero] at h; omega
  · rw [ZMod.val_one] at h; omega

namespace Law
open VerifiableInference HashCore.Game

theorem step_lt {l i : ℕ} (h : i < counts.getD l 0) : (counts.take l).sum + i < (counts.take (l + 1)).sum := by
  have hl : l < counts.length := not_le.1 fun g => by rw [List.getD_eq_default _ _ g] at h; omega
  rw [List.sum_take_succ _ _ hl]; rw [List.getD_eq_getElem _ _ hl] at h; omega
theorem idx_lt {l i : ℕ} (h : i < counts.getD l 0) : (counts.take l).sum + i < counts.sum :=
  (step_lt h).trans_le (List.Sublist.sum_le_sum (List.take_sublist _ _) (by simp))
theorem idx_inj {l i l' i' : ℕ} (h : i < counts.getD l 0) (h' : i' < counts.getD l' 0) (e : (counts.take l).sum + i = (counts.take l').sum + i') :
    l = l' ∧ i = i' := by
  have := step_lt h; have := step_lt h'
  rcases lt_trichotomy l l' with g | rfl | g
  · have : (counts.take (l + 1)).sum ≤ (counts.take l').sum := List.monotone_sum_take counts g
    omega
  · omega
  · have : (counts.take (l' + 1)).sum ≤ (counts.take l).sum := List.monotone_sum_take counts g
    omega
abbrev Slot (counts : List ℕ) := {n // n ∈ List.range counts.sum}
def slot {l i : ℕ} (h : i < counts.getD l 0) : Slot counts := ⟨_, List.mem_range.2 (idx_lt h)⟩
theorem raw_at (v : Slot counts → Digest) {l i : ℕ} (h : i < counts.getD l 0) :
    rawOf counts ((List.range counts.sum).attach.map fun n => digestBytes (v n)) l i = Nat.ofBits (v (slot h)) := by
  have := idx_lt h
  rw [rawOf, if_pos h, List.getD_eq_getElem _ _ (by simpa using this)]
  simp only [List.getElem_map, List.getElem_attach, List.getElem_range]
  exact (HashCore.ofLE_le 32 _).trans (Nat.mod_eq_of_lt ((Nat.ofBits_lt_two_pow _).trans_le (by norm_num)))
open Classical in
theorem avg_ind {α : Type} [Fintype α] (E : α → Prop) : avg (fun a => if E a then 1 else 0) = (#{a | E a} : ℝ≥0∞) / Fintype.card α := by
  rw [avg, ← mul_sum, sum_boole, mul_comm, div_eq_mul_inv]
theorem few_places {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0) :
    Fintype.card ι ≤ counts.sum := by
  rw [← Fintype.card_fin counts.sum]
  exact Fintype.card_le_of_injective (fun i => ⟨_, idx_lt (inside i)⟩) fun i j e =>
    inj (Prod.ext_iff.2 (idx_inj (inside i) (inside j) (congrArg Fin.val e)))
noncomputable def digits (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) := Equiv.ofBijective (fun d => ⟨Nat.ofBits d, Nat.ofBits_lt_two_pow d⟩) <|
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun d d' e => funext fun i => by
    rw [← Nat.testBit_ofBits_lt d _ i.2, ← Nat.testBit_ofBits_lt d' _ i.2]; exact congrArg (Nat.testBit · i) (congrArg Fin.val e),
    by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]⟩
open Classical in
theorem avg_digits (n : ℕ) {ι : Type} [Fintype ι] (E : (ι → ℕ) → Prop) : avg (fun v : ι → Fin n → Bool => if E fun i => Nat.ofBits (v i) then 1 else 0) =
    (#{x : ι → Fin (2 ^ n) | E fun i => x i} : ℝ≥0∞) / (2 ^ n) ^ Fintype.card ι := by
  refine (avg_equiv (Equiv.arrowCongr (Equiv.refl ι) (digits n)) fun x => if E fun i => x i then 1 else 0).trans ?_
  rw [avg_ind, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
end Law

open Classical in
/-- Distinct strings are independent and uniform. -/
theorem law_fin {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (E : (ι → ℕ) → Prop) : Pr counts (fun raw => E fun i => raw (place i).1 (place i).2) =
      (#{x : ι → Fin (2 ^ 256) | E fun i => x i} : ℝ≥0∞) / (2 ^ 256) ^ Fintype.card ι := by
  rw [Pr, chance_avg]
  simp only [Law.raw_at _ (inside _)]
  refine Eq.trans (b := HashCore.Game.avg fun v : ι → VerifiableInference.Digest => if E fun i => Nat.ofBits (v i) then 1 else 0) (avg_pick (fun i => Law.slot (inside i)) (fun i j e => inj (Prod.ext_iff.2 (Law.idx_inj (inside i) (inside j) (congrArg Subtype.val e))))
    (fun v : ι → VerifiableInference.Digest => if E fun i => Nat.ofBits (v i) then 1 else 0)) ?_
  convert Law.avg_digits 256 E
open Classical in
/-- Distinct strings are independent and uniform. -/
theorem law_raw {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (E : (ι → ℕ) → Prop) : Pr counts (fun raw => E fun i => raw (place i).1 (place i).2) =
      (#{x ∈ Fintype.piFinset fun _ : ι => range (2 ^ 256) | E x} : ℝ≥0∞) / (2 ^ 256) ^ Fintype.card ι := by
  rw [law_fin place inj inside]
  congr 2
  refine card_bij (fun x _ i => x i) (fun x h => ?_) (fun x _ y _ e => funext fun i => Fin.ext (congrFun e i)) fun y h => ?_
  · exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (x i).2, (mem_filter.1 h).2⟩
  · exact ⟨fun i => ⟨y i, mem_range.1 (Fintype.mem_piFinset.1 (mem_filter.1 h).1 i)⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩, rfl⟩
theorem fiber_le (N q r : ℕ) : #{x ∈ range N | x % q = r} ≤ N / q + 1 := by
  rw [← card_range (N / q + 1)]
  refine card_le_card_of_injOn (· / q) (fun x h => ?_) fun x h y h' e => ?_
  · exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 h).1).le))
  · rw [← Nat.div_add_mod x q, ← Nat.div_add_mod y q, (mem_filter.1 h).2, (mem_filter.1 h').2]; exact congrArg (q * · + r) e
theorem fiber_ge (N : ℕ) {q r : ℕ} (h : r < q) : N / q ≤ #{x ∈ range N | x % q = r} := by
  rw [← card_range (N / q)]
  refine card_le_card_of_injOn (q * · + r) (fun x hx => mem_filter.2 ⟨mem_range.2 ?_, ?_⟩) fun x _ y _ e => ?_
  · have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (mem_range.1 hx))
    have := Nat.mul_div_le N q
    rw [Nat.mul_succ] at *; show q * x + r < N; omega
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e)
theorem pow_le_slack {q : ℚ≥0} {k : ℕ} (hq : q ≤ 1 + 1 / 2 ^ 125) (hk : k ≤ 2 ^ 60) : q ^ k ≤ slack := by
  have (n : ℕ) (hn : n ≤ 2 ^ 60) : (1 + 1 / 2 ^ 125 : ℚ) ^ n ≤ 1 + n / 2 ^ 124 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 : (n : ℚ) ≤ 2 ^ 60 := by exact_mod_cast (by omega : n ≤ 2 ^ 60)
      rw [pow_succ]; push_cast
      refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
      linarith
  refine (pow_le_pow_left₀ zero_le hq k).trans ?_
  rw [← NNRat.coe_le_coe, slack]; push_cast
  have h2 : (k : ℚ) ≤ 2 ^ 60 := by exact_mod_cast hk
  refine (this k hk).trans ?_
  linarith
/-- From counts to the errors. -/
theorem ratio_le {a c M q k k' : ℕ} (hq : 0 < q) (h : 2 ^ 125 * (M * q) ≤ (2 ^ 125 + 1) * (c * 2 ^ 256)) (hk : k ≤ 2 ^ 60) (b : ℕ)
    (ha : a * (2 ^ 256) ^ k ≤ b * M ^ k * (2 ^ 256) ^ k') : (a : ℝ≥0∞) / (2 ^ 256) ^ k' ≤ up (slack * b * (c / q) ^ k) := by
  have e := up_div a ((2 ^ 256) ^ k') (by positivity)
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at e
  rw [← e]
  refine up_mono ?_
  generalize hN : (2 : ℕ) ^ 256 = N at h ha
  have hN0 : (0 : ℚ≥0) < N := by rw [← hN]; positivity
  rw [show (2 : ℚ≥0) ^ 256 = N by rw [← hN, Nat.cast_pow, Nat.cast_ofNat]]
  have hq' : (0 : ℚ≥0) < q := by exact_mod_cast hq
  have h1 : (M : ℚ≥0) / N ≤ (1 + 1 / 2 ^ 125) * (c / q) := by
    rw [div_le_iff₀ hN0]
    refine le_of_mul_le_mul_left (a := (2 ^ 125 * q : ℚ≥0)) ?_ (by positivity)
    calc _ = ((2 ^ 125 * (M * q) : ℕ) : ℚ≥0) := by push_cast; ring
      _ ≤ ((2 ^ 125 + 1) * (c * N) : ℕ) := by exact_mod_cast h
      _ = _ := by push_cast; field_simp; ring
  calc (a : ℚ≥0) / N ^ k' ≤ b * (M / N) ^ k := by
        rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast ha
    _ ≤ b * (slack * (c / q) ^ k) := by
        refine mul_le_mul_right ((pow_le_pow_left₀ zero_le h1 k).trans ?_) _
        rw [mul_pow]; exact mul_le_mul_left (pow_le_slack le_rfl hk) _
    _ = _ := by ring
open Classical in
/-- Coins against uniform elements. -/
theorem law_field {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < counts.getD (place i).1 0)
    (few : counts.sum ≤ 2 ^ 60) (E : (ι → ZMod p) → Prop) :
    Pr counts (fun raw => E fun i => coinsOf p raw (place i).1 (place i).2) ≤ up (slack * #{x : ι → ZMod p | E x} / p ^ Fintype.card ι) := by
  have low := Big.low (p := p)
  have high := Big.high (p := p)
  refine (law_raw place inj inside fun x => E fun i => coinOf p (x i)).trans_le ?_
  refine (ratio_le (c := 1) (M := 2 ^ 256 / (p - 2) + 1) (q := p) (by omega) ?_ ((Law.few_places place inj inside).trans few) #{x : ι → ZMod p | E x}
    (Nat.mul_le_mul_right _ ?_)).trans_eq (congrArg up (by rw [Nat.cast_one, one_div, inv_pow, div_eq_mul_inv]))
  · obtain ⟨s, rfl⟩ : ∃ s, p = s + 2 := ⟨p - 2, by omega⟩
    rw [Nat.add_sub_cancel]
    have h1 := Nat.div_mul_le_self (2 ^ 256) s
    generalize 2 ^ 256 / s = t at *
    have h2 : t * 2 ^ 127 ≤ t * s := Nat.mul_le_mul_left t (by omega)
    have h3 : (t + 1) * (s + 2) = t * s + 2 * t + s + 2 := by ring
    omega
  · rw [mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := fun (x : ι → ℕ) i => coinOf p (x i)) (fun x h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩) _ fun y _ => ?_
    refine (card_le_card (t := Fintype.piFinset fun i => {x ∈ range (2 ^ 256) | x % (p - 2) = (y i).val - 2}) fun x h => ?_).trans ?_
    · refine Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨Fintype.mem_piFinset.1 (mem_filter.1 (mem_filter.1 h).1).1 i, ?_⟩
      rw [← (mem_filter.1 h).2, coinOf_val]; omega
    · rw [Fintype.card_piFinset, ← card_univ]; exact prod_le_pow_card _ _ _ fun i _ => fiber_le _ _ _
open Classical in
/-- Distinct bits (label, number of the bit) are independent and uniform. -/
theorem law_bits {ι : Type} [Fintype ι] (place : ι → ℕ × ℕ) (inj : Injective place) (inside : ∀ i, (place i).2 < 256 * counts.getD (place i).1 0)
    (E : (ι → Bool) → Prop) : Pr counts (fun raw => E fun i => (raw (place i).1 ((place i).2 / 256)).testBit ((place i).2 % 256)) =
      up (#{x : ι → Bool | E x} / 2 ^ Fintype.card ι) := by
  have ins (i) : (place i).2 / 256 < counts.getD (place i).1 0 := by have := inside i; omega
  have low (i) : (place i).2 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  rw [Pr, chance_avg]
  simp only [Law.raw_at _ (ins _), Nat.testBit_ofBits_lt _ _ (low _)]
  let at' (i : ι) : Law.Slot counts × Fin 256 := (Law.slot (ins i), ⟨_, low i⟩)
  refine Eq.trans (by convert HashCore.Game.avg_equiv (Equiv.curry (Law.Slot counts) (Fin 256) Bool).symm fun x => if E fun i => x (at' i) then 1 else 0; rfl) ?_
  refine Eq.trans (b := HashCore.Game.avg fun v : ι → Bool => if E v then 1 else 0) (avg_pick at' (fun i j e => inj ?_) fun v : ι → Bool => if E v then 1 else 0) ?_
  · have h1 := Law.idx_inj (ins i) (ins j) (congrArg (·.1.1) e)
    have h2 : (place i).2 % 256 = (place j).2 % 256 := congrArg (·.2.1) e
    exact Prod.ext h1.1 (by omega)
  · rw [Law.avg_ind, Fintype.card_fun, Fintype.card_bool, ← up_div _ _ (by positivity)]; push_cast; rfl
end KL
