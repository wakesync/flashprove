-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NetLaw.lean: numbers that aren't all 0 seldom vanish under a net. -/
import KL.Draws
namespace KL
open Finset Function FlashProve
open scoped ENNReal NNRat
def errNet (q items trials : ℕ) : ℚ≥0 := slack * (1 / q + 1 / 2 ^ items) ^ trials
variable {A : Type} [AddCommGroup A] {n q : ℕ} {v : ℕ → A} {i₀ : ℕ}
/-- The sum of a bucket under the rows' shifts. -/
def bucketSum (n q : ℕ) (v : ℕ → A) (y : ℕ → ℕ) (k : ℕ) : A := ∑ i ∈ range n, if (i % (q - 1) + y (i / (q - 1)) % q) % q = k then v i else 0
/-- One shift at most of a row that isn't 0 cancels the other rows. -/
theorem one_shift (hq : q.Prime) (hi : i₀ < n) (ne : v i₀ ≠ 0) {y y' : ℕ → ℕ} (same : ∀ r ≠ i₀ / (q - 1), y r = y' r)
    (h : ∀ k < q, bucketSum n q v y k = 0) (h' : ∀ k < q, bucketSum n q v y' k = 0) : y (i₀ / (q - 1)) % q = y' (i₀ / (q - 1)) % q := by
  have := Fact.mk hq
  have two := hq.two_le
  let w (a : ZMod q) : A := ∑ i ∈ range n, if i / (q - 1) = i₀ / (q - 1) ∧ ((i % (q - 1) : ℕ) : ZMod q) = a then v i else 0
  have cast {i j : ℕ} (hi : i < q) (hj : j < q) (e : (i : ZMod q) = j) : i = j := by rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
  have low (i) : i % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
  have hit (i s : ℕ) (k : ZMod q) : (i + s % q) % q = k.val ↔ (i : ZMod q) = k - s := by
    rw [eq_sub_iff_add_eq, ← ZMod.val_natCast, (ZMod.val_injective q).eq_iff]; simp
  have step (k : ZMod q) : w (k - y (i₀ / (q - 1))) = w (k - y' (i₀ / (q - 1))) := by
    have := (h _ k.val_lt).trans (h' _ k.val_lt).symm
    rw [← sub_eq_zero] at this ⊢
    refine Eq.trans ?_ this
    simp only [w, bucketSum, ← sum_sub_distrib, hit]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : i / (q - 1) = i₀ / (q - 1)
    · simp only [e, true_and]
    · simp only [e, same _ e, false_and, if_false, sub_self]
  rw [← ZMod.natCast_eq_natCast_iff']
  by_contra apart
  generalize (y (i₀ / (q - 1)) : ZMod q) = s, (y' (i₀ / (q - 1)) : ZMod q) = s' at step apart
  have walk (a) (m : ℕ) : w (a + m * (s - s')) = w a := by
    induction m with
    | zero => simp
    | succ m ih => rw [← ih]; convert (step (a + m * (s - s') + s)).symm using 2 <;> push_cast <;> ring
  have flat := walk ((q - 1 : ℕ) : ZMod q) ((((i₀ % (q - 1) : ℕ) : ZMod q) - (q - 1 : ℕ)) / (s - s')).val
  rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ (sub_ne_zero.2 apart), add_sub_cancel] at flat
  refine ne (Eq.trans ?_ (flat.trans (sum_eq_zero fun i _ => if_neg fun c => (low i).ne (cast ((low i).trans (by omega)) (by omega) c.2))))
  refine Eq.symm ((sum_eq_single_of_mem i₀ (mem_range.2 hi) fun i _ c => if_neg fun e => c ?_).trans (if_pos ⟨rfl, rfl⟩))
  rw [← Nat.div_add_mod i (q - 1), e.1, cast ((low i).trans (by omega)) ((low i₀).trans (by omega)) e.2, Nat.div_add_mod]
abbrev Strings (R w : ℕ) := Fin R → Fin w → Bool
variable {w : ℕ}
def Strings.num {R : ℕ} (y : Strings R w) (r : ℕ) : ℕ := if h : r < R then Nat.ofBits (y ⟨r, h⟩) else 0
open Classical in
theorem shifts_count (hq : q.Prime) (hi : i₀ < n) (ne : v i₀ ≠ 0) :
    #{y : Strings (netRows n q) w | ∀ k < q, bucketSum n q v y.num k = 0} * 2 ^ w ≤ (2 ^ w / q + 1) * Fintype.card (Strings (netRows n q) w) := by
  let r : Fin (netRows n q) := ⟨_, row_lt hq.two_le hi⟩
  have size : Fintype.card (Fin w → Bool) = 2 ^ w := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← card_range (2 ^ w / q + 1), ← card_univ, ← card_product]
  conv_lhs => rw [← size, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun a => (Nat.ofBits (a.1 r) / q, update a.1 r a.2)) (fun a _ => mem_coe.2 (mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le
    (Nat.div_le_div_right (Nat.ofBits_lt_two_pow _).le)), mem_univ _⟩)) fun a ha b hb e => ?_
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have off (s) (hs : s ≠ r) : a.1 s = b.1 s := by simpa [hs] using congrFun e2 s
  have := one_shift hq hi ne (y := a.1.num) (y' := b.1.num) (fun s hs => dite_congr rfl (fun h => by rw [off _ fun c => hs (congrArg Fin.val c)]) fun _ => rfl)
    (mem_filter.1 (mem_product.1 (mem_coe.1 ha)).1).2 (mem_filter.1 (mem_product.1 (mem_coe.1 hb)).1).2
  rw [Strings.num, Strings.num, dif_pos r.2, dif_pos r.2] at this
  refine Prod.ext (funext fun s => if hs : s = r then hs ▸ (Law.digits w).injective (Fin.ext ?_) else off s hs) (by simpa using congrFun e2 r)
  exact (Nat.div_add_mod _ q).symm.trans ((congrArg₂ (q * · + ·) e1 this).trans (Nat.div_add_mod _ q))
open Classical in
theorem trial_count (hq : q.Prime) (top : 2 ^ 125 * q ≤ 2 ^ w) (hi : i₀ < n) (ne : v i₀ ≠ 0) (I : ℕ) :
    (#{ω : Strings (netRows n q) w × (Fin I → Fin q → Bool) | ∀ i, ∑ k, (if ω.2 i k then bucketSum n q v ω.1.num k else 0) = 0} : ℚ≥0) ≤
      (1 + 1 / 2 ^ 125) * (1 / q + 1 / 2 ^ I) * Fintype.card (Strings (netRows n q) w × (Fin I → Fin q → Bool)) := by
  have each (y : Strings (netRows n q) w) : (#{b : Fin I → Fin q → Bool | ∀ i, ∑ k, (if b i k then bucketSum n q v y.num k else 0) = 0} : ℚ≥0) ≤
      ((if ∀ k < q, bucketSum n q v y.num k = 0 then 1 else 0) + 1 / 2 ^ I) * Fintype.card (Fin I → Fin q → Bool) := by
    split
    · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_mul_of_one_le_left zero_le le_self_add)
    · next h =>
      simp only [not_forall] at h
      obtain ⟨k, hk, big⟩ := h
      have := Blocks.level_count (Row := Fin I) (small := (· = 0)) (twice := (· = 0)) (fun x y a b => by rw [a, b, sub_self]) univ id injective_id.injOn
        (fun k : Fin q => bucketSum n q v y.num k) 0 (mem_univ ⟨k, hk⟩) big
      rw [zero_add, one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      simp only [Pi.zero_apply, add_zero, id, Fintype.card_fin] at this
      rw [← Nat.cast_two, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
      convert this
  have shifts : (#{y : Strings (netRows n q) w | ∀ k < q, bucketSum n q v y.num k = 0} : ℚ≥0) ≤ (1 + 1 / 2 ^ 125) * (1 / q) * Fintype.card (Strings (netRows n q) w) := by
    have a := shifts_count (w := w) hq hi ne
    have b : 2 ^ 125 * ((2 ^ w / q + 1) * q) ≤ (2 ^ 125 + 1) * 2 ^ w := by
      have := Nat.div_mul_le_self (2 ^ w) q
      rw [add_one_mul]; generalize 2 ^ w / q * q = u, 2 ^ w = N at *; omega
    have q0 : (0 : ℚ≥0) < q := Nat.cast_pos.2 hq.pos
    generalize 2 ^ w / q + 1 = M, Fintype.card (Strings (netRows n q) w) = c, #{y : Strings (netRows n q) w | ∀ k < q, bucketSum n q v y.num k = 0} = z at a b ⊢
    have N0 : 0 < 2 ^ w := Nat.two_pow_pos _
    generalize 2 ^ w = N at a b N0
    have : z * (2 ^ 125 * q) ≤ (2 ^ 125 + 1) * c := Nat.le_of_mul_le_mul_right (c := N) (by
      calc _ = 2 ^ 125 * q * (z * N) := by ring
        _ ≤ 2 ^ 125 * q * (M * c) := Nat.mul_le_mul_left _ a
        _ = 2 ^ 125 * (M * q) * c := by ring
        _ ≤ (2 ^ 125 + 1) * N * c := Nat.mul_le_mul_right _ b
        _ = _ := by ring) N0
    refine le_of_mul_le_mul_right (a := (2 ^ 125 * q : ℚ≥0)) (le_trans (by exact_mod_cast this) (le_of_eq (b := _) (a := (2 ^ 125 + 1 : ℚ≥0) * c) ?_)) (by positivity)
    field_simp
  calc _ = ∑ y : Strings (netRows n q) w, (#{b : Fin I → Fin q → Bool | ∀ i, ∑ k, (if b i k then bucketSum n q v y.num k else 0) = 0} : ℚ≥0) := by
        simp only [card_filter, Fintype.sum_prod_type, Nat.cast_sum]
    _ ≤ _ := sum_le_sum fun y _ => each y
    _ ≤ _ := by
        rw [← sum_mul, sum_add_distrib, sum_boole, sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
        refine mul_le_mul_left ((add_le_add shifts (le_mul_of_one_le_left (a := 1 + 1 / 2 ^ 125) zero_le le_self_add)).trans_eq (by ring)) _
/-- l holds the shifts and l' the items' bits [bucket, trial, item]. -/
theorem net_catch {counts : List ℕ} {l l' I T : ℕ} (apart : l ≠ l') (hq : q.Prime) (top : q ≤ 2 ^ 60) (few : T ≤ 2 ^ 60) (room : T * netRows n q ≤ counts.getD l 0)
    (room' : volume [q - 1, T - 1, I - 1] ≤ 256 * counts.getD l' 0) (hi : i₀ < n) (ne : v i₀ ≠ 0) :
    Pr counts (fun raw => ∀ t < T, ∀ i < I, ∑ j ∈ range n, (let f := flat [q - 1, T - 1, I - 1] [bucketOf n q (raw l) t j, t, i]
      if (raw l' (f / 256)).testBit (f % 256) then v j else 0) = 0) ≤ up (errNet q I T) := by
  classical
  let R := netRows n q
  have ins (k : Fin q) (t : Fin T) (i : Fin I) : In [k.1, t.1, i.1] [q - 1, T - 1, I - 1] := .cons (by omega) (.cons (by omega) (.cons (by omega) .nil))
  have at' (t : Fin T) (r : Fin R) : t * R + r < counts.getD l 0 := by
    have := Nat.mul_le_mul_right R (Nat.succ_le_of_lt t.2); have := r.2; have : T * R ≤ _ := room; rw [Nat.succ_mul] at *; omega
  have both {t t' : Fin T} {r r' : Fin R} (e : t * R + r = t' * R + r') : t = t' ∧ r = r' := by
    have := congrArg (· / R) e
    simp only [mul_comm _ R, Nat.mul_add_div r.pos, Nat.div_eq_of_lt (Fin.is_lt _), add_zero] at this
    obtain rfl := Fin.ext this
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel e)⟩
  let place : Fin T × (Fin R × Fin 256 ⊕ Fin I × Fin q) → ℕ × ℕ
    | (t, .inl (r, b)) => (l, 256 * (t * R + r) + b)
    | (t, .inr (i, k)) => (l', flat [q - 1, T - 1, I - 1] [k, t, i])
  let good : Finset (Strings R 256 × (Fin I → Fin q → Bool)) := {ω | ∀ i, ∑ k, (if ω.2 i k then bucketSum n q v ω.1.num k else 0) = 0}
  have small : Pr counts (fun raw => ¬ ∀ a : Fin T × Fin R, raw l (a.1 * R + a.2) < 2 ^ 256) = 0 := by
    rw [law_fin (fun a : Fin T × Fin R => (l, a.1 * R + a.2)) (fun a b e => Prod.ext_iff.2 (both (congrArg Prod.snd e))) (fun a => at' a.1 a.2) fun x => ¬ ∀ a, x a < 2 ^ 256]
    simp only [Fin.is_lt, implies_true, not_true, filter_false, card_empty, Nat.cast_zero, ENNReal.zero_div]
  refine (Pr_mono fun raw h => or_iff_not_imp_left.2 fun low t => ?_).trans ((Pr_or _ _).trans ((add_le_add small.le (law_bits place ?_ ?_ fun x => ∀ t,
    (fun r b => x (t, .inl (r, b)), fun i k => x (t, .inr (i, k))) ∈ good).le).trans ((zero_add _).trans_le (up_mono ?_))))
  · refine mem_filter.2 ⟨mem_univ _, fun i => Eq.trans ?_ (h t t.2 i i.2)⟩
    have num (j) (hj : j ∈ range n) : Strings.num (fun (r : Fin R) (b : Fin 256) => (raw l ((256 * (t * R + r) + b) / 256)).testBit ((256 * (t * R + r) + b) % 256)) (j / (q - 1)) =
        raw l (t * R + j / (q - 1)) := by
      rw [Strings.num, dif_pos (row_lt hq.two_le (mem_range.1 hj))]
      simp only [Nat.mul_add_div (show 0 < 256 by decide), Nat.mul_add_mod, Nat.div_eq_of_lt (Fin.is_lt _), Nat.mod_eq_of_lt (Fin.is_lt _), add_zero]
      exact (Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (not_not.1 low (t, ⟨_, row_lt hq.two_le (mem_range.1 hj)⟩)))
    simp only [place, bucketSum]
    rw [sum_congr rfl fun (k : Fin q) _ => show _ = ∑ j ∈ range n, if bucketOf n q (raw l) t j = k.1 then
      (if (raw l' (flat [q - 1, T - 1, I - 1] [k, t, i] / 256)).testBit (flat [q - 1, T - 1, I - 1] [k, t, i] % 256) then v j else 0) else 0 by
        split
        · exact sum_congr rfl fun j hj => by rw [num j hj]; rfl
        · simp, sum_comm]
    exact sum_congr rfl fun j _ => (sum_eq_single (⟨_, bucketOf_lt hq.pos ..⟩ : Fin q) (fun k _ c => if_neg fun e => c (Fin.ext e.symm)) (absurd (mem_univ _))).trans (if_pos rfl)
  · rintro ⟨t, ⟨r, b⟩ | ⟨i, k⟩⟩ ⟨t', ⟨r', b'⟩ | ⟨i', k'⟩⟩ e
    · have e : 256 * (t * R + r) + b = 256 * (t' * R + r') + b' := congrArg Prod.snd e
      obtain ⟨rfl, rfl⟩ := both (t := t) (t' := t') (r := r) (r' := r') (by omega)
      obtain rfl : b = b' := Fin.ext (by omega)
      rfl
    · exact absurd (congrArg Prod.fst e) apart
    · exact absurd (congrArg Prod.fst e) apart.symm
    · obtain ⟨rfl, rfl, rfl⟩ : k = k' ∧ t = t' ∧ i = i' := by simpa [Fin.ext_iff] using flat_inj (ins k t i) (ins k' t' i') (congrArg Prod.snd e)
      rfl
  · rintro ⟨t, ⟨r, b⟩ | ⟨i, k⟩⟩
    · have := at' t r; show 256 * (t * R + r) + b < 256 * counts.getD l 0; omega
    · exact (flat_lt (ins k t i)).trans_le room'
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ (#(Fintype.piFinset fun _ : Fin T => good) : ℚ≥0) := by
        refine Nat.cast_le.2 (card_le_card_of_injOn (fun x t => (fun r b => x (t, .inl (r, b)), fun i k => x (t, .inr (i, k)))) (fun x hx => ?_) fun x _ y _ e => ?_)
        · exact mem_coe.2 (Fintype.mem_piFinset.2 (by simpa only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] using hx))
        · funext ⟨t, c⟩
          obtain ⟨r, b⟩ | ⟨i, k⟩ := c
          · exact congrArg (fun f => (f t).1 r b) e
          · exact congrArg (fun f => (f t).2 i k) e
    _ ≤ _ := by
        rw [Fintype.card_piFinset, prod_const, card_univ, Nat.cast_pow, Fintype.card_fin]
        refine (pow_le_pow_left₀ zero_le (trial_count (w := 256) hq (by omega) hi ne I) _).trans ?_
        rw [mul_pow, mul_pow, errNet]
        refine mul_le_mul' (mul_le_mul_left (pow_le_slack le_rfl few) _) (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
        generalize 256 = w
        push_cast; rw [show netRows n q = R from rfl]; ring
end KL
