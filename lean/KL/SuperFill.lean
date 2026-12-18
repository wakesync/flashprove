-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFill.lean: settings that meet the gadgets' rules. -/
import KL.SuperGadget
import KL.NemFillKit
namespace KL.Super
open Finset Function Spec
open Nemotron hiding Cut Row rectifier rectified none_of rectifying
variable {W : World} {e : Env} {t : Cell} {b : ℕ → ℤ} {f k n : ℕ} {A : ℤ} {a q : Ex} {l : List (ℕ × ℤ)}

def remainder (k : ℕ) (A : ℤ) : ℕ × ℤ := (k, (A + 2 ^ k / 2) % 2 ^ k)
theorem shifted_of (s : 0 ≤ (remainder k A).2 → (remainder k A).2 < 2 ^ k → spell (t.bits W e) f k = (remainder k A).2) (ha : a.val W e = A) (hq : q.val W e = near A k) : (shifted t f k q a).val W e = 0 := by
  have := s (Int.emod_nonneg _ (two_pow_pos k).ne') (Int.emod_lt_of_pos _ (two_pow_pos k)); have m := Int.mul_ediv_add_emod (A + 2 ^ k / 2) (2 ^ k)
  simp only [shifted, remainder, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, ha, hq, near] at *; linarith
/-- Planes one by one. -/
def singles (n : ℕ) (g : ℕ → ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (List.range n).map (fun k => (1, g k)) ++ l
theorem singles_at {g} (s : Spells b f (singles n g l)) (hg : Bits g n) : (∀ k < n, b (f + k) = g k) ∧ Spells b (f + n) l := by
  induction n generalizing l with
  | zero => exact ⟨nofun, s⟩
  | succ n ih =>
    have := ih (l := (1, g n) :: l) (by simpa [singles, List.range_succ] using s) fun k hk => hg k (by omega)
    refine ⟨fun k hk => ?_, this.2.2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl; · exact this.1 k c
    have u := hg k hk; simpa [spell_one] using this.2.1 (by omega) (by dsimp only; omega)
theorem bit_high {x : ℤ} (h0 : 0 ≤ x) (h : x < 2 ^ n) (hk : n ≤ k) : bit x k = 0 := by rw [bit, Int.ediv_eq_zero_of_lt h0 (h.trans_le (two_pow_le hk))]; rfl

theorem Curve.fill {C : Curve} (ho : C.ok) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f (C.knots.fields A l)) (ha : a.val W e = A)
    (hA : C.knots.start 0 ≤ A ∧ A < C.knots.start C.knots.last + 2 ^ C.knots.width C.knots.last) :
    (∀ r ∈ C.rules t f a, r.val W e = 0) ∧ (C.out t f).val W e = C.value A ∧ Spells (t.bits W e) (f + C.knots.widest + C.knots.last) l := by
  have L := Pieces.lay_of ho.1 h s hA.1 hA.2
  have z : ∀ r ∈ C.rules t f a, r.val W e = 0 := List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, L.value, ha, sub_self], L.keeps ho.1 h⟩
  obtain ⟨A', p, u, -, v, -⟩ := Curve.lay ho (h _) (dvd_of z) le_rfl
  have r := L.range ho.1; have := ho.2.2.2.2.2
  obtain rfl := eq_of_near (ha ▸ u) (by omega) (abs_le.2 (by omega))
  exact ⟨z, v, s.2.2⟩
theorem upTo_of (h0 : 0 < n) (hn : n ≤ 128) (h : ∀ w, Bits b w) (s : Spells b f ((upTo n).fields A l)) (hA : 0 ≤ A ∧ A < n) : (upTo n).Lay b f A ∧ Spells b (f + (n - 1)) l :=
  ⟨Pieces.lay_of (upTo_ok h0 hn) h s (by simp [upTo, Pieces.start, h0, hA.1]) (by simp [upTo, Pieces.start, Pieces.width, show n - 1 < n by omega]; omega), s.2.2⟩
theorem all_ones (h : ∀ w, Bits b w) (z : spell b f n = 2 ^ n - 1) : ∑ k ∈ range n, b (f + k) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (h _).spell f n le_rfl; rw [spell_succ, pow_succ] at z; rw [sum_range_succ]
    rcases h _ (f + n) (Nat.lt_succ_self _) with u | u <;> rw [u] at z ⊢ <;> omega
def boxing (held excess : ℕ) (T : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := let top := max 0 (min T (2 ^ held - 1))
  (held, top) :: (excess, T - top + if top < 2 ^ (held - 1) then 2 ^ excess - 1 else 0) :: l
theorem box_of {held} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f (boxing held n A l)) (hc : 0 < held) (hA : -2 ^ n < A ∧ A - (2 ^ held - 1) < 2 ^ n) :
    (boxRule t f held n).val W e = 0 ∧ spell (t.bits W e) f held = max 0 (min A (2 ^ held - 1)) ∧ (taken t f held n).val W e = A - max 0 (min A (2 ^ held - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hc.ne'
  obtain ⟨s1, s2, -⟩ := s
  have := two_pow_pos j; have := two_pow_pos n; have p := (h _).spell f j le_rfl
  have a := all_ones h (f := f) (n := j); have a' := all_ones h (f := f + j + 1) (n := n); have o := Nemotron.none_of (f := f) (n := j) h; have o' := Nemotron.none_of (f := f + j + 1) (n := n) h
  simp only [boxRule, taken, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, Cell.val_plane, val_ones, Nat.add_sub_cancel, ← add_assoc, spell_succ, pow_succ, mul_eq_zero] at s1 s2 hA ⊢
  replace s1 := s1 (by omega) (by omega); replace s2 := s2 (by omega) (by omega)
  rcases h _ (f + j) (Nat.lt_succ_self _) with u | u <;> rw [u] at s1 ⊢ <;> omega
def clamping (cut bits far : ℕ) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (cut + bits - 1, (A + 2 ^ cut / 2) % 2 ^ (cut + bits - 1)) :: boxing 2 far ((A + 2 ^ cut / 2) / 2 ^ (cut + bits - 1) + 2) l
theorem clamp_of {cut bits far} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f (clamping cut bits far A l)) (ha : a.val W e = A)
    (hA : -1 - 2 ^ far ≤ (A + 2 ^ cut / 2) / 2 ^ (cut + bits - 1) ∧ (A + 2 ^ cut / 2) / 2 ^ (cut + bits - 1) < 1 + 2 ^ far) :
    (∀ r ∈ clampRules t f cut bits far a, r.val W e = 0) ∧ Spells (t.bits W e) (f + (cut + bits - 1) + 2 + far) l := by
  have p : spell _ f (cut + bits - 1) = _ % 2 ^ (cut + bits - 1) := s.1 (Int.emod_nonneg _ (two_pow_pos _).ne') (Int.emod_lt_of_pos _ (two_pow_pos _))
  obtain ⟨x, y, z⟩ := box_of (f := f + (cut + bits - 1)) h s.2 two_pos (by omega)
  refine ⟨List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 x⟩, s.2.2.2⟩
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, p, y, z, ha]; linear_combination Int.mul_ediv_add_emod (A + 2 ^ cut / 2) (2 ^ (cut + bits - 1))
def mirroring (A : ℤ) : List (ℕ × ℤ) := [(12, (A + 2112) % 2 ^ 12), (8, |(A + 2112) / 2 ^ 12|)]
theorem mirror_of (s : Spells (t.bits W e) 0 (mirroring A)) (ha : a.val W e = A) (hq : q.val W e = max 0 ((A + 2112) / 2 ^ 12)) (hA : |A| ≤ 1044420) : ∀ r ∈ mirror t q a, r.val W e = 0 := by
  obtain ⟨s1, s2, -⟩ := s
  simp only [mirror, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, ha, hq, abs_eq_max_neg, mul_eq_zero, zero_add, List.not_mem_nil, false_imp_iff, implies_true, and_true] at *
  omega
def rectifying (low fine minus : ℕ) (A : ℤ) : List (ℕ × ℤ) := let b := A + (2 ^ (low - 1) + 2 ^ (low - fine - 1)); let p := b / 2 ^ low
  [(low, b % 2 ^ low), (8, max 0 (min p 255)), (minus, if 255 < p then 255 + 2 ^ minus - p else max 0 (-p)), (1, if 255 < p then 1 else 0)]
theorem rectifier_of {low fine minus holds} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) 0 (rectifying low fine minus A)) (ha : a.val W e = A)
    (hA : let p := (A + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) / 2 ^ low; -2 ^ minus < p ∧ p ≤ 255 + if holds then 2 ^ minus else 0) : ∀ r ∈ rectifier t low fine minus holds a, r.val W e = 0 := by
  have m := Int.mul_ediv_add_emod (A + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) (2 ^ low); have g := two_pow_pos minus
  obtain ⟨s1, s2, s3, s4, -⟩ := s
  replace s1 := s1 (Int.emod_nonneg _ (two_pow_pos _).ne') (Int.emod_lt_of_pos _ (two_pow_pos _))
  simp only [zero_add, spell_one] at s1 s2 s3 s4 hA
  generalize (A + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) / 2 ^ low = p at *
  replace s2 := s2 (by omega) (by omega); replace s3 := s3 (by split_ifs at hA ⊢ <;> omega) (by split_ifs <;> omega); replace s4 := s4 (by split_ifs <;> omega) (by split_ifs <;> omega)
  have p0 := Nemotron.none_of (f := low) (n := 8) h; have q0 := Nemotron.none_of (f := low + 8) (n := minus) h
  have full (c : 255 < p) : ∑ k ∈ range 8, t.bits W e (low + k) = 8 := by
    rw [sum_congr rfl fun k hk => (h _).bit_spell (mem_range.1 hk) le_rfl, s2, show max 0 (min p 255) = 255 by omega]; decide +kernel
  cases holds <;> simp only [rectifier, List.forall_mem_append, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, val_ones, Cell.val_plane, Ex.val_zero, if_true,
    Bool.false_eq_true, if_false, ha, s1, s2, s3, s4, List.not_mem_nil, false_imp_iff, implies_true, and_true, mul_eq_zero] at hA ⊢
  · rw [if_neg (by omega)] at s3 ⊢
    exact ⟨by rw [show max 0 (min p 255) - max 0 (-p) + 2 ^ minus * 0 = p by omega]; linarith, by omega⟩
  · split_ifs at s3 ⊢ with c
    · exact ⟨⟨by rw [show max 0 (min p 255) - (255 + 2 ^ minus - p) + 2 ^ minus * 1 = p by omega]; linarith, by rw [full c]; simp⟩, by rw [full c]; simp⟩
    · exact ⟨⟨by rw [show max 0 (min p 255) - max 0 (-p) + 2 ^ minus * 0 = p by omega]; linarith, by omega⟩, by simp⟩
end KL.Super
