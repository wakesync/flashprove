-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperGadget.lean: what the gadgets' rules force, and that they leave one setting. -/
import KL.SuperSite
import KL.NemKit
import HashCoreProof.F128.Prime
namespace KL.Super
open Finset Function Spec
open Nemotron hiding Cut Row rectifier rectified
variable {W W' : World} {e : Env} {t : Cell} {b b' : ℕ → ℤ} {w f k n : ℕ} {A : ℤ} {a q : Ex}

theorem reach {x : ℤ} (h : |x| ≤ 2 ^ n) (hk : k + n ≤ 126) : |2 ^ k * x| ≤ 2 ^ 126 := (abs_mul_le (abs_of_pos (two_pow_pos k)).le h).trans (by rw [← pow_add]; exact two_pow_le hk)
theorem shifted_forces (h : Bits (t.bits W e) w) (z : prime ∣ (shifted t f k q a).val W e) (hq : |q.val W e| ≤ 2 ^ n) (ha : |a.val W e| ≤ 2 ^ 125) (hk : k ≤ 45 ∧ k + n ≤ 126 := by omega) (hw : f + k ≤ w := by omega) :
    q.val W e = near (a.val W e) k := by
  have r := h.spell f k; have p := two_pow_le hk.1; have m := abs_le.1 (reach hq hk.2)
  simp only [shifted, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, abs_le] at *
  have := zero_of_le z (by omega) (by omega)
  exact (near_eq (by omega) r.1 r.2).symm
theorem shifted_same (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (z : prime ∣ (shifted t f k q a).val W e) (z' : prime ∣ (shifted t f k q a).val W' e) (hq : |q.val W e| ≤ 2 ^ n) (hq' : |q.val W' e| ≤ 2 ^ n)
    (ha : a.val W' e = a.val W e) (hk : k ≤ 45 ∧ k + n ≤ 126 := by omega) (hw : f + k ≤ w := by omega) : q.val W' e = q.val W e ∧ Same (t.bits W e) (t.bits W' e) f (f + k) := by
  have r := h.spell f k; have r' := h'.spell f k; have p := two_pow_le hk.1
  have m := abs_le.1 (reach hq hk.2); have m' := abs_le.1 (reach hq' hk.2)
  have y := dvd_sub z' z
  simp only [shifted, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, ha] at y
  have := zero_of_small y (by rw [abs_lt, prime_val]; omega)
  have u := floor_eq (q := q.val W e) rfl r.1 r.2
  have u' := floor_eq (x := spell (t.bits W e) f k + 2 ^ k * q.val W e) (q := q.val W' e) (by omega) r'.1 r'.2
  exact ⟨u'.1.symm.trans u.1, same_of h h' f k (u'.2.symm.trans u.2)⟩
theorem weigh_ones (n) : weigh b f (List.replicate n 1) = ∑ k ∈ range n, b (f + k) := by
  rw [← show (List.range n).map (fun _ => (1 : ℤ)) = List.replicate n 1 by simp, weigh_range]; simp
theorem weigh_zero {cs : List ℤ} (h : ∀ k < cs.length, b (f + k) = 0) : weigh b f cs = 0 := by
  rw [weigh_congr (b' := fun _ => 0) (first' := 0) cs h]; clear h
  generalize 0 = n; induction cs generalizing n <;> simp_all [weigh]
theorem none_of (h : Bits b w) {n} (z : prime ∣ ∑ k ∈ range n, b (f + k)) (hw : f + n ≤ w) (hn : n ≤ 100) : ∀ k < n, b (f + k) = 0 := fun k hk => by
  have m := shiftBits h hw; have := m.sum
  exact (sum_eq_zero_iff_of_nonneg fun i hi => (m.le (mem_range.1 hi)).1).1 (zero_of_le z (by omega) (by omega)) k (mem_range.2 hk)

section
variable {l : List Nm}
@[simp] theorem avoids_tie {x y} : Avoids l (.tie x y) := by simp [Avoids, Ex.names]
@[simp] theorem avoids_ofNat {n} : Avoids l (no_index (OfNat.ofNat n)) := avoids_num
@[simp] theorem avoids_form {cs} (h : t.table ∉ l) : Avoids l (t.form f cs) := fun _ m => names_form t _ _ _ m ▸ h
@[simp] theorem avoids_pick {P : Pieces} {v} (h : t.table ∉ l) : Avoids l (P.pick t f v) := avoids_add.2 ⟨avoids_num, avoids_form h⟩
@[simp] theorem avoids_value {P : Pieces} (h : t.table ∉ l) : Avoids l (P.value t f) := avoids_add.2 ⟨avoids_pick h, avoids_number h⟩
end
theorem abs_near {x B : ℤ} (h : |x| ≤ 2 ^ k * B) : |near x k| ≤ B + 1 := by
  have := two_pow_pos k
  exact abs_div_le this (by rw [abs_le] at *; constructor <;> linarith [Int.ediv_nonneg this.le (show (0 : ℤ) ≤ 2 by norm_num), Int.ediv_le_self 2 this.le])
theorem same_mod {x : ℤ} {A' : ℤ} (p : prime ∣ A - x) (p' : prime ∣ A' - x) (h : |A| ≤ 2 ^ 126) (h' : |A'| ≤ 2 ^ 126) : A' = A := eq_of_near (by simpa using dvd_sub p' p) h' h

theorem upTo_ok (h0 : 0 < n) (h : n ≤ 128) : (upTo n).ok := by
  have s (i) (hi : i < n) : (upTo n).start i = i ∧ (upTo n).width i = 0 := by simp [upTo, Pieces.start, Pieces.width, hi]
  refine ⟨fun i hi => ?_, fun i hi => ?_, by simp [upTo]; omega, by simp [upTo]⟩ <;> simp only [upTo] at hi
  · rw [(s i (by omega)).1, (s i (by omega)).2, (s (i + 1) (by omega)).1]; simp
  · rw [(s i (by omega)).2]; simp [upTo]; omega
theorem upTo_is (h0 : 0 < n) (L : (upTo n).Lay b f A) : 0 ≤ A ∧ A < n ∧ (upTo n).piece A = A.toNat := by
  have l : _ ≤ n - 1 := L.le; have p := L.low; have q := L.high
  have s : (upTo n).start ((upTo n).piece A) = (upTo n).piece A ∧ (upTo n).width ((upTo n).piece A) = 0 := by
    generalize (upTo n).piece A = i at *; simp [upTo, Pieces.start, Pieces.width, show i < n by omega]
  rw [s.1] at p q; rw [s.2] at q; omega

namespace Curve
variable {C : Curve}
def ok (C : Curve) : Prop := C.knots.ok ∧ C.closer ≤ C.cut ∧ C.cut ≤ C.knots.widest ∧ C.knots.widest ≤ C.cut + 23 ∧ C.closer ≤ 8 ∧ -2 ^ 43 ≤ C.knots.start 0 ∧ C.knots.start C.knots.last + 2 ^ C.knots.widest ≤ 2 ^ 43 ∧
  ∀ i ≤ C.knots.last, |C.slopes.getD i 0| ≤ 2 ^ 16 ∧ |C.constants.getD i 0| ≤ 2 ^ 30 ∧ |C.slopes.getD i 0 / 2 ^ C.closer| ≤ 2 ^ 16
instance : Decidable C.ok := by unfold ok; infer_instance
theorem sigmoid_ok : sigmoid.ok := by decide +kernel
theorem lay (ho : C.ok) (h : Bits (t.bits W e) w) (z : ∀ r ∈ C.rules t f a, prime ∣ r.val W e) (hw : f + C.knots.widest + C.knots.last ≤ w) :
    ∃ A, |A| ≤ 2 ^ 43 ∧ prime ∣ A - a.val W e ∧ C.knots.Lay (t.bits W e) f A ∧ (C.out t f).val W e = C.value A ∧ |C.value A| ≤ 2 ^ 40 := by
  obtain ⟨o, c0, c1, c2, c3, c4, c5, c6⟩ := ho
  obtain ⟨A, L⟩ := Pieces.lay o h (fun r m => z r (.tail _ m)) hw
  have r := L.range o
  have p := (spell_cut h f C.knots.widest C.cut).1; have q := (spell_cut h f C.knots.widest C.cut).2; have u := (spell_cut h f C.cut (C.cut - C.closer)).1
  rw [show f + (C.cut - C.closer) = f + C.cut - C.closer by omega, Nat.sub_sub_self c0, ← q, L.offset] at u; rw [L.offset] at p
  have l := abs_add_le' (abs_add_le' (abs_mul_le (c6 _ L.le).1 ((h.abs_spell (f + C.cut) (C.knots.widest - C.cut)).trans (two_pow_le (show _ ≤ 23 by omega)))) (c6 _ L.le).2.1)
    (abs_mul_le (c6 _ L.le).2.2 ((h.abs_spell (f + C.cut - C.closer) C.closer).trans (two_pow_le c3)))
  have v : (C.out t f).val W e = C.value A := by simp only [out, value, Ex.val_add, Ex.val_mul, L.pick, Cell.val_number, p, u]
  exact ⟨A, abs_le.2 (by omega), by simpa [L.value] using z _ (.head _), L, v, by simp only [value, p, u]; exact l.trans (by norm_num)⟩
end Curve

theorem spell_of_all (h : Bits b w) (z : ∑ k ∈ range n, b (f + k) = n) (hw : f + n ≤ w) : spell b f n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (shiftBits h (f := f) (n := n)).sum; have := h (f + n) (by omega)
    rw [sum_range_succ] at z; rw [spell_succ, ih (by omega) (by omega), show b (f + n) = 1 by omega]; ring
theorem box_lay {held} (h : Bits (t.bits W e) w) (z : prime ∣ (boxRule t f held n).val W e) (hc : 0 < held ∧ held ≤ 10 ∧ n ≤ 30) (hw : f + held + n ≤ w) :
    |(taken t f held n).val W e| ≤ 2 ^ n ∧ spell (t.bits W e) f held = max 0 (min (spell (t.bits W e) f held + (taken t f held n).val W e) (2 ^ held - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hc.1.ne'
  simp only [boxRule, taken, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, Cell.val_plane, val_ones, Nat.add_sub_cancel, ← add_assoc, spell_succ, pow_succ, abs_le] at z ⊢
  have p := h.spell f j; have q := h.spell (f + j + 1) n; have s := (shiftBits (f := f) (n := j) h).sum; have s' := (shiftBits (f := f + j + 1) (n := n) h).sum
  have a z := spell_of_all h (f := f) (n := j) z (by omega); have a' z := spell_of_all h (f := f + j + 1) (n := n) z hw; have o z := spell_of_none h (f := f) (n := j) z; have o' z := spell_of_none h (f := f + j + 1) (n := n) z
  rcases h (f + j) (by omega) with u | u <;> rw [u] at z ⊢ <;> have := never (A := 50) (B := 50) z (abs_le.2 (by omega)) (abs_le.2 (by omega)) <;> omega
theorem box_same {held} (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (p : spell (t.bits W' e) f held = spell (t.bits W e) f held) (q : (taken t f held n).val W' e = (taken t f held n).val W e) (hc : 0 < held) (hw : f + held + n ≤ w) :
    Same (t.bits W e) (t.bits W' e) f (f + held + n) := by
  have s := same_of h h' f held p
  refine s.trans (same_of h h' (f + held) n ?_)
  simpa only [taken, Ex.val_sub, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, Cell.val_plane, s (f + held - 1) (by omega) (by omega), sub_left_inj] using q
theorem clamp_lay {cut bits far} (h : Bits (t.bits W e) w) (z : ∀ r ∈ clampRules t f cut bits far a, prime ∣ r.val W e) (hc : far ≤ 30 ∧ 0 < bits ∧ cut + bits ≤ 60) (hw : f + (cut + bits - 1) + 2 + far ≤ w) :
    ∃ A, |A| ≤ 2 ^ 100 ∧ prime ∣ A - a.val W e ∧ (spell (t.bits W e) f (cut + bits - 1) = (A + 2 ^ cut / 2) % 2 ^ (cut + bits - 1) ∧ let T := (A + 2 ^ cut / 2) / 2 ^ (cut + bits - 1)
      spell (t.bits W e) (f + (cut + bits - 1)) 2 - 2 = max (-2) (min T 1) ∧ (taken t (f + (cut + bits - 1)) 2 far).val W e = T - max (-2) (min T 1)) ∧ (clamped t f cut bits).val W e = clamp cut bits A ∧ |clamp cut bits A| ≤ 2 ^ bits := by
  simp only [clampRules, List.forall_mem_cons] at z
  obtain ⟨r, k⟩ := box_lay h z.2.1 (by omega) hw
  have z1 := z.1; have l := h.spell (f + (cut + bits - 1)) 2
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, abs_le] at z1 r
  generalize hT : spell (t.bits W e) (f + (cut + bits - 1)) 2 - 2 + (taken t (f + (cut + bits - 1)) 2 far).val W e = T at z1
  have c := (spell_cut h f (cut + bits - 1) cut).1; have s := h.spell f (cut + bits - 1); have s' := h.spell (f + cut) (bits - 1)
  rw [show cut + bits - 1 - cut = bits - 1 by omega] at c
  have p0 := two_pow_le hc.1; have p1 := two_pow_le (show cut + bits - 1 ≤ 60 by omega); have p2 := two_pow_le (show cut ≤ 60 by omega); have p3 := two_pow_pos cut
  have m := abs_le.1 (abs_mul_le (x := 2 ^ (cut + bits - 1)) (y := T) (A := 2 ^ 60) (B := 2 ^ 31) (abs_le.2 (by omega)) (abs_le.2 (by omega)))
  have v := floor_eq (q := T) rfl s.1 s.2
  replace k : spell (t.bits W e) (f + (cut + bits - 1)) 2 - 2 = max (-2) (min T 1) := by omega
  have va : clamp cut bits (spell (t.bits W e) f (cut + bits - 1) + 2 ^ (cut + bits - 1) * T - 2 ^ cut / 2) = spell (t.bits W e) (f + cut) (bits - 1) + 2 ^ (bits - 1) * max (-2) (min T 1) := by
    simp only [clamp, sub_add_cancel, v.1, v.2, c]
  refine ⟨spell (t.bits W e) f (cut + bits - 1) + 2 ^ (cut + bits - 1) * T - 2 ^ cut / 2, abs_le.2 (by omega), by convert z1 using 1; ring, by simp only [sub_add_cancel, v.1, v.2]; exact ⟨trivial, k, by omega⟩,
    by simp only [clamped, Ex.val_add, Ex.val_sub, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, k, va], ?_⟩
  rw [va, show (2 : ℤ) ^ bits = 2 ^ (bits - 1) * 2 by rw [← pow_succ]; congr 1; omega, abs_le]
  constructor <;> nlinarith [le_max_left (-2) (min T 1), show max (-2) (min T 1) ≤ 1 by omega]
theorem clamp_forces {cut bits far} (h : Bits (t.bits W e) w) (z : ∀ r ∈ clampRules t f cut bits far a, prime ∣ r.val W e) (ha : |a.val W e| ≤ 2 ^ 120)
    (hc : far ≤ 30 ∧ 0 < bits ∧ cut + bits ≤ 60 := by omega) (hw : f + (cut + bits - 1) + 2 + far ≤ w := by omega) :
    (clamped t f cut bits).val W e = clamp cut bits (a.val W e) ∧ |clamp cut bits (a.val W e)| ≤ 2 ^ bits := by
  obtain ⟨A, l, p, -, v⟩ := clamp_lay h z hc hw
  exact eq_of_near p (by omega) (by omega) ▸ v
theorem clamp_same {cut bits far} (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (z : ∀ r ∈ clampRules t f cut bits far a, prime ∣ r.val W e) (z' : ∀ r ∈ clampRules t f cut bits far a, prime ∣ r.val W' e)
    (ha : a.val W' e = a.val W e) (hc : far ≤ 30 ∧ 0 < bits ∧ cut + bits ≤ 60 := by omega) (hw : f + (cut + bits - 1) + 2 + far ≤ w := by omega) : Same (t.bits W e) (t.bits W' e) f (f + (cut + bits - 1) + 2 + far) := by
  obtain ⟨A, l, p, L, -⟩ := clamp_lay h z hc hw
  obtain ⟨A', l', p', L', -⟩ := clamp_lay h' z' hc hw
  obtain rfl := same_mod p (ha ▸ p') (by omega) (by omega)
  exact (same_of h h' f _ (L'.1.trans L.1.symm)).trans (box_same h h' (sub_left_inj.1 (L'.2.1.trans L.2.1.symm)) (L'.2.2.trans L.2.2.symm) two_pos hw)

theorem all_of (h : Bits b w) (z : ∑ k ∈ range 8, b (f + k) = 8) (hw : f + 8 ≤ w) : spell b f 8 = 255 := by
  have m := shiftBits h hw
  simp only [sum_range_succ, spell] at *
  have := m.le (k := 0); have := m.le (k := 1); have := m.le (k := 2); have := m.le (k := 3); have := m.le (k := 4); have := m.le (k := 5); have := m.le (k := 6); have := m.le (k := 7)
  simp at *; omega
theorem rectifier_lay {low fine minus holds} (h : Bits (t.bits W e) w) (z : ∀ r ∈ rectifier t low fine minus holds a, prime ∣ r.val W e) (hc : low ≤ 20 ∧ minus ≤ 20) (hw : low + 8 + minus + holds.toNat ≤ w) :
    ∃ A, |A| ≤ 2 ^ 50 ∧ prime ∣ A - (a.val W e + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) ∧ spell (t.bits W e) 0 low = A % 2 ^ low ∧ spell (t.bits W e) low 8 = max 0 (min (A / 2 ^ low) 255) ∧
      (holds → t.bits W e (low + 8 + minus) = if 255 < A / 2 ^ low then 1 else 0) ∧ spell (t.bits W e) (low + 8) minus = if 255 < A / 2 ^ low then 255 + 2 ^ minus - A / 2 ^ low else max 0 (-(A / 2 ^ low)) := by
  have p := h.spell low 8; have q := h.spell (low + 8) minus; have r := h.spell 0 low; have := two_pow_le hc.1; have := two_pow_le hc.2
  have s := (shiftBits (f := low) (n := 8) h).sum; have s' := (shiftBits (f := low + 8) (n := minus) h).sum
  obtain ⟨g, g0, g1, g2, g3, g4⟩ : ∃ g : ℤ, (g = 0 ∨ g = 1 ∧ spell (t.bits W e) low 8 = 255) ∧ (holds → t.bits W e (low + 8 + minus) = g) ∧
      prime ∣ spell (t.bits W e) 0 low + 2 ^ low * (spell (t.bits W e) low 8 - spell (t.bits W e) (low + 8) minus + 2 ^ minus * g) - (a.val W e + (2 ^ (low - 1) + 2 ^ (low - fine - 1))) ∧
      prime ∣ (∑ k ∈ range 8, t.bits W e (low + k) - 8 * g) * ∑ k ∈ range minus, t.bits W e (low + 8 + k) ∧ True := by
    cases holds <;> simp only [rectifier, List.forall_mem_append, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, val_ones, Cell.val_plane, Ex.val_zero, if_true,
      Bool.false_eq_true, if_false] at z
    · exact ⟨0, .inl rfl, nofun, z.1.1, z.1.2.1, trivial⟩
    · refine ⟨_, ?_, fun _ => rfl, z.1.1, z.1.2.1, trivial⟩
      rcases h (low + 8 + minus) hw with c | c; · exact .inl c
      have := z.2.1; rw [c, one_mul] at this
      exact .inr ⟨c, all_of h (by have := zero_of_le this (by omega) (by omega); omega) (by omega)⟩
  have u := floor_eq (q := spell (t.bits W e) low 8 - spell (t.bits W e) (low + 8) minus + 2 ^ minus * g) rfl r.1 r.2
  refine ⟨_, (abs_add_le' (A := 2 ^ 20) (abs_le.2 (by omega)) (abs_mul_le (A := 2 ^ 20) (B := 2 ^ 22) (abs_le.2 (by omega)) (abs_le.2 (by rcases g0 with rfl | ⟨rfl, -⟩ <;> omega)))).trans (by norm_num), g2, u.2.symm, ?_⟩
  rw [u.1]
  rcases g0 with rfl | ⟨rfl, c⟩
  · rcases never (A := 50) (B := 50) g3 (abs_le.2 (by omega)) (abs_le.2 (by omega)) with c | c <;> have := spell_of_none h (by simpa using c) <;> exact ⟨by omega, fun k => by rw [g1 k]; omega, by omega⟩
  · exact ⟨by omega, fun k => by rw [g1 k]; omega, by omega⟩
theorem rectifier_forces {low fine minus holds} (h : Bits (t.bits W e) w) (z : ∀ r ∈ rectifier t low fine minus holds a, prime ∣ r.val W e) (ha : |a.val W e| ≤ 2 ^ 120)
    (hc : low ≤ 20 ∧ minus ≤ 20 ∧ fine ≤ low ∧ fine ≤ 6 := by omega) (hw : low + 8 + minus + holds.toNat ≤ w := by simp) :
    (rectified t low fine).val W e = rectify low fine (a.val W e) ∧ |rectify low fine (a.val W e)| ≤ 2 ^ 22 := by
  obtain ⟨A, p, q, r, s, -⟩ := rectifier_lay h z (by omega) hw
  have := two_pow_le (show low - 1 ≤ 50 by omega); have := two_pow_le (show low - fine - 1 ≤ 50 by omega); have := two_pow_pos (low - 1); have := two_pow_pos (low - fine - 1)
  have c := (spell_cut h 0 low (low - fine)).1
  rw [zero_add, show low - (low - fine) = fine by omega] at c
  have v : (rectified t low fine).val W e = rectify low fine (a.val W e) := by
    simp only [rectified, rectify, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, ← c, r, s, eq_of_near q (by omega) (by rw [abs_le] at *; omega)]
  have x := h.spell low 8; have y := spell_le h (low - fine) fine 6; have := two_pow_le (show fine - 1 ≤ 5 by omega); have := two_pow_pos (fine - 1)
  refine ⟨v, v ▸ ?_⟩
  simp only [rectified, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number]
  exact (abs_mul_le (A := 2 ^ 8) (abs_le.2 (by omega)) (abs_add_le' (abs_mul_le (A := 2 ^ 5) (B := 2 ^ 8) (abs_le.2 (by omega)) (abs_le.2 (by omega))) (B := 2 ^ 6) (abs_le.2 (by omega)))).trans (by norm_num)
theorem rectifier_one {low fine minus holds D F} (ha : ∀ n ∈ a.names, n ∉ [t.table]) (hc : low ≤ 20 ∧ minus ≤ 20 := by omega) (hw : w = low + 8 + minus + holds.toNat := by rfl) :
    (prescribed t w 0 (rectifier t low fine minus holds a)).One D F := one_of fun W W' e H => by
  obtain ⟨A, p, q, r, s, u, v⟩ := rectifier_lay H.bits H.zero hc hw.ge
  obtain ⟨A', p', q', r', s', u', v'⟩ := rectifier_lay H.bits' H.zero' hc hw.ge
  obtain rfl := same_mod q (H.outer a ha ▸ q') (by omega) (by omega)
  refine (((same_of H.bits H.bits' 0 low (by omega)).trans (same_of H.bits H.bits' low 8 (by omega))).trans (same_of H.bits H.bits' (low + 8) minus (v'.trans v.symm))).trans (g' := low + 8 + minus) fun k h1 h2 => ?_
  cases holds; · simp at hw; omega
  rw [show k = low + 8 + minus by simp at hw; omega, u rfl, u' rfl]
theorem prime_prime : Prime prime := (show ((HashCore.F128.p128 : ℕ) : ℤ) = prime by decide +kernel) ▸ Nat.prime_iff_prime_int.1 HashCore.F128.p128_prime
theorem mirror_lay (z : ∀ r ∈ mirror t q a, prime ∣ r.val W e) : ∃ x, (x = spell (t.bits W e) 12 8 ∧ prime ∣ q.val W e - x ∨ x = -spell (t.bits W e) 12 8 ∧ prime ∣ q.val W e - 0) ∧
    prime ∣ spell (t.bits W e) 0 12 + 2 ^ 12 * x - (a.val W e + (2 ^ 11 + 2 ^ 6)) := by
  simp only [mirror, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number] at z
  rcases prime_prime.dvd_or_dvd z.2.1 with c | c
  · exact ⟨_, .inr ⟨rfl, by simpa using c⟩, (dvd_sub z.1 (c.mul_left (2 ^ 13))).trans (dvd_of_eq (by ring))⟩
  · exact ⟨_, .inl ⟨rfl, dvd_sub_comm.1 c⟩, (dvd_add z.1 (c.mul_left (2 ^ 13))).trans (dvd_of_eq (by ring))⟩
theorem mirror_forces (h : Bits (t.bits W e) 20) (z : ∀ r ∈ mirror t q a, prime ∣ r.val W e) (small : 2 * |q.val W e| < prime) (ha : |a.val W e| ≤ 2 ^ 120) : (mirrored t q).val W e = rectify 12 5 (a.val W e) := by
  obtain ⟨x, p, y⟩ := mirror_lay z
  have r := h.spell 0 12; have s := h.spell 12 8; have c := (spell_cut h 0 12 7).1
  have := zero_of_le y (by rw [abs_le] at ha; omega) (by rw [abs_le] at ha; omega)
  have v : q.val W e = max 0 (min ((a.val W e + (2 ^ 11 + 2 ^ 6)) / 2 ^ 12) 255) := by
    rcases p with ⟨p, u⟩ | ⟨p, u⟩ <;> have := eq_of_small u small (abs_le.2 (by omega)) <;> omega
  simp only [mirrored, rectify, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Cell.val_number, Nat.reduceSub, Nat.reduceAdd, ← v] at c ⊢
  congr 1; omega
theorem mirror_one {D F l} (ha : ∀ n ∈ a.names, n ∉ t.table :: l) : (prescribed t 20 0 (mirror t q a) l).One D F := one_of fun W W' e H => by
  obtain ⟨x, p, y⟩ := mirror_lay H.zero
  obtain ⟨x', p', y'⟩ := mirror_lay H.zero'
  have r := H.bits.spell 0 12; have s := H.bits.spell 12 8; have r' := H.bits'.spell 0 12; have s' := H.bits'.spell 12 8
  have := same_mod y (H.outer a ha ▸ y') (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact (same_of H.bits H.bits' 0 12 (by omega)).trans (same_of H.bits H.bits' 12 8 (by omega))
end KL.Super
