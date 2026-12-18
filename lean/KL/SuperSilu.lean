-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperSilu.lean: what the planes of a silu spell, and how large it gets. -/
import KL.SuperMambaRules
import KL.SuperGadget
namespace KL.Super.Silu
open Finset Function Spec
open Nemotron hiding Cut Row
variable {W W' : World} {e : Env} {t : Cell} {b b' : ℕ → ℤ} {w f k : ℕ} {A : ℤ} {a q : Ex} {S : Silu}

def sized (S : Silu) : Prop := let n := S.runs.length
  (0 < n ∧ n ≤ 32 ∧ S.total ≤ 40 ∧ S.cut + S.held ≤ S.total ∧ 3 ≤ S.slope ∧ S.slope ≤ 7 ∧ (4 ≤ S.held ∧ S.slope ≤ S.cut ∧ S.shift ≤ S.slope) ∧ (S.run 0).start = 0) ∧
  (∀ r < n - 1, 2 ^ S.cut * (S.run (r + 1)).start = 2 ^ S.cut * (S.run r).start + 2 ^ ((S.run r).width + (S.run r).more.length)) ∧
  (∀ r < n, let R := S.run r; (S.cut ≤ R.width ∧ R.width ≤ S.total ∧ R.width ∈ S.runs.map (·.width) ∧ R.more.length ≤ 8 ∧ S.first r + R.more.length < S.first n ∧ (r = 0 ∨ 0 < S.first r)) ∧
    0 ≤ R.start ∧ 4 * (R.start + 2 ^ (R.width - S.cut) * (2 ^ R.more.length - 1)) ≤ 2 ^ S.held ∧
    -5 * 2 ^ (S.slope - 3) ≤ R.slope + ((R.more.map (·.1)).map (min 0)).sum ∧ R.slope + ((R.more.map (·.1)).map (max 0)).sum ≤ 5 * 2 ^ (S.slope - 3) ∧
    0 ≤ R.zero + ((R.more.map (·.2)).map (min 0)).sum ∧ R.zero + ((R.more.map (·.2)).map (max 0)).sum ≤ 2 ^ S.held) ∧
  ∀ k < S.first n - 1, ∃ r < n, (0 < r ∧ k + 1 = S.first r) ∨ (S.first r ≤ k ∧ k < S.first r + (S.run r).more.length)
def last (S : Silu) : Run := S.run (S.runs.length - 1)
/-- The last piece is max(u, 0), and the marks of the runs lie apart. -/
def tight (S : Silu) : Prop := S.last.slope = 2 ^ (S.slope - 1) ∧ S.last.zero = 0 ∧ S.last.more = [] ∧ S.last.width = S.total ∧ (1 < S.runs.length ∧ S.first S.runs.length = S.first (S.runs.length - 1) + 1 ∧ ∀ r < S.runs.length - 1, (S.run r).width ≤ S.cut + S.held) ∧
  ∀ r < S.runs.length, ∀ R < S.runs.length, (r + 1 < S.runs.length → (S.first (r + 1) = S.first R ↔ r + 1 = R) ∧ ¬(S.first R < S.first (r + 1) ∧ S.first (r + 1) ≤ S.first R + (S.run R).more.length)) ∧
    ∀ i < (S.run r).more.length, S.first r + i + 1 ≠ S.first R ∧ (r ≠ R → ¬(S.first R ≤ S.first r + i ∧ S.first r + i < S.first R + (S.run R).more.length))
def ok (S : Silu) : Prop := S.sized ∧ S.tight
set_option synthInstance.maxSize 4000 in
instance : Decidable S.ok := by unfold ok sized tight; infer_instance
theorem all_ok : (∀ finer, (xSilu finer).ok) ∧ bcSilu.ok ∧ ∀ finer, (zSilu finer).ok := by decide +kernel
/-- The planes without the sign. -/
def plain (b : ℕ → ℤ) (s : ℕ) (k : ℕ) : ℤ := (1 - 2 * b s) * (b k - b s)
structure Lay (S : Silu) (b : ℕ → ℤ) (f : ℕ) (A : ℤ) : Prop where
  sign : b (S.signAt f) = if A < 0 then 1 else 0
  offset : spell (plain b (S.signAt f)) f S.total = S.past A % 2 ^ (S.run (S.found A)).width
  marker : ∀ r, r + 1 < S.runs.length → plain b (S.signAt f) (f + S.total + S.first (r + 1) - 1) = if r + 1 = S.found A then 1 else 0
  number : ∀ r < S.runs.length, ∀ i < (S.run r).more.length, plain b (S.signAt f) (f + S.total + S.first r + i) = if r = S.found A then bit (S.past A) ((S.run r).width + i) else 0
theorem plain_bits {s} (h : Bits b w) (hs : s < w) : Bits (plain b s) w := fun k hk => by
  unfold plain; rcases h s hs with p | p <;> rcases h k hk with q | q <;> simp [p, q]
theorem Lay.same (ho : S.sized) (H : S.Lay b f A) (H' : S.Lay b' f A) (h : Bits b w) (h' : Bits b' w) (hw : S.signAt f < w) : Same b b' f (S.signAt f + 1) := fun k h1 h2 => by
  have s : b' (S.signAt f) = b (S.signAt f) := H'.sign.trans H.sign.symm
  have := (ho.2.2.1 0 ho.1.1).1.2.2.2.2.1
  rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl; swap; · exact s
  have : plain b' (S.signAt f) k = plain b (S.signAt f) k := by
    unfold signAt at h2 hw
    by_cases c : k < f + S.total
    · exact same_of (plain_bits h hw) (plain_bits h' hw) f S.total (H'.offset.trans H.offset.symm) (by omega) k h1 c
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    obtain ⟨r, hr, ⟨p, q⟩ | ⟨p, q⟩⟩ := ho.2.2.2 j (by omega)
    · obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [show f + S.total + j = f + S.total + S.first (r + 1) - 1 by omega, H.marker r hr, H'.marker r hr]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le p
      rw [← add_assoc, H.number r hr i (by omega), H'.number r hr i (by omega)]
  unfold plain at this; rw [s] at this
  rcases h _ hw with p | p <;> rw [p] at this <;> omega
theorem val_form (h : Bits (t.bits W e) w) (hw : S.signAt f < w) (k cs) : (S.form t f k cs).val W e = (1 - 2 * t.bits W e (S.signAt f)) * weigh (plain (t.bits W e) (S.signAt f)) k cs := by
  simp only [form, sign, Ex.val_sub, Ex.val_mul, Ex.val_num, Cell.val_form, Cell.val_plane]
  induction cs generalizing k with
  | nil => simp [weigh]
  | cons c cs ih => have := ih (k + 1); simp only [weigh, List.sum_cons, plain] at *; rcases h _ hw with p | p <;> rw [p] at this ⊢ <;> linarith
theorem mono (ho : S.sized) {i k} (h : i ≤ k) (hk : k < S.runs.length) : 2 ^ S.cut * (S.run i).start ≤ 2 ^ S.cut * (S.run k).start := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [ho.2.1 k (by omega)]; exact (ih (by omega)).trans (le_add_of_nonneg_right (by positivity))
theorem le_signAt (ho : S.sized) : f + S.total ≤ S.signAt f := by have := (ho.2.2.1 0 ho.1.1).1; unfold signAt; omega
theorem most_is (ho : S.sized) : 2 ^ S.cut * S.most = 2 ^ S.cut * S.last.start + 2 ^ (S.cut + S.held) ∧ 0 ≤ S.last.start ∧ 4 * S.last.start ≤ 2 ^ S.held := by
  obtain ⟨-, p, q, -⟩ := ho.2.2.1 (S.runs.length - 1) (by have := ho.1.1; omega)
  have := mul_nonneg (two_pow_pos (S.last.width - S.cut)).le (sub_nonneg.2 (show (1 : ℤ) ≤ 2 ^ S.last.more.length from two_pow_pos _))
  exact ⟨by rw [most, mul_add, pow_add]; rfl, p, by unfold last at *; omega⟩
theorem found_is (ho : S.sized) : S.found A < S.runs.length ∧ 0 ≤ S.past A ∧ (S.found A < S.runs.length - 1 → size A < 2 ^ S.cut * (S.run (S.found A + 1)).start) := by
  have a : S.found A ≤ S.runs.length - 1 := Nat.findGreatest_le _
  have lo := Nat.findGreatest_spec (P := fun r => 2 ^ S.cut * (S.run r).start ≤ size A) (Nat.zero_le (S.runs.length - 1)) (by simp only [ho.1.2.2.2.2.2.2.2, size]; omega)
  exact ⟨by have := ho.1.1; omega, sub_nonneg.2 lo, fun c => not_le.1 (Nat.findGreatest_is_greatest (P := fun r => 2 ^ S.cut * (S.run r).start ≤ size A) (Nat.lt_succ_self _) c)⟩
theorem under_le (ho : S.sized) (A) : 0 ≤ S.under A ∧ 2 * S.under A ≤ 2 ^ S.slope := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' ho.1.2.2.2.2.1
  have p := two_pow_pos S.cut; have q := two_pow_pos (S.cut - S.slope); have := Int.ediv_nonneg (Int.emod_nonneg (size A) p.ne') q.le
  have : size A % 2 ^ S.cut / 2 ^ (S.cut - S.slope) < 2 ^ S.slope := Int.ediv_lt_of_lt_mul q (by rw [← pow_add, Nat.add_sub_cancel' ho.1.2.2.2.2.2.2.1.2.1]; exact Int.emod_lt_of_pos _ p)
  have : (2 : ℤ) ^ S.slope = 2 ^ (j + 2) * 2 := by rw [hj, pow_succ]
  unfold under; omega
theorem halves (h : Bits b w) : ∀ n, f + n ≤ w → ∑ i ∈ range n, (2 ^ i + 1) / 2 * b (f + i) = (spell b f n + 1) / 2
  | 0, _ => rfl
  | 1, hn => by have := h f hn; simp [spell]; omega
  | n + 2, hn => by
    rw [sum_range_succ, halves h (n + 1) (by omega), spell_succ (n + 1), pow_succ, show ((2 : ℤ) ^ n * 2 + 1) / 2 = 2 ^ n by omega, mul_right_comm]; omega
theorem middle_le {J H x u z g L U : ℤ} (hJ : 0 < J) (hx : |x| ≤ 5 * J) (hu : 0 ≤ u ∧ 4 * u ≤ H) (hz : 0 ≤ z ∧ z ≤ H) (hL : 0 ≤ L) (hU : 0 ≤ U ∧ 2 * U ≤ J * 2 * 2 * 2) (hg : g = -1 ∨ g = 1) :
    2 * |x * (u - z) + g * (J * 2 * 2 * u + U)| ≤ J * 2 * 2 * 2 * (2 * (L + H) + 1) := by
  have m := abs_le.1 (abs_mul_le hx (show |u - z| ≤ H by rw [abs_le]; omega)); have := mul_le_mul_of_nonneg_left hu.2 hJ.le; have := mul_nonneg hJ.le hu.1; have := mul_nonneg hJ.le hL
  refine le_trans (mul_le_mul_of_nonneg_left (a := 2) (abs_le.2 (?_ : -(6 * (J * H) + 4 * J) ≤ _ ∧ _)) (by norm_num)) (by linarith)
  rcases hg with rfl | rfl <;> constructor <;> linarith [m.1, m.2, hU.1, hU.2]
theorem fine_le (ho : S.ok) (hA : A < 2 ^ S.cut * S.most) : 2 * |S.fine A| ≤ 2 ^ S.slope * (2 * S.most + 1) := by
  obtain ⟨ho, ht⟩ := ho
  obtain ⟨hR, -, p⟩ := found_is (A := A) ho
  obtain ⟨-, -, -, q2, q3, q4, q5⟩ := ho.2.2.1 _ hR
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' ho.1.2.2.2.2.1
  have m := most_is ho; have g := two_pow_pos S.held; have U := under_le ho A; have hc := two_pow_pos S.cut; have J := two_pow_pos j
  have u := Int.ediv_nonneg (show 0 ≤ size A by unfold size; omega) hc.le
  have s1 := ht.1
  simp only [fine]
  rw [hj] at q2 q3 s1 U ⊢
  simp only [show j + 3 - 1 = j + 2 by omega, Nat.add_sub_cancel, pow_succ] at q2 q3 s1 U ⊢
  rcases (Nat.le_sub_one_of_lt hR).lt_or_eq with c | c
  · have w1 := weigh_le (bit_bits (S.past A) _) (first := (S.run (S.found A)).width) ((S.run (S.found A)).more.map (·.1)) le_rfl
    have w2 := weigh_le (bit_bits (S.past A) _) (first := (S.run (S.found A)).width) ((S.run (S.found A)).more.map (·.2)) le_rfl
    have : size A / 2 ^ S.cut < S.last.start := Int.ediv_lt_of_lt_mul hc (mul_comm S.last.start _ ▸ (p c).trans_le (mono ho c (by omega)))
    exact middle_le J (abs_le.2 (by omega)) (by omega) (by omega) m.2.1 U (by split_ifs <;> simp)
  rw [c, show S.run _ = S.last from rfl, s1, ht.2.1, ht.2.2.1]
  have : 1 ≤ S.most := by have := m.2.1; unfold most last at *; omega
  have := mul_le_mul_of_nonneg_left this J.le; have := mul_nonneg J.le u
  simp only [List.map, weigh]
  split_ifs with n
  · rw [abs_of_nonpos (by linarith)]; linarith
  have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt (show size A / 2 ^ S.cut < S.most from Int.ediv_lt_of_lt_mul hc (by rwa [size, if_neg n, mul_comm]))) J.le
  rw [abs_of_nonneg (by linarith)]; linarith
/-- What is rounded, and the argument without the length of the last piece once it is past. -/
def full (S : Silu) (A : ℤ) : ℤ := if 2 ^ S.cut * S.most ≤ A then 2 ^ S.slope * S.most + S.under A else S.fine A
def inner (S : Silu) (A : ℤ) : ℤ := if 2 ^ S.cut * S.most ≤ A then A - 2 ^ (S.cut + S.held) else A
def largest (S : Silu) : ℤ := (S.most + 1) * 2 ^ (S.slope - S.shift)
theorem value_is (ho : S.ok) (A) : S.value A = near (S.full A) S.shift ∧ |S.value A| ≤ S.largest ∧ |S.full A| ≤ 2 ^ 60 := by
  have m := most_is ho.1; have l := fine_le (A := A) ho; have := under_le ho.1 A; obtain ⟨⟨-, -, t0, t1, s0, s1, ⟨-, -, s2⟩, -⟩, -⟩ := ho.1
  have := two_pow_le (show S.held ≤ 40 by omega); have := two_pow_pos S.held; have : S.most = S.last.start + 2 ^ S.held := rfl
  have := le_abs_self (S.fine A); have := neg_abs_le (S.fine A)
  simp only [value, full, near, abs_le, largest, true_and]
  generalize S.slope = k, S.shift = j at *; interval_cases k <;> interval_cases j <;> split_ifs <;> omega
theorem value_le (ho : S.ok) (A) : |S.value A| ≤ S.largest := (value_is ho A).2.1
theorem lay (hS : S.ok) (h : Bits (t.bits W e) w) (z : ∀ r ∈ S.rules t f a, prime ∣ r.val W e) (hv : S.signAt f + 1 < w) :
    ∃ A, |A| ≤ 2 ^ 90 ∧ prime ∣ A - a.val W e ∧ S.Lay (t.bits W e) f (S.inner A) ∧ (t.bits W e (S.signAt f + 1) = if 2 ^ S.cut * S.most ≤ A then 1 else 0) ∧ (S.top t f).val W e = S.full A := by
  obtain ⟨ho, ht⟩ := hS; have hw : S.signAt f < w := by omega
  obtain ⟨⟨n0, n1, t0, t1, s0, s1, h0, z0⟩, next, runs, -⟩ := id ho
  set b := t.bits W e
  set s := b (S.signAt f) with hs
  set τ := plain b (S.signAt f) with hτ
  have hb : Bits τ w := plain_bits h hw
  have sb : s = 0 ∨ s = 1 := h _ hw
  have sq : (1 - 2 * s) * (1 - 2 * s) = 1 := by rcases sb with p | p <;> simp [p]
  have F := val_form (S := S) (f := f) h hw
  have pl (k) : (t.plane k - S.sign t f).val W e = (1 - 2 * s) * τ k := by simp only [hτ, plain, ← mul_assoc, ← hs, sq]; simp [sign, hs, b]
  simp only [rules, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at z
  obtain ⟨⟨⟨z1, z2, y1, y2, -⟩, z3⟩, z4⟩ := z
  have top := (runs 0 n0).1.2.2.2.2.1
  have mb : Bits (fun r => τ (f + S.total + S.first (r + 1) - 1)) (S.runs.length - 1) := fun r hr => hb _ (by have := (runs (r + 1) (by omega)).1; unfold signAt at hw; omega)
  have lv : (S.later t f).val W e = (1 - 2 * s) * ∑ r ∈ range (S.runs.length - 1), τ (f + S.total + S.first (r + 1) - 1) := by simp only [later, Ex.val_upTo, pl, mul_sum]
  obtain ⟨R, hR, mk⟩ : ∃ R < S.runs.length, ∀ r < S.runs.length - 1, τ (f + S.total + S.first (r + 1) - 1) = if r + 1 = R then 1 else 0 := by
    have := mb.sum
    simp only [Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_one, lv, sign, Cell.val_plane] at z2
    change _ ∣ (s + _) * (s + _ - 1) at z2
    have c := never (A := 100) (B := 100) z2 (by rcases sb with p | p <;> rw [p, abs_le] <;> omega) (by rcases sb with p | p <;> rw [p, abs_le] <;> omega)
    by_cases q : ∑ r ∈ range (S.runs.length - 1), τ (f + S.total + S.first (r + 1) - 1) = 0
    · exact ⟨0, n0, fun j hj => by simpa using (sum_eq_zero_iff_of_nonneg fun i hi => (mb.le (mem_range.1 hi)).1).1 q j (mem_range.2 hj)⟩
    · obtain ⟨j, hj, q⟩ := mb.one_hot (by rcases sb with p | p <;> rw [p] at c <;> omega)
      exact ⟨j + 1, by omega, fun i hi => by simpa using q i hi⟩
  have mv (r) (hr : r < S.runs.length) : (S.marker t f r).val W e = (1 - 2 * s) * if r = R then 1 else 0 := by
    cases r with
    | succ r => rw [marker, pl, mk r (by omega)]
    | zero =>
      simp only [marker, Ex.val_sub, Ex.val_mul, Ex.val_one, Ex.val_ofNat, lv, sum_congr rfl fun r m => mk r (mem_range.1 m)]
      cases R with
      | zero => simp [sign, hs, b]
      | succ R => simp [sign, hs, b, show R < S.runs.length - 1 by omega]
  have room (r) (hr : r < S.runs.length) : f + S.total + S.first r + (S.run r).more.length ≤ w := by have := (runs r hr).1; unfold signAt at hw; omega
  have off (r) (hr : r < S.runs.length) (ne : r ≠ R) : ∀ i < (S.run r).more.length, τ (f + S.total + S.first r + i) = 0 := by
    by_cases c : (S.run r).more = []; · simp [c]
    have q := z4 r ⟨hr, c⟩
    simp only [Ex.val_mul, Ex.val_sub, Ex.val_one, Ex.val_ofNat, mv r hr, F, if_neg ne, List.map_const', weigh_ones, sign, Cell.val_plane, mul_zero, sub_zero, ← mul_assoc] at q
    exact none_of hb (by rwa [show (1 - 2 * t.bits W e (S.signAt f)) = 1 - 2 * s from rfl, sq, one_mul] at q) (room r hr) (by have := (runs r hr).1; omega)
  have pk (v vs) (hv : ∀ R, (vs R).length ≤ R.more.length) : (S.pick t f v vs).val W e = (1 - 2 * s) * (v (S.run R) + weigh τ (f + S.total + S.first R) (vs (S.run R))) := by
    simp only [pick, Ex.val_upTo, Ex.val_add, Ex.val_mul, Ex.val_num, F]
    rw [sum_eq_single_of_mem R (mem_range.2 hR) fun r m ne => by
      rw [mv r (mem_range.1 m), if_neg ne, weigh_zero fun i hi => off r (mem_range.1 m) ne i (hi.trans_le (hv _))]; simp, mv R hR, if_pos rfl]; ring
  obtain ⟨⟨c0, c1, c2, c3, -⟩, p0, p1, p2, p3, p4, p5⟩ := runs R hR
  have ov (k n) : (S.offset t f k n).val W e = (1 - 2 * s) * spell τ (f + k) n := by rw [offset, F, weigh_range]; rfl
  have o1 := hb.spell f S.total (by have := room R hR; omega)
  have low (c) (hc : c ≤ S.total) (u : ∀ k < S.total - c, τ (f + c + k) = 0) : spell τ f S.total < 2 ^ c := by
    rw [← Nat.add_sub_cancel' hc, spell_add, show spell τ (f + c) _ = 0 from sum_eq_zero fun k m => by rw [u k (mem_range.1 m), mul_zero]]
    simpa using (hb.spell f _ (by have := room R hR; omega)).2
  have l : spell τ f S.total < 2 ^ (S.run R).width := by
    rcases c1.lt_or_eq with c | c; swap; · exact c ▸ o1.2
    have q := z3 _ ⟨c, c2⟩
    rw [Ex.val_mul, pk _ _ (by simp), F, weigh_ones, if_pos rfl, weigh, add_zero, mul_one, ← mul_assoc, sq, one_mul] at q
    exact low _ c1 (none_of hb q (by have := room R hR; omega) (by omega))
  have v1 := hb.spell (f + S.total + S.first R) (S.run R).more.length (room R hR)
  have pw : (2 : ℤ) ^ (S.run R).width = 2 ^ S.cut * 2 ^ ((S.run R).width - S.cut) := by rw [← pow_add, Nat.add_sub_cancel' c0]
  have sv : (S.start t f).val W e = (1 - 2 * s) * ((S.run R).start + 2 ^ ((S.run R).width - S.cut) * spell τ (f + S.total + S.first R) (S.run R).more.length) + 2 ^ S.held * b (S.signAt f + 1) := by
    rw [start, Ex.val_add, pk _ _ (by simp), weigh_range]; simp only [spell, mul_sum, pow_add, mul_assoc]; rfl
  generalize ho' : spell τ f S.total = o at *
  generalize hv' : spell τ (f + S.total + S.first R) (S.run R).more.length = v at *
  have vm := mul_le_mul_of_nonneg_left (show v ≤ 2 ^ (S.run R).more.length - 1 by omega) (two_pow_pos ((S.run R).width - S.cut)).le
  have v0 := mul_nonneg (two_pow_pos ((S.run R).width - S.cut)).le v1.1
  generalize hu : (S.run R).start + 2 ^ ((S.run R).width - S.cut) * v = u at *
  have hh := two_pow_le (show S.held ≤ 40 by omega); have hc := two_pow_le (show S.cut ≤ 40 by omega); have := two_pow_le t0
  have z5 := abs_le.1 (abs_mul_le (x := 2 ^ S.cut) (y := u) (A := 2 ^ 40) (B := 2 ^ 40) (abs_le.2 ⟨by have := two_pow_pos S.cut; omega, hc⟩) (abs_le.2 (by omega)))
  have z6 := mul_nonneg (two_pow_pos S.cut).le (show 0 ≤ u by omega)
  set A := (1 - 2 * s) * (2 ^ S.cut * u + o) - s with hA
  have neg : (A < 0 ↔ s = 1) ∧ size A = 2 ^ S.cut * u + o := by unfold size; rcases sb with p | p <;> rw [p] at hA <;> split_ifs <;> omega
  have e1 : 2 ^ S.cut * u = 2 ^ S.cut * (S.run R).start + 2 ^ (S.run R).width * v := by rw [← hu, pw]; ring
  have e2 := mul_nonneg (two_pow_pos (S.run R).width).le v1.1
  have fd : S.found A = R := Nat.findGreatest_eq_iff.2 ⟨by omega, fun _ => by omega, fun k hk hk' => not_le.2 (by
    have := mono ho hk (by omega); rw [next R (by omega), pow_add] at this
    have := mul_le_mul_of_nonneg_left (show v + 1 ≤ 2 ^ (S.run R).more.length by omega) (two_pow_pos (S.run R).width).le
    linarith [neg.2])⟩
  have pa : S.past A = o + 2 ^ (S.run R).width * v := by rw [past, fd, neg.2]; omega
  have fl := floor_eq pa o1.1 l
  have nb (i) (hi : i < (S.run R).more.length) : τ (f + S.total + S.first R + i) = bit (S.past A) ((S.run R).width + i) := by
    rw [← bit_div, fl.1, ← hv']; exact hb.bit_spell hi (room R hR)
  have wc (cs : List ℤ) (hl : cs.length = (S.run R).more.length) : weigh τ (f + S.total + S.first R) cs = weigh (bit (S.past A)) (S.run R).width cs := weigh_congr cs fun i hi => nb i (hl ▸ hi)
  have rd : spell τ (f + S.cut) S.held = o / 2 ^ S.cut % 2 ^ S.held := by
    have := room R hR
    rw [← ho', (spell_cut hb f S.total S.cut).1, (spell_cut hb (f + S.cut) (S.total - S.cut) S.held).2]
  have un (x) (hx : size x % 2 ^ S.cut = o % 2 ^ S.cut) : (S.form t f (f + (S.cut - S.slope)) ((List.range S.slope).map fun i => (2 ^ i + 1) / 2)).val W e = (1 - 2 * s) * S.under x := by
    have := room R hR
    rw [F, weigh_range, halves hb _ (by omega), under, hx, ← ho', (spell_cut hb f S.total S.cut).2, (spell_cut hb f S.cut (S.cut - S.slope)).1, Nat.sub_sub_self h0.2.1]
  have sg : (if A < 0 then -1 else 1 : ℤ) = 1 - 2 * s := by split_ifs <;> omega
  have L : S.Lay b f A := ⟨by split_ifs <;> omega, by rw [fd, fl.2]; exact ho', fun r hr => by rw [fd]; exact mk r (by omega), fun r hr i hi => by rw [fd]; split_ifs with c; exacts [c ▸ nb i (c ▸ hi), off r hr c i hi]⟩
  have lim : |A| ≤ 2 ^ 89 := by rcases sb with p | p <;> rw [p] at hA <;> rw [abs_le] <;> omega
  have m := most_is ho; have g := two_pow_le (t1.trans t0); have g' := two_pow_pos (S.cut + S.held); have e3 := mul_nonneg (two_pow_pos S.cut).le m.2.1
  have la (c : R = S.runs.length - 1) : (S.run R).slope = 2 ^ (S.slope - 1) ∧ (S.run R).zero = 0 ∧ (S.run R).more = [] ∧ 2 ^ S.cut * u = 2 ^ S.cut * S.last.start := by
    subst c; exact ⟨ht.1, ht.2.1, ht.2.2.1, by rw [show S.run _ = S.last from rfl, ht.2.2.1] at v1; rw [e1, show v = 0 by simp at v1; omega]; simp [last]⟩
  replace z1 : prime ∣ A + 2 ^ (S.cut + S.held) * b (S.signAt f + 1) - a.val W e := by
    convert z1 using 1; simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, sv, ov, add_zero, ho', sign, Cell.val_plane, hA]; ring
  simp only [Silu.top, slopes, lever, plus, read, level, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Ex.val_ofNat, sv, ov, pk _ _ fun _ => (List.length_map _).le, sign, Cell.val_plane, val_ones] at y1 y2 ⊢
  rw [show t.bits W e = b from rfl] at y1 y2 ⊢; rw [← hs] at y1 y2
  rcases h _ hv with p | p <;> rw [p] at y1 y2 z1 ⊢; swap
  · have k := mk (S.runs.length - 2) (by have := ht.2.2.2.2.1; omega); have := h (S.signAt f - 1) (by omega); have := zero_of_le y1 (by omega) (by omega)
    have s0 : s = 0 := by omega
    rw [show S.runs.length - 2 + 1 = S.runs.length - 1 by have := ht.2.2.2.2.1; omega, show _ - 1 = S.signAt f - 1 by have := ht.2.2.2.2.1; unfold signAt; omega, hτ, plain, ← hs, s0] at k
    obtain ⟨l1, l2, l3, l4⟩ := la (by omega)
    have c : 2 ^ S.cut * S.most ≤ A + 2 ^ (S.cut + S.held) := by rw [s0] at hA; omega
    refine ⟨_, by rw [abs_le] at *; omega, by simpa using z1, by rwa [inner, if_pos c, add_sub_cancel_right], (if_pos c).symm, ?_⟩
    rw [full, if_pos c, un (A + 2 ^ (S.cut + S.held)) (by rw [size, if_neg (by omega), pow_add, Int.add_mul_emod_self_left, hA, s0]; simp), l1, l2, l3, s0, show (2 : ℤ) ^ S.slope = 2 ^ (S.slope - 1) * 2 by rw [← pow_succ]; congr 1; omega]; simp only [List.map, weigh]; ring
  have lo : s = 1 ∧ R = S.runs.length - 1 ∨ o < 2 ^ (S.cut + S.held) := by
    by_cases c : R < S.runs.length - 1; · exact .inr (l.trans_le (two_pow_le (ht.2.2.2.2.1.2.2 R c)))
    rcases sb with s0 | s0; swap; · exact .inl ⟨s0, by omega⟩
    refine .inr (low _ t1 fun k hk => ?_)
    rw [hτ, plain, ← hs, s0, none_of h (by simpa [s0] using y2) (by have := room R hR; omega) (by omega) k hk]; rfl
  have c : ¬2 ^ S.cut * S.most ≤ A := by
    have : A ≤ size A := by unfold size; omega
    by_cases c : R < S.runs.length - 1; · have := ((found_is ho).2.2 (fd ▸ c)).trans_le (mono ho (k := S.runs.length - 1) (by omega) (by omega)); unfold last at m; omega
    have := (la (by omega)).2.2.2; omega
  refine ⟨A, by omega, by simpa using z1, by rwa [inner, if_neg c], (if_neg c).symm, ?_⟩
  simp only [full, if_neg c, un A (by rw [neg.2]; simp), fine, fd, sg, wc _ (List.length_map _)]
  rcases lo with ⟨s1, c⟩ | c
  · obtain ⟨l1, l2, l3, -⟩ := la c; rw [l1, l2, l3, s1]; simp only [List.map, weigh]; ring
  rw [rd, Int.emod_eq_of_lt (Int.ediv_nonneg o1.1 (two_pow_pos _).le) (Int.ediv_lt_of_lt_mul (two_pow_pos _) (by rwa [mul_comm, ← pow_add])), neg.2, add_comm _ o, Int.add_mul_ediv_left _ _ (two_pow_pos _).ne']
  rcases sb with p | p <;> rw [p] <;> ring
theorem forces (ho : S.ok) (h : Bits (t.bits W e) w) (z : ∀ r ∈ S.all t f a q, prime ∣ r.val W e) (hq : |q.val W e| ≤ 2 ^ 88) (ha : |a.val W e| ≤ 2 ^ 120) (hw : S.signAt f + 2 + S.shift ≤ w) :
    q.val W e = S.value (a.val W e) := by
  obtain ⟨A, l, p, -, -, v⟩ := lay ho h (fun r m => z r (.tail _ m)) (by omega)
  obtain rfl := eq_of_near p (by omega) (by omega)
  have := value_is ho (a.val W e)
  rw [shifted_forces h (z _ (.head _)) hq (by rw [v]; omega) (by have := ho.1.1; omega) hw, v, this.1]
theorem one (ho : S.ok) (h : Bits (t.bits W e) w) (h' : Bits (t.bits W' e) w) (z : ∀ r ∈ S.all t f a q, prime ∣ r.val W e) (z' : ∀ r ∈ S.all t f a q, prime ∣ r.val W' e)
    (hq : |q.val W e| ≤ 2 ^ 88) (hq' : |q.val W' e| ≤ 2 ^ 88) (ha : a.val W' e = a.val W e) (hw : S.signAt f + 2 + S.shift ≤ w) :
    q.val W' e = q.val W e ∧ Same (t.bits W e) (t.bits W' e) f (S.signAt f + 2 + S.shift) := by
  obtain ⟨A, l, p, L, u, v⟩ := lay ho h (fun r m => z r (.tail _ m)) (by omega)
  obtain ⟨A', l', p', L', u', v'⟩ := lay ho h' (fun r m => z' r (.tail _ m)) (by omega)
  obtain rfl := same_mod p (ha ▸ p') (by omega) (by omega)
  have := shifted_same h h' (z _ (.head _)) (z' _ (.head _)) hq hq' (by rw [v, v']) (by have := ho.1.1; omega) hw
  exact ⟨this.1, ((L.same ho.1 L' h h' (by omega)).trans (g' := S.signAt f + 1) (h := S.signAt f + 2) fun k _ _ => by rw [show k = S.signAt f + 1 by omega, u, u']).trans this.2⟩
end KL.Super.Silu
