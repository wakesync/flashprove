-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- residue.rs: arithmetic modulo an odd number. Every word stands for a residue, so the only premise is that the modulus was checked. -/
import FV.Gen.Funs
import FV.Proof.Limbs
open Aeneas Aeneas.Std Result Tie fv FV.Field
namespace FV.Residue

/-- A half, if n is odd. -/
def half (n : ℕ) : ZMod n := (n / 2 + 1 : ℕ)
/-- 1 / 2 ^ 128 -/
def unit (n : ℕ) : ZMod n := half n ^ 128
/-- The residue that a word stands for. -/
def res (n : ℕ) (a : residue.Q) : ZMod n := (a.val : ℕ) * unit n
def sum (n : ℕ) (t : residue.Total) : ZMod n := ((t.low.val : ℕ) * unit n + (t.high.val : ℕ)) * unit n

/-- f was prepared from the residue s. -/
def Prepared (n : ℕ) (f : residue.Factor) (s : ZMod n) : Prop :=
  if f.weighs then Limbs.Holds 30 1 f.q n ∧ Limbs.Weigh 30 f.weights (s * 2 ^ 30) else (f.low.val : ℕ) = s * 2 ^ 64 ∧ (f.high.val : ℕ) = s * 2 ^ 127

/-- What check has seen: m is the modulus n, with its inverse. -/
structure Valid (m : residue.Modulus) (n : ℕ) : Prop where
  q : m.q.val = n
  short : n < 2 ^ 126
  inverse : n % 2 ^ 64 * m.inverse.val % 2 ^ 64 = 2 ^ 64 - 1

variable {m : residue.Modulus} {n : ℕ}
@[simp] theorem res_zero : res n 0#u128 = 0 := by simp [res]
theorem Valid.odd (h : Valid m n) : n % 2 = 1 := by
  have := Nat.odd_iff.1 (Nat.Odd.of_mul_left (m := n % 2 ^ 64) (n := m.inverse.val) (Nat.odd_iff.2 (by have := h.inverse; omega))); omega
theorem two_half (odd : n % 2 = 1) : 2 * half n = 1 := by
  have := congrArg (Nat.cast (R := ZMod n)) (show 2 * (n / 2 + 1) = n + 1 by omega)
  simpa [half] using this
theorem Valid.cancel (h : Valid m n) : 2 ^ 128 * unit n = 1 := by rw [unit, ← mul_pow, two_half h.odd, one_pow]
theorem size : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]

theorem less_spec {a b q : U128} (e : q.val = n) (short : n < 2 ^ 126) (h : b.val ≤ n) : residue.less a b q ⦃ r =>
    (r.val : ZMod n) = a.val - b.val ∧ (a.val < b.val + n → r.val < n) ⦄ok := by
  have := lt128 a
  unfold residue.less; simp only [lift, bind_tc_ok]
  ob (o_assert _) => _ small; step as ⟨d, hd⟩; ob (o_shr _ _) => s ⟨-, (hs : _ = _ >>> 63)⟩; step as ⟨q0, h0⟩; step as ⟨q1, h1⟩; step as ⟨t, ht⟩
  replace small : a.val < 2 ^ 127 := by simpa using small
  rw [ws] at hd
  replace ht : t.val = if a.val < b.val then n else 0 := by
    simp only [ht, UScalar.val_and]; split
    · obtain rfl : s = 1#u64 := UScalar.eq_of_val_eq (show _ = 1 by omega)
      rw [show (core.num.U64.wrapping_sub 0#u64 1#u64).val = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]; omega
    · obtain rfl : s = 0#u64 := UScalar.eq_of_val_eq (show _ = 0 by omega)
      rw [show (core.num.U64.wrapping_sub 0#u64 0#u64).val = 0 from rfl]; simp
  have same : (core.num.U128.wrapping_add (core.num.U128.wrapping_sub a b) t).val + b.val = a.val + if a.val < b.val then n else 0 := by
    rw [wa, ws, ht]; split <;> omega
  refine ⟨eq_sub_of_add_eq ?_, fun _ => by split at same <;> omega⟩
  rw [← Nat.cast_add, same]; simp

theorem step_spec (h : Valid m n) (x : U128) : residue.Modulus.step m x ⦃ r => (r.val : ZMod n) * 2 ^ 64 = x.val ∧ 2 ^ 64 * r.val ≤ x.val + (2 ^ 64 - 1) * n ⦄ok := by
  unfold residue.Modulus.step; simp only [lift, bind_tc_ok]
  step as ⟨x0, hx0⟩; generalize hk : core.num.U64.wrapping_mul x0 m.inverse = k
  step as ⟨q1, hq1⟩; step as ⟨x1, hx1⟩; step as ⟨q0, hq0⟩; step as ⟨l, c, e⟩; step as ⟨a, b, f⟩
  refine ospec_mono (join_spec _ _) fun r hr => ?_
  rw [h.q] at hq0 hq1
  have whole : (k.val * q0.val + x0.val) % 2 ^ 64 = 0 := by
    rw [← hk, core.num.U64.wrapping_mul_val_eq, size, Nat.add_mod, Nat.mod_mul_mod, mul_assoc, mul_comm _ q0.val, ← Nat.mul_mod_mod, hq0, h.inverse]; omega
  have exact : 2 ^ 64 * r.val = x.val + k.val * n := by
    have : k.val * n = k.val * q0.val + 2 ^ 64 * (k.val * q1.val) := by rw [hq0, hq1, mul_left_comm, ← mul_add, Nat.mod_add_div]
    have := lt64 l; omega
  refine ⟨?_, exact ▸ Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (lt64 k))) _⟩
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, add_zero, mul_comm (2 ^ 64 : ℕ)] using congrArg (Nat.cast (R := ZMod n)) exact

theorem lower_spec (h : Valid m n) (low high : U128) : residue.Modulus.lower m low high ⦃ r =>
    (r.val : ZMod n) = low.val * unit n + high.val ∧ (high.val < n → r.val < n) ⦄ok := by
  unfold residue.Modulus.lower
  ob (step_spec h _) => x ⟨hx, le⟩; ob (step_spec h _) => y ⟨hy, le'⟩; ob (o_add _ _) => s hs
  refine ospec_mono (less_spec h.q h.short h.q.le) fun r ⟨hr, lt⟩ => ⟨?_, fun _ => lt (by have := lt128 low; have := h.q; omega)⟩
  rw [hr, hs, h.q, ZMod.natCast_self, Nat.cast_add]
  linear_combination unit n * hx + unit n * 2 ^ 64 * hy - (y.val : ZMod n) * h.cancel

@[step] theorem check_spec (m : residue.Modulus) : residue.Modulus.check m ⦃ _ => Valid m m.q.val ⦄ok := by
  unfold residue.Modulus.check; simp only [lift, bind_tc_ok]
  ob (o_assert _) => _ short
  step as ⟨l, e⟩
  exact ospec_mono (o_assert _) fun _ g => ⟨rfl, by simpa using short, by rw [← e, ← size, ← core.num.U64.wrapping_mul_val_eq, g, size]; rfl⟩

@[step] theorem new_spec (q : U128) : residue.Modulus.new q ⦃ m => Valid m q.val ⦄ok := by
  unfold residue.Modulus.new
  ob (o_any _) => _ _; ob (o_any _) => _ _; ob (o_any _) => _ _; ob (check_spec _) => _ h; oend; exact h

theorem begin_spec (c : residue.Q) : residue.begin c ⦃ t => sum n t = res n c ⦄ok := (ospec_ok _).2 (by simp [sum, res])

variable (h : Valid m n)
include h

theorem plus_spec (a b : residue.Q) : residue.Modulus.plus m a b ⦃ r => res n r = res n a + res n b ⦄ok := by
  unfold residue.Modulus.plus
  ob (o_add _ _) => s hs; ob (less_spec h.q h.short h.q.le) => r ⟨hr, -⟩; oend
  simp [res, hr, hs, h.q, add_mul]

theorem onto_spec (a c : residue.Q) : residue.Modulus.onto m a c ⦃ r => res n r = res n a + res n c ⦄ok := by
  unfold residue.Modulus.onto; split
  · oend; simp [*]
  · exact plus_spec h a c

theorem minus_spec (a b : residue.Q) : residue.Modulus.minus m a b ⦃ r => res n r = res n a - res n b ⦄ok := by
  unfold residue.Modulus.minus
  ob (o_assert _) => _ le; ob (less_spec h.q h.short (h.q ▸ le)) => r ⟨hr, -⟩; oend
  simp [res, hr, sub_mul]

theorem times_spec (a b : residue.Q) : residue.Modulus.times m a b ⦃ r => res n r = res n a * res n b ⦄ok := by
  unfold residue.Modulus.times
  step as ⟨l, u, e⟩; ob (lower_spec h _ _) => r ⟨hr, -⟩; oend
  replace e := congrArg (Nat.cast (R := ZMod n)) (show l.val + 2 ^ 128 * u.val = a.val * b.val by simpa using e)
  push_cast at e; simp only [res]
  linear_combination unit n * hr + unit n ^ 2 * e - (u.val : ZMod n) * unit n * h.cancel

theorem times_plus_spec (a b c : residue.Q) : residue.Modulus.times_plus m a b c ⦃ r => res n r = res n a * res n b + res n c ⦄ok :=
  ospec_bind (times_spec h a b) fun x e => e ▸ onto_spec h x c

theorem radix_spec : residue.Modulus.radix m ⦃ r => res n r = 2 ^ 128 ⦄ok := by
  unfold residue.Modulus.radix
  ob (lower_spec h _ _) => x ⟨hx, -⟩; ob (lower_spec h _ _) => y ⟨hy, -⟩; ob (o_assert _) => _ rfl; oend
  simp only [hx, UScalar.ofNatCore_val_eq, Nat.cast_zero, Nat.cast_one, add_zero] at hy
  rw [res]; linear_combination (-2 ^ 128) * hy - (m.square.val : ZMod n) * unit n * h.cancel

theorem radix_res (w : U128) : 2 ^ 128 * res n w = w.val := by rw [res, mul_left_comm, h.cancel, mul_one]

theorem of_spec (w : U128) : residue.Modulus.of m w ⦃ r => res n r = w.val ⦄ok := by
  unfold residue.Modulus.of; split
  · oend; simp [*]
  · ob (radix_spec h) => x hx
    exact ospec_mono (times_spec h _ _) fun r e => by rw [e, hx, mul_comm, radix_res h]

theorem closed_spec {q t k x} (hq : Limbs.Holds 30 1 q n) (ht : Limbs.Holds 30 k t x) (room : k ≤ 2 ^ 31) {s : ZMod n} (e : x = s * 2 ^ 30) :
    residue.Modulus.closed m q t ⦃ r => r.val = s ⦄ok := by
  simp only [residue.Modulus.closed, lift, bind_tc_ok]
  ob (o_rem _ _) => j ⟨-, (hj : _ = _ % 1073741824)⟩; ob (Limbs.more_spec (i := 2 ^ 30) ht hq (by omega) (by omega)) => u hu
  ob (Limbs.upper_spec (S := 30#u32) (.inl rfl) hu (by omega)) => y (hy : _ % 2 ^ 30 + 2 ^ 30 * _ = _)
  refine ospec_mono (less_spec h.q h.short h.q.le) fun r ⟨hr, _⟩ => ?_
  have whole : (x + j.val * n) % 2 ^ 30 = 0 := by
    have inverse : m.inverse.val * n % 2 ^ 30 = 2 ^ 30 - 1 := by have := h.inverse; rw [Nat.mod_mul_mod, mul_comm] at this; omega
    have : j.val * n % 2 ^ 30 = t.a.val * (2 ^ 30 - 1) % 2 ^ 30 := by
      rw [show j.val = t.a.val * m.inverse.val % 2 ^ 30 by rw [core.num.U64.wrapping_mul_val_eq, size] at hj; omega, Nat.mod_mul_mod, mul_assoc, ← Nat.mul_mod_mod, inverse]
    have := ht.num; omega
  replace hy := congrArg (Nat.cast (R := ZMod n)) (show 2 ^ 30 * y.val = x + j.val * n by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, e] at hy
  rw [hr, h.q, ZMod.natCast_self]; linear_combination unit n * 2 ^ 98 * hy - ((y.val : ZMod n) - s) * h.cancel

theorem shifted_spec {q x} (hq : Limbs.Holds 30 1 q n) {s s' : ZMod n} (hx : Limbs.Is 30 x s) {k : U64} (short : k.val ≤ 64) (e : k.val * s = s' * 2 ^ 30) :
    residue.Modulus.shifted m q x k ⦃ r => Limbs.Is 30 r s' ⦄ok := by
  obtain ⟨x, hx, rfl⟩ := hx
  unfold residue.Modulus.shifted
  ob (Limbs.more_spec (Limbs.zero _) hx short (by omega)) => t ht; ob (closed_spec h hq ht (by omega) (s := s') (by simpa using e)) => y hy
  exact ospec_mono (Limbs.cut_spec (.inl rfl) _) fun r hr => ⟨_, hr, hy⟩

theorem prepare_spec (c : residue.Q) (k) : residue.Modulus.prepare m c k ⦃ f => Prepared n f (res n c) ⦄ok := by
  unfold residue.Modulus.prepare; ob (o_any _) => _ -; split
  · ob (Limbs.cut_spec (.inl rfl) _) => q hq; ob (Limbs.cut_spec (.inl rfl) _) => w hw; rw [h.q] at hq
    replace hw : Limbs.Is 30 w (res n c * 2 ^ 30 * 2 ^ 98) := ⟨_, hw, by rw [← radix_res h]; ring⟩
    ob (shifted_spec h hq hw (s' := res n c * 2 ^ 30 * 2 ^ 73) (by simp) (by simp; ring)) => _ h3
    ob (shifted_spec h hq h3 (s' := res n c * 2 ^ 30 * 2 ^ 48) (by simp) (by simp; ring)) => _ h2
    ob (shifted_spec h hq h2 (s' := res n c * 2 ^ 30 * 2 ^ 24) (by simp) (by simp; ring)) => _ h1
    ob (shifted_spec h hq h1 (s' := res n c * 2 ^ 30) (by simp) (by simp; ring)) => _ h0
    oend; exact ⟨hq, h0, h1, h2, h3, hw⟩
  ob (step_spec h _) => x ⟨hx, -⟩; ob (o_rem _ _) => b ⟨-, (hb : _ = _ % 2)⟩
  refine ospec_bind (P := fun t => t.val = n * b.val) ?_ fun t ht => ?_
  · split <;> oend
    · simp [*]
    · rw [show b.val = 1 by scalar_tac, h.q, mul_one]
  ob (o_add _ _) => s hs; ob (o_div _ _) => y ⟨-, (hy : _ = _ / 2)⟩; oend
  replace hy : 2 * y.val = c.val + n * b.val := by
    have := h.odd; rcases Nat.mod_two_eq_zero_or_one c.val with e | e <;> rw [e] at hb <;> rw [hb] at ht ⊢ <;> omega
  replace hy := congrArg (Nat.cast (R := ZMod n)) hy
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, Nat.cast_ofNat] at hy
  simp only [Prepared, res, Bool.false_eq_true, ↓reduceIte]
  exact ⟨by linear_combination unit n * 2 ^ 64 * hx - (x.val : ZMod n) * h.cancel, by linear_combination unit n * 2 ^ 127 * hy - (y.val : ZMod n) * h.cancel⟩

theorem product_spec {f s} (g : Prepared n f s) (b : residue.Q) : residue.Modulus.product m f b ⦃ r => res n r = s * res n b ⦄ok := by
  unfold residue.Modulus.product Prepared at *; split <;> rename_i c <;> simp only [c, Bool.false_eq_true, ↓reduceIte] at g
  · ob (Limbs.weigh_spec (Limbs.zero _) (by omega) b g.2) => t ⟨_, ht, e⟩
    ob (closed_spec h g.1 ht (by omega) (s := s * b.val) (by rw [e]; simp; ring)) => r hr; oend; rw [res, hr, res, mul_assoc]
  step as ⟨x0, hx0⟩; ob (o_rem _ _) => b0 ⟨-, (h0 : _ = _ % 9223372036854775808)⟩; step as ⟨x1, hx1⟩; ob (o_mul _ _) => y (hy : _ = 2 * _)
  ob (o_div _ _) => y' ⟨-, (hy' : _ = _ / 9223372036854775808)⟩; ob (o_add _ _) => b1 h1
  step as ⟨c0, hc0⟩; step as ⟨u, k, e0⟩; step as ⟨d0, hd0⟩; step as ⟨w0, l, e1⟩; step as ⟨c1, hc1⟩; step as ⟨v, i, e2⟩; step as ⟨d1, hd1⟩; step as ⟨w1, j, e3⟩
  step as ⟨w, hw⟩; ob (step_spec h _) => t ⟨ht, -⟩; ob (o_add _ _) => top htop; step as ⟨p, hp⟩; ob (o_add _ _) => a ha
  ob (less_spec h.q h.short h.q.le) => r ⟨hr, -⟩; oend
  have parts := congrArg (Nat.cast (R := ZMod n)) (show b.val = b0.val + 2 ^ 63 * b1.val by omega)
  have all : w.val + 2 ^ 64 * p.val = b0.val * f.low.val + b1.val * f.high.val := by
    rw [← Nat.mod_add_div f.low.val (2 ^ 64), ← Nat.mod_add_div f.high.val (2 ^ 64), ← hc0, ← hc1, ← hd0, ← hd1, hw, hp, htop]
    zify at e0 e1 e2 e3 ⊢
    linear_combination e0 + e1 + 2 ^ 64 * (e2 + e3)
  replace all := congrArg (Nat.cast (R := ZMod n)) all
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, g.1, g.2] at all parts
  simp only [res, hr, ha, h.q, ZMod.natCast_self, Nat.cast_add, parts]
  linear_combination unit n ^ 2 * 2 ^ 64 * (ht + all) - unit n * ((t.val : ZMod n) + p.val - s * (b0.val + 2 ^ 63 * b1.val)) * h.cancel

theorem scaled_spec {f s} (g : Prepared n f s) (b c : residue.Q) : residue.Modulus.scaled m f b c ⦃ r => res n r = s * res n b + res n c ⦄ok := by
  unfold residue.Modulus.scaled; split
  · oend; simp [*]
  · exact ospec_bind (product_spec h g b) fun x e => e ▸ onto_spec h x c

theorem value_spec (a : residue.Q) : residue.Modulus.value m a ⦃ r => r.val = (res n a).val ⦄ok := by
  refine ospec_mono (lower_spec h _ _) fun r ⟨e, lt⟩ => ?_
  rw [show res n a = r.val by simpa [res] using e.symm, ZMod.val_natCast_of_lt (lt (by have := h.odd; simp; omega))]

theorem pow_spec (a : residue.Q) (e : U128) : residue.Modulus.pow m a e ⦃ r => res n r = res n a ^ e.val ⦄ok := by
  unfold residue.Modulus.pow
  ob (of_spec h _) => one first
  refine loop_inv (fun s => res n s.2.2 * res n s.2.1 ^ s.1.val = res n a ^ e.val) (by simp [first]) ?_
  rintro ⟨k, x, y⟩ inv
  dsimp only at inv ⊢
  unfold residue.Modulus.pow_loop.body
  split
  · step as ⟨b, _, hb⟩
    refine ospec_bind (P := fun y' => res n y' = res n y * res n x ^ (k.val % 2)) ?_ fun y' hy => ?_
    · split <;> rename_i c
      · exact ospec_mono (times_spec h _ _) fun r g => by rw [g, ← hb, c]; simp
      · oend; rw [show k.val % 2 = 0 by scalar_tac]; simp
    ob (times_spec h _ _) => x' hx; step as ⟨k', _, hk⟩
    rw [← inv, hy, hx, hk, ← pow_two, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]
  · oend; rename_i c; dsimp only
    rw [← inv, show k.val = 0 by simpa using c]; simp

theorem more_spec (t : residue.Total) (a b : residue.Q) : residue.Modulus.more m t a b ⦃ r => sum n r = sum n t + res n a * res n b ⦄ok := by
  unfold residue.Modulus.more; split
  · oend; rename_i c; simp only [Bool.or_eq_true, decide_eq_true_eq] at c; rcases c with rfl | rfl <;> simp
  step as ⟨l, u, e⟩; ob (o_add _ _) => s hs; ob (less_spec h.q h.short h.q.le) => r ⟨hr, -⟩; oend
  replace e := congrArg (Nat.cast (R := ZMod n)) e
  push_cast at e; simp only [sum, res, hr, hs, h.q, ZMod.natCast_self, Nat.cast_add]
  linear_combination unit n ^ 2 * e - (u.val : ZMod n) * unit n * h.cancel

theorem finish_spec (t : residue.Total) : residue.Modulus.finish m t ⦃ r => res n r = sum n t ⦄ok := by
  unfold residue.Modulus.finish; split
  · oend; simp [res, sum, *]
  ob (lower_spec h _ _) => r ⟨hr, -⟩; oend; rw [res, hr, sum]

theorem settle_spec (low above top c) : residue.Modulus.settle m low above top c ⦃ r =>
    res n r = ((low.val + 2 ^ 128 * (above.val + 2 ^ 128 * top.val) : ℕ) : ZMod n) * unit n ^ 2 + res n c ⦄ok := by
  unfold residue.Modulus.settle
  refine ospec_bind (P := fun x => (x.val : ZMod n) = (above.val + 2 ^ 128 * top.val : ℕ)) ?_ fun x hx => ?_
  · unfold residue.Modulus.rest; simp only [lift, bind_tc_ok]
    ob (o_any _) => _ -; step as ⟨q1, h1⟩; split
    · oend; rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; simp [c.1]
    iterate 6 ob (o_any _) => _ -
    ob (o_any _) => k -; step as ⟨q0, h0⟩; step as ⟨a, i, e0⟩; step as ⟨b, d, e1⟩; step as ⟨y, hy⟩; ob (o_add _ _) => u hu; ob (o_assert _) => _ rfl
    refine ospec_mono (less_spec h.q h.short h.q.le) fun r ⟨hr, _⟩ => ?_
    have : k.val * n = k.val * q0.val + 2 ^ 64 * (k.val * q1.val) := by rw [h0, h1, mul_left_comm, ← mul_add, Nat.mod_add_div, h.q]
    have exact : above.val + 2 ^ 128 * top.val = (core.num.U128.wrapping_sub above y).val + k.val * n := by
      have := lt128 above; have := lt128 y
      rw [ws, hu, UScalar.cast_fromBool_val_eq]; by_cases c : above.val < y.val <;> simp only [UScalar.lt_equiv, c, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega
    rw [hr, exact, h.q, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, sub_zero]
  ob (finish_spec h _) => y hy
  refine ospec_mono (onto_spec h _ _) fun r hr => ?_
  rw [hr, hy, sum, hx, Nat.cast_add low.val, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (-((above.val + 2 ^ 128 * top.val : ℕ) : ZMod n)) * unit n * h.cancel
end FV.Residue
