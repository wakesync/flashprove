-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperCut.lean: a cut's rules force its step and its row. -/
import KL.SuperKit
namespace KL.Super
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries
variable {W W' : World} {B : Batch} {a s n : ℕ} {e : Env} {t r : Cell} {u : Ex} {C : Cut} {S : Site}

def Cut.ok (C : Cut) : Prop := C.top ≤ 45 ∧ C.cap ≤ 30 ∧ C.shift ≤ 45 ∧ C.room ≤ 100 ∧ 0 < C.grain * C.width ∧ C.width ≤ 2 ^ 13 ∧
  (C.grain * C.width : ℤ) * ((2 ^ (C.cap + 1) + 2 ^ C.top) * (2 ^ (C.cap + 1) + 2 ^ C.top)) ≤ 2 ^ 124 ∧ C.grain * C.width ≤ 2 ^ 58
instance : Decidable C.ok := by unfold Cut.ok; infer_instance
theorem Cut.root_forces (ho : C.ok) {x d} (h : (C.root t u).At W e) (hu : u.val W e = x) (h0 : 0 ≤ x) (h1 : x ≤ 9 * 2 ^ 124) (hd : d = Int.sqrt (x / (C.grain * C.width)) + 1) :
    ((C.full t).val W e = d ∧ |d| ≤ 2 ^ 46) ∧ spell (t.bits W e) 0 (C.cap + 1) = min d (2 ^ (C.cap + 1) - 1) ∧ |min d (2 ^ (C.cap + 1) - 1)| ≤ 2 ^ (C.cap + 1) ∧ t.bits W e C.cap = if d < 2 ^ C.cap then 0 else 1 := by
  obtain ⟨c0, c1, -, c2, c3, -, c4, c6⟩ := ho
  obtain ⟨b, z⟩ := padded_at h
  simp only [List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Ex.val_ofNat, Cell.val_number, val_ones, hu] at z
  obtain ⟨q1, q2, q3, -⟩ := z
  have u1 := spell_le b (C.cap + 1 + C.top) C.room 100; have u2 := spell_le b (C.cap + 1 + C.top + C.room) C.room 100
  have s1 := b.spell 0 (C.cap + 1); have s2 := b.spell (C.cap + 1) C.top; have s3 := b.spell 0 C.cap; have s4 := spell_succ (b := t.bits W e) (first := 0) C.cap
  have s5 := b C.cap (by omega); have p1 := two_pow_le c0; have p2 := two_pow_le c1
  have v : (C.full t).val W e = spell (t.bits W e) 0 (C.cap + 1) + spell (t.bits W e) (C.cap + 1) C.top := by simp [Cut.full]
  have o1 := (shiftBits b (f := C.cap + 1) (n := C.top)).sum; have o2 := (shiftBits b (f := 0) (n := C.cap + 1)).sum
  have k := (never (A := 64) (B := 64) q3 (abs_le.2 (by omega)) (abs_le.2 (by omega))).imp (spell_of_none b · (by omega)) fun k => spell_of_all (f := 0) (n := C.cap + 1) b (by omega) (by omega)
  generalize (C.full t).val W e = y at *
  rw [pow_succ, zero_add] at *
  have g : (0 : ℤ) < C.grain * C.width := by exact_mod_cast c3
  have g' : (C.grain * C.width : ℤ) ≤ 2 ^ 58 := by exact_mod_cast c6
  have m0 := mul_nonneg g.le (mul_self_nonneg y); have m1 := (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (a := y) (by omega) (by omega)) g.le).trans c4
  have m2 := abs_le.1 (abs_mul_le (y := 2 * y - 1) (B := 2 ^ 52) (abs_le.2 ⟨by omega, g'⟩) (abs_le.2 (by omega)))
  have e1 := zero_of_small q1 (by rw [abs_lt, prime_val]; omega); have e2 := zero_of_le q2 (by omega) (by omega)
  rw [root_eq g (d := y) (by have := pos_of_mul_pos_left (show 0 < (2 * y - 1) * (C.grain * C.width : ℤ) by linarith) g.le; omega) (by linarith) (by linarith)] at hd
  subst hd; simp only [abs_le, true_and]
  rcases s5 with s5 | s5 <;> rw [s5] at s4 ⊢ <;> omega
theorem Cut.factor_forces (ho : C.ok) {d} (h : (C.factor t r).At W e) (L : (C.full r).val W e = d ∧ |d| ≤ 2 ^ 46) : (t.number 0 (C.top + 1)).val W e = 2 ^ C.top / d ∧ |2 ^ C.top / d| ≤ 2 ^ (C.top + 1) := by
  obtain ⟨b, z⟩ := padded_at h
  have c := ho.1; have := two_pow_le c; have := two_pow_pos C.top
  have f := divide_forces b z (by simp; omega) (by rw [L.1]; omega)
  rw [L.1, Ex.val_num] at f
  exact ⟨by simpa using f, f ▸ b.abs_spell 0 _⟩

def Site.ok (S : Site) : Prop := S.C.ok ∧ S.C.width = S.axis.top + 1 ∧
  (S.X.low ≤ 12 ∧ S.X.held ≤ 10 ∧ 0 < S.X.held ∧ S.X.excess ≤ 14 ∧ S.X.low + S.X.held ≤ 14 ∧ 0 ≤ S.X.middle ∧ S.X.middle ≤ 2 ^ 14 ∧ S.K.ok (S.X.low + S.X.held)) ∧ 4 ≤ S.axis.name ∧ S.axis.name < 28
instance : Decidable S.ok := by unfold Site.ok; infer_instance
theorem box_eq {X : Box} {A code top E : ℤ} (ht : top = code / 2 ^ X.low) (p : top = max 0 (min (top + E) (2 ^ X.held - 1))) (h : A + X.middle = code + 2 ^ X.low * E) : X.code A = code := by
  rw [Box.code, h, Int.add_mul_ediv_left _ _ (two_pow_pos _).ne', Int.add_mul_emod_self_left, ← ht, ← p, ht, Int.mul_ediv_add_emod]
/-- The rows of t's own request. -/
def request (B : Batch) (L : Starts) (a s : ℕ) (r : ℕ → Row) (t j : ℕ) : Row := r (B.start L a s t + j)
theorem request_self {L r} (t) : request B L a s r t (t - B.start L a s t) = r t := congrArg r (Nat.add_sub_cancel' start_le)
theorem request_between {L r t j} (h : B.start L a s t ≤ j) (h' : j ≤ t) : request B L a s r j = request B L a s r t := funext fun _ => by rw [request, start_between h h']; rfl
end KL.Super
