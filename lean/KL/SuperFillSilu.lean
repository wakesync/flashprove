-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperFillSilu.lean: a silu's planes can always be filled. -/
import KL.SuperSilu
import KL.SuperFill
namespace KL.Super.Silu
open Finset Function Spec
open Nemotron hiding Cut Row none_of
variable {W : World} {e : Env} {t : Cell} {b : ℕ → ℤ} {f k n : ℕ} {A : ℤ} {a q : Ex} {l : List (ℕ × ℤ)} {S : Silu}

/-- The planes without the sign. -/
def plan (S : Silu) (A : ℤ) (k : ℕ) : ℤ := let R := S.found A
  if k < S.total then bit (S.past A % 2 ^ (S.run R).width) k else if k - S.total + 1 = S.first R then 1
  else if S.first R ≤ k - S.total ∧ k - S.total < S.first R + (S.run R).more.length then bit (S.past A) ((S.run R).width + (k - S.total - S.first R)) else 0
def planes (S : Silu) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := singles (S.signAt 0 + 1) (fun k => if k = S.signAt 0 then (if A < 0 then 1 else 0) else if A < 0 then 1 - S.plan A k else S.plan A k) l
theorem lay_of (ho : S.sized) (ht : S.tight) (s : Spells b f (S.planes A l)) : S.Lay b f A ∧ Spells b (S.signAt f + 1) l := by
  have top := (ho.2.2.1 0 ho.1.1).1.2.2.2.2.1; have fd := found_is (A := A) ho
  have pb (k) : S.plan A k = 0 ∨ S.plan A k = 1 := by unfold plan; dsimp only; split_ifs <;> first | exact bit_bits _ _ _ (Nat.lt_succ_self _) | simp
  have sa : S.signAt f = f + S.signAt 0 := by unfold signAt; omega
  obtain ⟨p, r⟩ := singles_at s fun k _ => by have := pb k; split_ifs <;> omega
  have sg : b (S.signAt f) = if A < 0 then 1 else 0 := by rw [sa, p _ (Nat.lt_succ_self _), if_pos rfl]
  have pl (k) (hk : k < 0 + S.total + S.first S.runs.length - 1) : plain b (S.signAt f) (f + k) = S.plan A k := by rw [plain, sg, p k (Nat.lt_succ_of_lt hk), if_neg (show k ≠ S.signAt 0 from hk.ne)]; split_ifs <;> ring
  refine ⟨⟨sg, ?_, fun r hr => ?_, fun r hr i hi => ?_⟩, by rwa [sa, add_assoc]⟩
  · have w := two_pow_pos (S.run (S.found A)).width
    rw [spell_congr (b' := bit (S.past A % 2 ^ (S.run (S.found A)).width)) (first' := 0) fun k hk => by rw [pl k (by omega), plan, if_pos hk, zero_add], spell_bit]
    exact Int.emod_eq_of_lt (Int.emod_nonneg _ w.ne') ((Int.emod_lt_of_pos _ w).trans_le (two_pow_le (ho.2.2.1 _ fd.1).1.2.1))
  · have := (ho.2.2.1 _ hr).1; have := (ht.2.2.2.2.2 r (by omega) _ fd.1).1 hr
    rw [show f + S.total + S.first (r + 1) - 1 = f + (S.total + S.first (r + 1) - 1) by omega, pl _ (by omega), plan]; split_ifs <;> omega
  · have := (ho.2.2.1 _ hr).1; have := (ht.2.2.2.2.2 r hr _ fd.1).2 i hi
    rw [add_assoc, add_assoc, pl _ (by omega), plan]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases c : r = S.found A
    · subst c; rw [if_pos (by omega), if_pos rfl]; congr 2; omega
    · rw [if_neg (by omega), if_neg c]
theorem keeps (ho : S.sized) (ht : S.tight) (hA : size A < 2 ^ S.total) (h : ∀ w, Bits (t.bits W e) w) (L : S.Lay (t.bits W e) f A) (ha : a.val W e = A + 2 ^ (S.cut + S.held) * t.bits W e (S.signAt f + 1))
    (hp : t.bits W e (S.signAt f + 1) = 0 ∧ A < 2 ^ S.cut * S.most ∨ t.bits W e (S.signAt f + 1) = 1 ∧ 2 ^ S.cut * S.last.start ≤ A) : ∀ r ∈ S.rules t f a, r.val W e = 0 := by
  obtain ⟨hR, p0, p2⟩ := found_is (A := A) ho
  have m := most_is ho; have m0 := mul_nonneg (two_pow_pos S.cut).le m.2.1; have n := ht.2.2.2.2.1; have z : 0 ≤ A → size A = A := fun h => if_neg h.not_gt
  have p3 (c : S.found A < S.runs.length - 1) : size A < 2 ^ S.cut * S.last.start := (p2 c).trans_le (mono ho c (by omega))
  have p1 : S.past A < 2 ^ ((S.run (S.found A)).width + (S.run (S.found A)).more.length) := by
    by_cases c : S.found A < S.runs.length - 1; · have := p2 c; rw [ho.2.1 _ c] at this; unfold past; omega
    rw [past, show S.found A = S.runs.length - 1 by omega, show S.run _ = S.last from rfl, ht.2.2.1, ht.2.2.2.1]; simp; omega
  obtain ⟨sg, lo, mk, nb⟩ := L
  have F := val_form (S := S) (f := f) (h _) (Nat.lt_succ_self _)
  set s := t.bits W e (S.signAt f) with hs
  set τ := plain (t.bits W e) (S.signAt f) with hτ
  generalize hR' : S.found A = R at *
  have sq : (1 - 2 * s) * (1 - 2 * s) = 1 := by rw [sg]; split_ifs <;> simp
  have pl (k) : (t.plane k - S.sign t f).val W e = (1 - 2 * s) * τ k := by simp only [hτ, plain, ← mul_assoc, ← hs, sq]; simp [sign, hs]
  have lv : (S.later t f).val W e = (1 - 2 * s) * if R = 0 then 0 else 1 := by
    simp only [later, Ex.val_upTo, pl, ← mul_sum, sum_congr rfl fun r (m : r ∈ range (S.runs.length - 1)) => mk r (by have := mem_range.1 m; omega)]
    cases R with
    | zero => simp
    | succ R => simp [show R < S.runs.length - 1 by omega]
  have mv (r) (hr : r < S.runs.length) : (S.marker t f r).val W e = (1 - 2 * s) * if r = R then 1 else 0 := by
    cases r with
    | succ r => rw [marker, pl, mk r hr]
    | zero => simp only [marker, Ex.val_sub, Ex.val_mul, Ex.val_one, Ex.val_ofNat, lv, sign, Cell.val_plane, ← hs]; split_ifs <;> omega
  have pk (v vs) (hv : ∀ R, (vs R).length ≤ R.more.length) : (S.pick t f v vs).val W e = (1 - 2 * s) * (v (S.run R) + weigh τ (f + S.total + S.first R) (vs (S.run R))) := by
    simp only [pick, Ex.val_upTo, Ex.val_add, Ex.val_mul, Ex.val_num, F]
    rw [sum_eq_single_of_mem R (mem_range.2 hR) fun r m ne => by
      rw [mv r (mem_range.1 m), if_neg ne, weigh_zero fun i hi => by rw [nb r (mem_range.1 m) i (hi.trans_le (hv _)), if_neg ne]]; simp, mv R hR, if_pos rfl]; ring
  obtain ⟨⟨c0, c1, -⟩, -⟩ := ho.2.2.1 R hR
  have w := two_pow_pos (S.run R).width
  simp only [rules, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Ex.val_mul, Ex.val_sub, Ex.val_add, Ex.val_one, Ex.val_num, Ex.val_ofNat]
  have high {k} (hk : S.past A % 2 ^ (S.run R).width < 2 ^ k) (j) (hj : j ∈ range (S.total - k)) : τ (f + k + j) = 0 := by
    have := (show Bits τ _ from plain_bits (h _) (Nat.lt_succ_self _)).bit_spell (first := f) (n := S.total) (k := k + j) (by have := mem_range.1 hj; omega) (by have := le_signAt (f := f) ho; omega)
    rw [add_assoc, this, lo]; exact bit_high (Int.emod_nonneg _ w.ne') hk (by omega)
  refine ⟨⟨⟨?_, ?_, ?_, ?_, nofun⟩, fun k hk => ?_⟩, fun r hr => ?_⟩
  · have v : spell τ (f + S.total + S.first R) (S.run R).more.length = S.past A / 2 ^ (S.run R).width := by
      rw [spell_congr (b' := bit (S.past A / 2 ^ (S.run R).width)) (first' := 0) fun k hk => by rw [nb R hR k hk, if_pos rfl, zero_add, bit_div], spell_bit]
      exact Int.emod_eq_of_lt (Int.ediv_nonneg p0 w.le) (Int.ediv_lt_of_lt_mul w (by rwa [mul_comm, ← pow_add]))
    have sv : (S.start t f).val W e = (1 - 2 * s) * ((S.run R).start + 2 ^ ((S.run R).width - S.cut) * spell τ (f + S.total + S.first R) (S.run R).more.length) + 2 ^ S.held * t.bits W e (S.signAt f + 1) := by
      rw [start, Ex.val_add, pk _ _ (by simp), weigh_range]; simp only [spell, mul_sum, pow_add, mul_assoc]; rfl
    have m := Int.mul_ediv_add_emod (S.past A) (2 ^ (S.run R).width)
    have pw : (2 : ℤ) ^ (S.run R).width = 2 ^ S.cut * 2 ^ ((S.run R).width - S.cut) := by rw [← pow_add, Nat.add_sub_cancel' c0]
    have pa : S.past A = size A - 2 ^ S.cut * (S.run R).start := by rw [past, hR']
    rw [sv, v, offset, F, weigh_range, add_zero, show ∑ k ∈ range S.total, _ = spell τ f S.total from rfl, lo, ha, sign, Cell.val_plane, ← hs]
    have : 2 ^ S.cut * ((S.run R).start + 2 ^ ((S.run R).width - S.cut) * (S.past A / 2 ^ (S.run R).width)) + S.past A % 2 ^ (S.run R).width = size A := by rw [mul_add, ← mul_assoc, ← pw]; linarith
    have u : (1 - 2 * s) * size A - s - A = 0 := by rw [sg, size]; split_ifs <;> ring
    linear_combination (1 - 2 * s) * this + u
  · rw [lv, sign, Cell.val_plane, ← hs, sg]; split_ifs <;> simp
  · rcases hp with p | p <;> simp only [level, sign, Cell.val_plane, p.1, zero_mul, ← hs]
    have k := mk (S.runs.length - 2) (by omega)
    rw [show S.runs.length - 2 + 1 = S.runs.length - 1 by omega, show _ - 1 = S.signAt f - 1 by unfold signAt; omega, hτ, plain, ← hs, show s = 0 by omega, if_pos (by omega)] at k; omega
  · simp only [level, sign, Cell.val_plane, ← hs, val_ones, mul_eq_zero]
    by_cases c : s = 0 ∧ t.bits W e (S.signAt f + 1) = 0; swap; · omega
    refine .inr (sum_eq_zero fun j hj => ?_)
    have := high (k := S.cut + S.held) (if c : R < S.runs.length - 1 then (Int.emod_lt_of_pos _ w).trans_le (two_pow_le (n.2.2 R c)) else by
      have := Int.emod_def (S.past A) (2 ^ (S.run R).width); have := mul_nonneg w.le (Int.ediv_nonneg p0 w.le)
      have : S.past A = size A - 2 ^ S.cut * S.last.start := by rw [past, hR', show R = S.runs.length - 1 by omega]; rfl
      omega) j hj
    simpa [hτ, plain, ← hs, c.1] using this
  · rw [pk _ _ (by simp), F, weigh_ones]; split_ifs with c; swap; · simp [weigh]
    rw [sum_eq_zero (high (c ▸ Int.emod_lt_of_pos _ w))]; simp
  · rw [mv r hr.1, F, sign, Cell.val_plane, ← hs]; split_ifs with c; · simp
    rw [weigh_zero fun i hi => by rw [nb r hr.1 i (by simpa using hi), if_neg c]]; simp
def fields (S : Silu) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := S.planes (S.inner A) ((1, if 2 ^ S.cut * S.most ≤ A then 1 else 0) :: remainder S.shift (S.full A) :: l)
theorem all_of (ho : S.ok) (hA : -2 ^ S.total ≤ A ∧ A < 2 ^ S.total) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f (S.fields A l)) (ha : a.val W e = A) (hq : q.val W e = S.value A) :
    (∀ r ∈ S.all t f a q, r.val W e = 0) ∧ Spells (t.bits W e) (S.signAt f + 2 + S.shift) l := by
  obtain ⟨L, p, r⟩ := lay_of ho.1 ho.2 s
  replace p := spell_one.symm.trans (p (by dsimp only; omega) (by dsimp only; omega))
  have m := most_is ho.1; have := mul_nonneg (two_pow_pos S.cut).le m.2.1; have := two_pow_pos (S.cut + S.held)
  have z := keeps (a := a) ho.1 ho.2 (by unfold size inner; omega) h L (by rw [p, ha, inner]; dsimp only; split_ifs <;> ring) (by rw [p, inner]; dsimp only; omega)
  obtain ⟨A', l, u, -, -, v⟩ := lay ho (h _) (dvd_of z) (Nat.lt_succ_self _)
  have := two_pow_le ho.1.1.2.2.1
  obtain rfl := eq_of_near (ha ▸ u) (by omega) (abs_le.2 (by omega))
  exact ⟨List.forall_mem_cons.2 ⟨shifted_of r.1 v (hq.trans (value_is ho _).1), z⟩, r.2⟩
end KL.Super.Silu
