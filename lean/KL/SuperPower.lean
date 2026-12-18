-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperPower.lean: powers of two, roots and the shortening factors, both ways. -/
import KL.SuperFill
import KL.SuperMambaRules
namespace KL.Super
open Finset Function Spec
open Nemotron hiding Cut Row rectifier rectified none_of rectifying
variable {W : World} {e : Env} {t : Cell} {b b' : ℕ → ℤ} {w f : ℕ} {A : ℤ} {a : Ex} {l : List (ℕ × ℤ)}

theorem logStep_ok : logStep.ok := by decide +kernel
namespace Doubling
variable {D : Doubling}
def ok (D : Doubling) : Prop := D.octaves.ok ∧ D.coarse ≤ 7 ∧ D.read ≤ 6 ∧ -100 ≤ D.octaves.start 0 ∧ D.octaves.start D.octaves.last + 2 ^ D.octaves.widest ≤ 100
instance : Decidable D.ok := by unfold ok; infer_instance
theorem all_ok : decaying.ok ∧ weighing.ok ∧ gaining.ok := by decide +kernel
theorem steps_ok (ho : D.ok) : (upTo (2 ^ D.coarse)).ok := upTo_ok (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos ho.2.1)
structure Lay (D : Doubling) (b : ℕ → ℤ) (f : ℕ) (A : ℤ) : Prop where
  fine : spell b f (22 - D.coarse) = A % 2 ^ (22 - D.coarse)
  step : (upTo (2 ^ D.coarse)).Lay b (D.stepAt f) (A / 2 ^ (22 - D.coarse) % 2 ^ D.coarse)
  octave : D.octaves.Lay b (D.octaveAt f) (A / 2 ^ 22)
theorem Lay.same (L : D.Lay b f A) (L' : D.Lay b' f A) (h : Bits b w) (h' : Bits b' w) (hw : D.octaveAt f + D.octaves.widest + D.octaves.last ≤ w) :
    Same b b' f (D.octaveAt f + D.octaves.widest + D.octaves.last) := by
  unfold octaveAt at hw
  exact ((same_of h h' f _ (L'.fine.trans L.fine.symm) (by unfold stepAt at hw; omega)).trans (L.step.same L'.step h h' (by simp only [upTo]; omega)) le_rfl).trans (L.octave.same L'.octave h h' hw) le_rfl
theorem Lay.vals (L : D.Lay (t.bits W e) f A) (ho : D.ok) (h : Bits (t.bits W e) w) (hw : f + 22 ≤ w := by omega) :
    (D.argument t f).val W e = A ∧ (D.inside t f).val W e = D.within A ∧ (D.out t f).val W e = D.value A ∧ (D.octave t f).val W e = A / 2 ^ 22 := by
  obtain ⟨-, c0, c1, -⟩ := ho
  have g := (spell_cut h f (22 - D.coarse) (22 - D.coarse - D.read)).1
  rw [show f + (22 - D.coarse - D.read) = D.stepAt f - D.read by unfold stepAt; omega, show 22 - D.coarse - (22 - D.coarse - D.read) = D.read by omega, L.fine] at g
  have v : (D.inside t f).val W e = D.within A := by simp only [inside, within, Ex.val_add, L.step.pick, (upTo_is (Nat.two_pow_pos _) L.step).2.2, Cell.val_number, g]
  have x := Int.mul_ediv_add_emod A (2 ^ (22 - D.coarse)); have y := Int.mul_ediv_add_emod (A / 2 ^ (22 - D.coarse)) (2 ^ D.coarse)
  have p : (2 : ℤ) ^ (22 - D.coarse) * 2 ^ D.coarse = 2 ^ 22 := by rw [← pow_add]; congr 1; omega
  rw [Int.ediv_ediv_of_nonneg (two_pow_pos _).le, p] at y
  refine ⟨?_, v, by rw [out, byOctave, Ex.val_mul, v, L.octave.pick, value], L.octave.value⟩
  simp only [argument, Doubling.octave, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, L.fine, L.step.value, L.octave.value]
  linear_combination x + 2 ^ (22 - D.coarse) * y - A / 2 ^ 22 * p
theorem lay (ho : D.ok) (h : Bits (t.bits W e) w) (z : ∀ r ∈ D.rules t f a, prime ∣ r.val W e) (hw : f + 22 ≤ w ∧ D.octaveAt f + D.octaves.widest + D.octaves.last ≤ w) :
    ∃ A, |A| ≤ 2 ^ 29 ∧ prime ∣ A - a.val W e ∧ D.Lay (t.bits W e) f A := by
  obtain ⟨o, c0, c1, c2, c3⟩ := id ho
  simp only [rules, List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨E, p⟩ := Pieces.lay (steps_ok ho) h z.2.1 (by simp only [upTo, octaveAt] at *; omega)
  obtain ⟨O, q⟩ := Pieces.lay o h z.2.2 hw.2
  have u := upTo_is (Nat.two_pow_pos _) p; have r := h.spell f (22 - D.coarse); have s := q.range o
  push_cast at u
  have v := floor_eq (q := E + 2 ^ D.coarse * O) rfl r.1 r.2; have y := floor_eq (q := O) rfl u.1 u.2.1
  have x : (spell (t.bits W e) f (22 - D.coarse) + 2 ^ (22 - D.coarse) * (E + 2 ^ D.coarse * O)) / 2 ^ 22 = O := by
    rw [show (2 : ℤ) ^ 22 = 2 ^ (22 - D.coarse) * 2 ^ D.coarse by rw [← pow_add]; congr 1; omega, ← Int.ediv_ediv_of_nonneg (two_pow_pos _).le, v.1, y.1]
  generalize spell (t.bits W e) f (22 - D.coarse) + 2 ^ (22 - D.coarse) * (E + 2 ^ D.coarse * O) = A at *
  have L : D.Lay (t.bits W e) f A := ⟨v.2.symm, by rwa [v.1, y.2], by rwa [x]⟩
  exact ⟨A, abs_le.2 (by omega), by simpa [(L.vals ho h).1] using z.1, L⟩
def fields (D : Doubling) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  (22 - D.coarse, A % 2 ^ (22 - D.coarse)) :: (upTo (2 ^ D.coarse)).fields (A / 2 ^ (22 - D.coarse) % 2 ^ D.coarse) (D.octaves.fields (A / 2 ^ 22) l)
theorem fill (ho : D.ok) (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f (D.fields A l)) (ha : a.val W e = A)
    (hA : D.octaves.start 0 ≤ A / 2 ^ 22 ∧ A / 2 ^ 22 < D.octaves.start D.octaves.last + 2 ^ D.octaves.width D.octaves.last) :
    (∀ r ∈ D.rules t f a, r.val W e = 0) ∧ D.Lay (t.bits W e) f A ∧ Spells (t.bits W e) (D.octaveAt f + D.octaves.widest + D.octaves.last) l := by
  obtain ⟨u, r⟩ := upTo_of (Nat.two_pow_pos _) (Nat.pow_le_pow_right two_pos ho.2.1) h s.2 ⟨Int.emod_nonneg _ (two_pow_pos _).ne', by push_cast; exact Int.emod_lt_of_pos _ (two_pow_pos _)⟩
  have L : D.Lay (t.bits W e) f A := ⟨s.1 (Int.emod_nonneg _ (two_pow_pos _).ne') (Int.emod_lt_of_pos _ (two_pow_pos _)), u, Pieces.lay_of ho.1 h r hA.1 hA.2⟩
  exact ⟨List.forall_mem_cons.2 ⟨by rw [Ex.val_sub, (L.vals ho (h _) le_rfl).1, ha, sub_self], List.forall_mem_append.2 ⟨u.keeps (steps_ok ho) h, L.octave.keeps ho.1 h⟩⟩, L, r.2.2⟩
theorem within_le (D : Doubling) (a lo hi : ℤ) (hs : D.coarse + D.read ≤ 22 ∧ ∀ k < 2 ^ D.coarse, lo ≤ D.steps.getD k 0 ∧ D.steps.getD k 0 + 2 ^ D.read ≤ hi + 1 := by decide +kernel) : lo ≤ D.within a ∧ D.within a ≤ hi := by
  have p := two_pow_pos (22 - D.coarse); have q := two_pow_pos (22 - D.coarse - D.read); have c := two_pow_pos D.coarse
  have k := hs.2 (a / 2 ^ (22 - D.coarse) % 2 ^ D.coarse).toNat (by have := Int.emod_lt_of_pos (a / 2 ^ (22 - D.coarse)) c; have := Int.emod_nonneg (a / 2 ^ (22 - D.coarse)) c.ne'; zify; omega)
  have r0 := Int.ediv_nonneg (Int.emod_nonneg a p.ne') q.le
  have r1 : a % 2 ^ (22 - D.coarse) / 2 ^ (22 - D.coarse - D.read) < 2 ^ D.read := Int.ediv_lt_of_lt_mul q (by rw [← pow_add, show D.read + _ = 22 - D.coarse by omega]; exact Int.emod_lt_of_pos a p)
  unfold within; omega
theorem value_le (D : Doubling) (a S : ℤ) (k : ℕ) (h : 0 ≤ D.within a ∧ D.within a ≤ S) (hk : ∀ j ≤ D.octaves.last, k < j → a / 2 ^ 22 < D.octaves.start j) : 0 ≤ D.value a ∧ D.value a ≤ 2 ^ k / 2 * S := by
  refine ⟨mul_nonneg (by positivity) h.1, mul_le_mul (Int.ediv_le_ediv two_pos (two_pow_le (not_lt.1 fun c => ?_))) h.2 h.1 (by positivity)⟩
  exact absurd (Nat.findGreatest_of_ne_zero (P := (D.octaves.start · ≤ a / 2 ^ 22)) rfl (Nat.ne_zero_of_lt c)) (not_le.2 (hk _ (Nat.findGreatest_le _) c))
end Doubling
theorem decaying_le (a : ℤ) : 0 ≤ decaying.value a ∧ decaying.value a ≤ 2 ^ 22 * 1020 := decaying.value_le a _ 23 (decaying.within_le a 0 _) fun _ h c => absurd h c.not_ge
theorem weighing_le (a : ℤ) : 0 ≤ weighing.value a ∧ weighing.value a ≤ 2 ^ 23 * 4089 ∧ (a / 2 ^ 22 < 10 → weighing.value a ≤ 2 ^ 15 * 4089) :=
  have p := weighing.value_le a _ 24 (weighing.within_le a 0 4089) fun _ h c => absurd h c.not_ge
  ⟨p.1, p.2, fun l => (weighing.value_le a _ 16 (weighing.within_le a 0 4089) fun j h c => l.trans_le ((show ∀ j ≤ 24, 16 < j → 10 ≤ weighing.octaves.start j by decide +kernel) j h c)).2⟩
theorem gaining_le (a : ℤ) : 0 ≤ gaining.value a ∧ gaining.value a ≤ 2 ^ 29 * 8185 := gaining.value_le a _ 30 (gaining.within_le a 0 _) fun _ h c => absurd h c.not_ge
/-- From the floor on, the skip over the gain is a quotient by the gain's second factor, and fits its planes. -/
theorem skip_is {a floor skip : ℤ} (h : 0 ≤ floor ∧ floor ≤ 9 ∧ floor ≤ a / 2 ^ 22) (hs : |skip| ≤ 32735 * 2 ^ floor.toNat) :
    let n := skip * 2 ^ (41 - (gaining.octaves.piece (a / 2 ^ 22) - 1)); 2 ^ 41 * skip / gaining.value a = n / gaining.within a ∧ |n| ≤ 2 ^ 41 * 32735 := by
  have p : floor.toNat + 1 ≤ gaining.octaves.piece (a / 2 ^ 22) := Nat.le_findGreatest (show _ ≤ 30 by omega) (by
    have := (show ∀ j ≤ 9, gaining.octaves.start (j + 1) = j by decide +kernel) floor.toNat (by omega); omega)
  have q : gaining.octaves.piece (a / 2 ^ 22) ≤ 30 := Nat.findGreatest_le _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt p)
  simp only [Doubling.value, hk, Nat.add_sub_cancel, pow_succ _ k, Int.mul_ediv_cancel _ two_ne_zero] at p q ⊢
  have u (j) (hj : j ≤ 41) : (2 : ℤ) ^ j * 2 ^ (41 - j) = 2 ^ 41 := by rw [← pow_add]; congr 1; omega
  refine ⟨by rw [← Int.mul_ediv_mul_of_pos _ (gaining.within a) (two_pow_pos k), mul_left_comm, u k (by omega), mul_comm skip],
    (abs_mul_le hs ((abs_of_pos (two_pow_pos _)).trans_le (two_pow_le (show _ ≤ 41 - floor.toNat by omega)))).trans_eq (by rw [mul_assoc, u _ (by omega)]; norm_num)⟩

theorem root_is (cut) (h : 0 ≤ A) : 0 < root cut A ∧ 4 ^ cut * ((root cut A - 1) * (root cut A - 1)) ≤ A ∧ A < 4 ^ cut * (root cut A * root cut A) := by
  have p : (0 : ℤ) < 4 ^ cut := by positivity
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.ediv_nonneg h p.le)
  have u := Nat.sqrt_le n; have v := Nat.lt_succ_sqrt n
  rw [root, hn, Int.sqrt_natCast, add_sub_cancel_right, mul_comm, mul_comm (4 ^ cut), ← Int.le_ediv_iff_mul_le p, ← Int.ediv_lt_iff_lt_mul p, hn]
  exact ⟨by positivity, by exact_mod_cast u, by exact_mod_cast v⟩
def rooting (bits cut : ℕ) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := let r := root cut A - 1; let more := A - 4 ^ cut * (r * r)
  (bits, r) :: (2 * cut + bits + 1, more) :: (bits + 1, 2 * r - more / 4 ^ cut) :: l
theorem root_lay {bits cut} (h : Bits (t.bits W e) w) (z : ∀ r ∈ rootRules t bits cut a, prime ∣ r.val W e) (hc : bits = 52 ∧ cut = 6 ∧ 170 ≤ w ∨ bits = 63 ∧ cut = 0 ∧ 191 ≤ w) :
    ∃ A, (0 ≤ A ∧ A ≤ 2 ^ 126) ∧ prime ∣ A - a.val W e ∧ let r := root cut A - 1; let more := A - 4 ^ cut * (r * r)
      spell (t.bits W e) 0 bits = r ∧ spell (t.bits W e) bits (2 * cut + bits + 1) = more ∧ spell (t.bits W e) (2 * bits + 2 * cut + 1) (bits + 1) = 2 * r - more / 4 ^ cut := by
  simp only [rootRules, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number] at z
  have p := h.spell 0 bits; have q := h.spell bits (2 * cut + bits + 1); have r := h.spell (2 * bits + 2 * cut + 1) (bits + 1); have c := (spell_cut h bits (2 * cut + bits + 1) (2 * cut)).1
  rw [show 2 * cut + bits + 1 - 2 * cut = bits + 1 by omega] at c
  have z1 := z.1; have z2 := z.2.1; rw [← c] at z2
  generalize spell (t.bits W e) 0 bits = x at *; generalize spell (t.bits W e) bits _ = y at *; generalize spell (t.bits W e) (2 * bits + 2 * cut + 1) _ = u at *
  have m := mul_self_le_mul_self p.1 (Int.le_sub_one_of_lt p.2); have := mul_self_nonneg x
  have k : (y / 4 ^ cut + u = 2 * x ∧ 0 ≤ y / 4 ^ cut) ∧ 0 ≤ 4 ^ cut * (x * x) + y ∧ 4 ^ cut * (x * x) + y ≤ 2 ^ 126 := by
    rcases hc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num at p q r z2 m ⊢ <;> have := zero_of_le z2 (by omega) (by omega) <;> omega
  have s : root cut (4 ^ cut * (x * x) + y) - 1 = x := by
    rw [root, add_sub_cancel_right]; exact sqrt_eq (s := y / 4 ^ cut) (by rw [add_comm, Int.add_mul_ediv_left _ _ (by positivity), add_comm]) p.1 k.1.2 (by omega)
  exact ⟨_, k.2, z1, by simp only [s, add_sub_cancel_left, true_and]; omega⟩
theorem root_of {bits cut} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) 0 (rooting bits cut A l)) (ha : a.val W e = A) (h0 : 0 ≤ A) (h1 : root cut A ≤ 2 ^ bits)
    (hc : bits = 52 ∧ cut = 6 ∨ bits = 63 ∧ cut = 0) : (∀ r ∈ rootRules t bits cut a, r.val W e = 0) ∧ spell (t.bits W e) 0 bits + 1 = root cut A ∧ Spells (t.bits W e) (3 * bits + 2 * cut + 2) l := by
  obtain ⟨s1, s2, s3, s4⟩ := s
  have p := root_is cut h0; have c := (spell_cut (h _) bits (2 * cut + bits + 1) (2 * cut) (by omega) le_rfl).1
  rw [show root cut A * root cut A = (root cut A - 1) * (root cut A - 1) + 2 * root cut A - 1 by ring] at p
  simp only [rootRules, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, ha]
  rw [show spell _ 0 bits = _ from s1 (by omega) (by dsimp only; omega)]
  dsimp only at s2 s3 ⊢
  generalize (root cut A - 1) * (root cut A - 1) = y at *
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, by ring, s4⟩ <;> norm_num at p c h1 s2 s3 ⊢ <;> omega

theorem Shorter.facts : ∀ k ≤ 47, (0 ≤ floor k ∧ floor k ≤ floor (k + 1) ∧ floor (k + 1) < 2 ^ 50 ∧ ∀ j ≤ 47, k < j → floor (k + 1) ≤ floor j) ∧
    (0 ≤ exponent k ∧ exponent k ≤ 53813235 ∧ |factor k| ≤ 2 ^ 16) ∧ floor (k + 1) * factor k ^ 2 ≤ (2 ^ 15 * 8160) ^ 2 := by decide +kernel
theorem Shorter.choice_le (A) : choice A ≤ 47 := Nat.findGreatest_le _
theorem Shorter.choice_is (h : 0 ≤ A) (h' : A < floor 48) : floor (choice A) ≤ A ∧ A < floor (choice A + 1) :=
  ⟨Nat.findGreatest_spec (P := (floor · ≤ A)) (Nat.zero_le _) h, by
    rcases (choice_le A).lt_or_eq with c | c; exacts [not_le.1 (Nat.findGreatest_is_greatest (P := (floor · ≤ A)) (Nat.lt_succ_self _) c), by rwa [c]]⟩
end KL.Super
