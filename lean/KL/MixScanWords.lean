-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanWords.lean: what the tables steps and state spell, that they can be laid, and the walk on integers. -/
import KL.MixScanCurve
namespace KL.Bf16.Mix.Scan
open Finset Spec Lin Nemotron
variable {b : ℕ → ℤ} {w p e n : ℕ} {r A : ℤ} {t : ℚ}

theorem curves_ok : (soft.ok 342 ∧ up.ok 342 ∧ down.ok 342 ∧ fade.ok 261 ∧ ask.ok 261) ∧ (∀ x ∈ stepRules, x.small 342) ∧ ∀ x ∈ stateRules, x.small 261 := by decide +kernel
theorem curves_keep : (∀ p ≤ 30, ∀ e ≤ 12, suits p e → Laid.keeps stepping p ((-40 - e) * 2 ^ 20) ((15 - e) * 2 ^ 20)) ∧ (∀ p < 8, Laid.keeps decaying p 0 (2 ^ 19)) ∧
    ∀ p < 16, Laid.keeps rising p 0 (2 ^ 14) ∧ Laid.keeps falling p 0 (2 ^ 14) ∧ Laid.keeps asking p 0 (2 ^ 12) := by decide +kernel
attribute [local irreducible] Laid.keeps Curve.run Laid.ok Turn.field Turn.next pack
theorem at_le (a : ℤ) : (0 ≤ decaying.at a ∧ decaying.at a ≤ 2 ^ 19) ∧ (0 ≤ rising.at a ∧ rising.at a ≤ 2 ^ 14) ∧ (0 ≤ falling.at a ∧ falling.at a ≤ 2 ^ 14) ∧ 0 ≤ asking.at a ∧ asking.at a ≤ 2 ^ 12 :=
  have ⟨⟨_, u, d, f, k⟩, _⟩ := curves_ok; have q := curves_keep.2.2 (Int.toNat (a % 2 ^ 20 / 2 ^ 16)) (by omega); have r : 0 ≤ a % 2 ^ 16 ∧ a % 2 ^ 16 < 2 ^ 16 := by omega
  ⟨Laid.run_le f (curves_keep.2.1 (Int.toNat (a % 2 ^ 20 / 2 ^ 17)) (by omega)) (show 0 ≤ a % 2 ^ 17 ∧ a % 2 ^ 17 < 2 ^ 17 by omega), Laid.run_le u q.1 r, Laid.run_le d q.2.1 r, Laid.run_le k q.2.2 r⟩
theorem fading_le (a) : 0 ≤ fading a ∧ fading a ≤ 2 ^ 53 := by
  have := (at_le a).1; unfold fading; split_ifs; · omega
  · omega
  exact ⟨mul_nonneg this.1 (two_pow_pos _).le, (mul_le_mul this.2 (two_pow_le (show _ ≤ 34 by omega)) (two_pow_pos _).le (by omega)).trans_eq (by norm_num)⟩
theorem Lies.softly (h : Lies t p e r) : softly t = stepping.run p r + 2 ^ 20 * e ∧ -40 * 2 ^ 20 ≤ softly t ∧ softly t ≤ 15 * 2 ^ 20 := by
  have := Laid.run_le curves_ok.1.1 (curves_keep.1 p h.1.1 e h.1.2.1 h.1.2.2.1) h.1.2.2.2.1
  simp only [Scan.softly, h.located, soft, true_and] at *; omega
theorem steps_read (h : Bits b 342) (z : ∀ x ∈ stepRules, x.val b = 0) : ∃ p e, (State b 0 30 p ∧ State b 30 12 e) ∧ let r := spell b 42 22; let A := raised.val b
    (p ≤ 30 ∧ e ≤ 12 ∧ suits p e ∧ (0 ≤ r ∧ r < 2 ^ 22) ∧ (p = 0 ∨ p = 30 → r = 0)) ∧ logged.val b = stepping.run p r + 2 ^ 20 * e ∧ (-40 * 2 ^ 20 ≤ A ∧ A < 23 * 2 ^ 20) ∧
      up.out.val b = rising.at A ∧ down.out.val b = falling.at A ∧ (pick 183 62 (2 ^ ·)).val b = 2 ^ (A / 2 ^ 20 + 40).toNat := by
  simp only [stepRules, List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨⟨z1, z2, z3, z4, z5, z6, -⟩, z7, z8, z9⟩ := z
  obtain ⟨p, P⟩ := hot_state h (by omega) z1; obtain ⟨e, E⟩ := hot_state h (by omega) z2; obtain ⟨o, O⟩ := hot_state h (by omega) z5; obtain ⟨k, Q⟩ := hot_state h (by omega) z6
  obtain ⟨⟨a, c, d, -⟩, -⟩ := curves_ok
  have v : raised.val b = 2 ^ 20 * (o - 40) + 2 ^ 16 * k + spell b 260 16 := (Laid.spelled_val (c := up) Q rfl _).trans (by rw [O.pick]; rfl)
  have := h.spell 260 16; have := O.1; have := Q.1; have := E.1
  have u : (raised.val b % 2 ^ 20 / 2 ^ 16).toNat = k ∧ raised.val b % 2 ^ 16 = spell b 260 16 := by omega
  refine ⟨p, e, ⟨P, E⟩, ⟨P.1, E.1, ?_, h.spell _ _, fun c => ?_⟩, by rw [logged, val_add, val_mul, State.state E, Laid.out_val (c := soft) h P rfl a z7]; rfl, by omega,
    (Laid.out_val (c := up) h Q rfl c z8).trans (congrArg₂ _ u.1.symm u.2.symm), (Laid.out_val (c := down) h Q rfl d z9).trans (congrArg₂ _ u.1.symm u.2.symm), by rw [O.pick]; congr 1; omega⟩
  · simp only [Never.val, List.map_map, Function.comp_def, State.among E, State.among P, sum_map_range, ite_mul, one_mul, zero_mul, decide_eq_true_eq, sum_ite_eq] at z3; simpa [show e < 13 by omega] using z3
  simpa [State.among P, c] using z4
theorem steps_lay (k : p ≤ 30 ∧ e ≤ 12 ∧ suits p e ∧ (0 ≤ r ∧ r < 2 ^ 22) ∧ (p = 0 ∨ p = 30 → r = 0)) (hA : -40 * 2 ^ 20 ≤ A ∧ A < 23 * 2 ^ 20) {d} (hd : AllBits d) :
    ∃ b, (AllBits b ∧ ∀ j < 141, b (342 + j) = d j) ∧ (∀ x ∈ stepRules, x.val b = 0) ∧ (State b 0 30 p ∧ State b 30 12 e) ∧ spell b 42 22 = r ∧ raised.val b = A := by
  obtain ⟨o, ho⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ A / 2 ^ 20 + 40 by omega); obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ A % 2 ^ 20 / 2 ^ 16 by omega)
  let F (c : Curve) p r := Laid.fields c p r c.turns (c.first.getD p 0)
  generalize hb : pack ((30, hotWord p) :: (12, hotWord e) :: (22, r) :: F stepping p r ((62, hotWord o) :: (15, hotWord q) :: (16, A % 2 ^ 16) :: F rising q (A % 2 ^ 16) (F falling q (A % 2 ^ 16) [(141, spell d 0 141)]))) = b
  have a : AllBits b := fun _ _ _ => hb ▸ pack_bit ..
  obtain ⟨s1, s2, s3, s4⟩ := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
  obtain ⟨s5, s6, s7, s8⟩ := Laid.spells_after s4
  have P : State b 0 30 p := state_of a k.1 s1; have E : State b 30 12 e := state_of a k.2.1 s2; have O : State b 183 62 o := state_of a (by omega) s5; have Q : State b 245 15 q := state_of a (by omega) s6
  replace s3 : spell b 42 22 = r := s3 k.2.2.2.1.1 k.2.2.2.1.2
  replace s7 : spell b 260 16 = A % 2 ^ 16 := s7 (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨⟨c1, c2, c3, -⟩, -⟩ := curves_ok; have g := curves_keep.2.2 q (by omega)
  have l : spell b 342 141 = spell d 0 141 := have y := (hd 141).spell 0 141; (Laid.spells_after (Laid.spells_after s8)).1 y.1 y.2
  refine ⟨b, ⟨a, fun j m => by rw [(a _).bit_spell m le_rfl, l, ← (hd _).bit_spell m le_rfl, zero_add]⟩, ?_, ⟨P, E⟩, s3, (Laid.spelled_val (c := up) Q s7 _).trans (by rw [O.pick]; show 2 ^ 20 * _ + 2 ^ 16 * _ + _ = _; omega)⟩
  simp only [stepRules, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨⟨State.hot P, State.hot E, ?_, ?_, State.hot O, State.hot Q, nofun⟩, Laid.rules_of (c := soft) (a _) P s3 c1 (curves_keep.1 p k.1 e k.2.1 k.2.2.1) s4, Laid.rules_of (c := up) (a _) Q s7 c2 g.1 s8,
    Laid.rules_of (c := down) (a _) Q s7 c3 g.2.1 (Laid.spells_after s8)⟩
  · simp only [Never.val, List.map_map, Function.comp_def, State.among E, State.among P, sum_map_range, ite_mul, one_mul, zero_mul, decide_eq_true_eq, sum_ite_eq]; simp [k.2.2.1]
  simpa [State.among P, s3, imp_iff_not_or] using k.2.2.2.2
theorem state_read (h : Bits b 261) (z : ∀ x ∈ stateRules, x.val b = 0) : let D := deep.val b
    decay.val b = fading (summed.val b) ∧ (0 ≤ fine.val b ∧ fine.val b < 2 ^ 51 ∧ fine.val b / 2 ^ 28 = D) ∧ spell b 237 20 = asking.at D * 2 ^ (7 - (D / 2 ^ 20).toNat) ∧ ∃ J, State b 257 4 J := by
  simp only [stateRules, List.forall_mem_append, List.forall_mem_cons] at z
  obtain ⟨⟨z1, z2, z3, z4, z5, z6, z7, -⟩, z8, z9⟩ := z
  obtain ⟨j, J⟩ := hot_state h (by omega) z1; obtain ⟨p, P⟩ := hot_state h (by omega) z3; obtain ⟨o, O⟩ := hot_state h (by omega) z4; obtain ⟨q, Q⟩ := hot_state h (by omega) z5
  obtain ⟨⟨-, -, -, a, c⟩, -⟩ := curves_ok
  have v : summed.val b = 2 ^ 20 * (j - 31 - spell b 36 8 + spell b 44 8) + 2 ^ 17 * p + spell b 59 17 := (Laid.spelled_val (c := fade) P rfl _).trans (by simp [J.pick]; rfl)
  have d : deep.val b = 2 ^ 20 * o + 2 ^ 16 * q + spell b 169 16 := (Laid.spelled_val (c := ask) Q rfl _).trans (by rw [State.state O]; rfl)
  have top : b 35 = if 36 = j then 1 else 0 := J.2 35 (by omega)
  have := h.spell 36 8; have := h.spell 44 8; have := h.spell 59 17; have := h.spell 169 16; have := h.spell 141 28; have := J.1; have := P.1; have := O.1; have := Q.1
  have u : (summed.val b % 2 ^ 20 / 2 ^ 17).toNat = p ∧ summed.val b % 2 ^ 17 = spell b 59 17 := by omega
  have u' : (deep.val b % 2 ^ 20 / 2 ^ 16).toNat = q ∧ deep.val b % 2 ^ 16 = spell b 169 16 ∧ (deep.val b / 2 ^ 20).toNat = o := by omega
  have x : fade.out.val b = decaying.at (summed.val b) := (Laid.out_val (c := fade) h P rfl a z8).trans (congrArg₂ _ u.1.symm u.2.symm)
  have y : ask.out.val b = asking.at (deep.val b) := (Laid.out_val (c := ask) h Q rfl c z9).trans (congrArg₂ _ u'.1.symm u'.2.1.symm)
  simp [Never.val, State.among J, top, O.pick, y] at z2 z7
  refine ⟨?_, by simp only [fine, val_add, val_mul, val_number]; omega, by rw [u'.2.2]; linarith, hot_state h (by omega) z6⟩
  simp only [decay, Never.val, List.map, List.sum_cons, List.sum_nil, x, J.pick, val_mul, val_plane, top, Lin.val_one, fading]
  split_ifs at z2 ⊢ <;> first | omega | (rw [show Int.toNat (summed.val b / 2 ^ 20 + 30) = j - 1 by omega]; simp)
theorem state_lay {F J} {g : ℕ → ℤ} (hA : |A| ≤ 200 * 2 ^ 20) (hF : 0 ≤ F ∧ F < 2 ^ 51) (hJ : J ≤ 4) (hg : ∀ k, 0 ≤ g k ∧ g k < 2 ^ n) :
    ∃ b, AllBits b ∧ (∀ x ∈ stateRules, x.val b = 0) ∧ summed.val b = A ∧ fine.val b = F ∧ State b 257 4 J ∧ ∀ k < 3, (before n k).val b = g k := by
  rw [abs_le] at hA
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ max 0 (min 36 (A / 2 ^ 20 + 31)) by omega); obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ A % 2 ^ 20 / 2 ^ 17 by omega)
  obtain ⟨o, ho⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ F / 2 ^ 48 by omega); obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ F % 2 ^ 48 / 2 ^ 44 by omega)
  let G (c : Curve) p r := Laid.fields c p r c.turns (c.first.getD p 0)
  generalize hr : F / 2 ^ 28 % 2 ^ 16 = r
  have R : (j ≤ 36 ∧ p ≤ 7 ∧ q ≤ 15 ∧ o ≤ 7) ∧ max 0 (-31 - A / 2 ^ 20) < 2 ^ 8 ∧ max 0 (A / 2 ^ 20 - 5) < 2 ^ 8 ∧ (0 ≤ A % 2 ^ 17 ∧ A % 2 ^ 17 < 2 ^ 17) ∧ (0 ≤ F % 2 ^ 28 ∧ F % 2 ^ 28 < 2 ^ 28) ∧ 0 ≤ r ∧ r < 2 ^ 16 := by omega
  obtain ⟨⟨r1, r2, r3, r4⟩, r5, r6, r7, r8, r9⟩ := R
  generalize hb : pack ((36, hotWord j) :: (8, max 0 (-31 - A / 2 ^ 20)) :: (8, max 0 (A / 2 ^ 20 - 5)) :: (7, hotWord p) :: (17, A % 2 ^ 17) :: G decaying p (A % 2 ^ 17) ((28, F % 2 ^ 28) :: (16, r) :: (15, hotWord q) :: (7, hotWord o) ::
    G asking q r [(20, asking.run q r * 2 ^ (7 - o)), (4, hotWord J), (n, g 0), (n, g 1), (n, g 2)])) = b
  have a : AllBits b := fun _ _ _ => hb ▸ pack_bit ..
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := spells_pack _ 0 fun j => (congrFun hb.symm _).trans (by rw [zero_add])
  obtain ⟨s7, s8, s9, s10, s11⟩ := Laid.spells_after s6
  obtain ⟨s12, s13, s14, s15, s16, -⟩ := Laid.spells_after s11
  obtain ⟨⟨-, -, -, c1, c2⟩, -⟩ := curves_ok; have k := (curves_keep.2.2 q (by omega)).2.2
  have I : State b 0 36 j := state_of a r1 s1; have P : State b 52 7 p := state_of a r2 s4; have Q : State b 185 15 q := state_of a r3 s9
  have O : State b 200 7 o := state_of a r4 s10; have U : State b 257 4 J := state_of a hJ s13
  replace s2 : spell b 36 8 = max 0 (-31 - A / 2 ^ 20) := s2 (le_max_left ..) r5
  replace s3 : spell b 44 8 = max 0 (A / 2 ^ 20 - 5) := s3 (le_max_left ..) r6
  replace s5 : spell b 59 17 = A % 2 ^ 17 := s5 r7.1 r7.2
  replace s7 : spell b 141 28 = F % 2 ^ 28 := s7 r8.1 r8.2
  replace s8 : spell b 169 16 = r := s8 r9.1 r9.2
  have l : 0 ≤ asking.run q r ∧ asking.run q r ≤ _ := Laid.run_le c2 k r9
  replace s12 : spell b 237 20 = asking.run q r * 2 ^ (7 - o) := s12 (mul_nonneg l.1 (two_pow_pos _).le) ((mul_le_mul l.2 (two_pow_le (Nat.sub_le ..)) (two_pow_pos _).le (by norm_num)).trans_lt (by norm_num))
  have z := Laid.rules_of (c := ask) (a _) Q s8 c2 k s11
  have z' := Laid.rules_of (c := fade) (a _) P s5 c1 (curves_keep.2.1 p (Nat.lt_succ_of_le r2)) s6
  replace s14 : spell b 261 n = g 0 := s14 (hg _).1 (hg _).2
  replace s15 : spell b (261 + n) n = g 1 := s15 (hg _).1 (hg _).2
  replace s16 : spell b (261 + n + n) n = g 2 := s16 (hg _).1 (hg _).2
  clear hb s1 s4 s6 s9 s10 s11 s13 k
  have top : b 35 = if 36 = j then 1 else 0 := I.2 35 (by omega)
  refine ⟨b, a, ?_, (Laid.spelled_val (c := fade) P s5 _).trans (by simp only [val_add, val_sub, val_number, I.pick, s2, s3]; show 2 ^ 20 * _ + 2 ^ 17 * _ + _ = _; omega),
    by rw [fine, val_add, val_mul, deep, Laid.spelled_val (c := ask) Q s8, State.state O, val_number, s7]; show _ * (_ + 2 ^ 16 * _ + _) + _ = _; omega, U, fun k m => ?_⟩
  · simp only [stateRules, List.forall_mem_append, List.forall_mem_cons]
    exact ⟨⟨State.hot I, by simp [Never.val, State.among I, top, s2, s3]; split_ifs <;> omega, State.hot P, State.hot O, State.hot Q, State.hot U,
      by simp [Never.val, O.pick, s12, show _ = asking.run q r from Laid.out_val (c := ask) (a _) Q s8 c2 z], nofun⟩, z', z⟩
  rw [before, val_number]; interval_cases k
  exacts [s14, by rwa [mul_one], by rwa [mul_two, ← add_assoc]]
theorem digits_val (f) : (digits n f).val b = (f 0).val b + (4 ^ n * (f 1).val b + 4 ^ (n * 2) * (f 2).val b) := by simp [digits, List.range_succ]
theorem moved_val {J} (h : State b 257 4 J) : let c k := if J ≤ k then (before n (k - J)).val b + 1 else 0; (moved n).val b = c 0 + (4 ^ n * c 1 + 4 ^ (n * 2) * c 2) := by
  have := h.1; simp only [moved, Never.val, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map, State.among h]
  interval_cases J <;> simp [digits, List.range_succ]

/-! ## The walk -/
variable (d : ℕ → ℤ)
def jump : ℕ → ℕ | 0 => 3 | t + 1 => (((walk d t).1 + d (t + 1)) / 2 ^ 51).toNat
/-- The tokens since the first one that is at most k jumps back. -/
def age : ℕ → ℕ → ℕ | 0, _ => 0 | t + 1, k => if jump d (t + 1) ≤ k then age t (k - jump d (t + 1)) + 1 else 0
theorem age_le : ∀ t k, age d t k ≤ t | 0, _ => le_rfl | t + 1, k => by have := age_le t (k - jump d (t + 1)); rw [age]; split <;> omega
def prior (t k : ℕ) : ℕ := if t = 0 then 0 else age d (t - 1) k
theorem age_eq (t) {k} (h : k < 3) : age d t k = if jump d t ≤ k then prior d t (k - jump d t) + 1 else 0 := by cases t; exacts [(if_neg h.not_ge).symm, rfl]
/-- The row that a mark spells. -/
def edgeAt (o t k : ℕ) : ℕ := if jump d t ≤ k then o + t - age d t k else 0
theorem walk_lt (t) : 0 ≤ (walk d t).1 ∧ (walk d t).1 < 2 ^ 51 := by cases t <;> simp only [walk] <;> omega
variable {d} (hd : ∀ t, 0 ≤ d t ∧ d t ≤ 2 ^ 53)
include hd
theorem jump_is (t) : jump d t ≤ 4 ∧ (walk d t).1 + 2 ^ 51 * jump d t = if t = 0 then 24 * 2 ^ 48 else (walk d (t - 1)).1 + d t := by
  cases t; · simp [walk, jump]
  rename_i t; have := walk_lt d t; have := hd (t + 1); simp only [walk, jump, Nat.add_sub_cancel, if_neg t.succ_ne_zero]; omega
theorem age_is : ∀ t j, j ≤ t → (walk d j).2 ≤ (walk d t).2 ∧ ∀ k, t - age d t k ≤ j ↔ (walk d t).2 - (walk d j).2 ≤ k
  | 0, j, h => by simp [Nat.le_zero.1 h]
  | t + 1, j, h => by
    rcases h.eq_or_lt with rfl | h; · simp
    have p := age_is t j (by omega); have := walk_lt d t; have := hd (t + 1)
    have q : (walk d (t + 1)).2 = (walk d t).2 + jump d (t + 1) := by simp only [walk, jump]; omega
    refine ⟨by omega, fun k => ?_⟩
    have := p.2 (k - jump d (t + 1)); rw [age]; split <;> omega
theorem window_is {t j} (h : j ≤ t) : window ((walk d t).2 - (walk d j).2) = (∑ k ∈ range 3, if t - age d t k ≤ j then drop k else 0 : ℤ) / 2 ^ 16 := by
  obtain ⟨p, q⟩ := age_is hd t j h
  simp only [sum_range_succ, range_zero, sum_empty, q, window]
  obtain ⟨s, e⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 p); rw [e]
  rcases s with _ | _ | _ | s; iterate 3 norm_num [drop]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
omit hd
theorem apart {x y z : ℤ} (hn : 6 ≤ n ∧ n ≤ 14) (h : prime ∣ x + (4 ^ n * y + 4 ^ (n * 2) * z)) (l : ∀ u ∈ [x, y, z], |u| ≤ 3 * 2 ^ n + 1024) : x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [List.forall_mem_cons, abs_le] at l
  obtain ⟨_, _⟩ := hn; interval_cases n <;> have := zero_of_le h (by omega) (by omega) <;> omega
end KL.Bf16.Mix.Scan
