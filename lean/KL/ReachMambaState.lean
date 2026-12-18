-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaState.lean: what the words of a token and head spell. After HybridState and SuperState. -/
import KL.ReachMambaPlace
import KL.ReachMambaWalk
import KL.SuperState
namespace KL.Reach.MambaRules
open Super Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying earlier data
open Nemotron.Axis (mark)
open Super.Hybrid (Shape head)
variable [Deal] {W : World} {i : ℕ} {e : Env} {t u v : Cell} {A : ℤ}
def wordsOf (b : ℕ → ℤ) : St := { read wider b with depth := spell b 0 32 + 2 ^ 32 * b (213 + 5 * wider) }
theorem wider_le : wider ≤ 7 := by unfold wider; split_ifs <;> omega
theorem deep_val (h : Bits (t.bits W e) 213) : (deep t 0).val W e = (wordsOf (t.bits W e)).depth ∧ (deep t 4).val W e = (wordsOf (t.bits W e)).depth / 16 := by
  have := (spell_cut h 0 32 4).1
  simp only [deep, wordsOf, Ex.val_add, Ex.val_mul, Ex.val_num, Cell.val_number, Cell.val_plane, Nat.reduceAdd, Nat.reduceSub, true_and] at *; omega
theorem carry_val (h : Bits (t.bits W e) 213) (g : (wordsOf (t.bits W e)).Keeps wider) {c} (hc : c ∈ [13, 21]) : let x := wordsOf (t.bits W e)
    (carried t c).val W e = x.carry 0 / 2 ^ c ∧ (total t c).val W e = x.total / 2 ^ c := by
  have l : c ≤ 25 := by simp at hc; omega
  simp only [← (St.cuts g hc).1, ← (St.cuts g hc).2]
  simp only [carried, total, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_num, Ex.val_one, Cell.val_number, coming_val, St.carry, St.same, wordsOf, Super.MambaRules.read, (spell_cut h 85 39 c).1, (spell_cut h 124 39 c).1,
    (spell_cut h 124 39 (c + 8)).1, show 124 + (c + 8) = 132 + c by omega, show 39 - (c + 8) = 31 - c by omega, and_self]
omit [Deal] in
theorem laid_ok : fading.laid.ok ∧ lighter.laid.ok := by decide +kernel
omit [Deal] in
theorem out_val {L : Lower} {f w} (ho : L.laid.ok) (p : L.laid.Lay (t.bits W e) f A) (h : Bits (t.bits W e) w) (hw : f + 22 ≤ w)
    (k : ∀ j < 200, let o : ℤ := (j : ℕ) - 100; let n := L.laid.octaves.piece o; (2 : ℤ) ^ n / 2 ^ 9 = 2 ^ L.plain.octaves.piece o / 2 ∧ Lower.factor (n - 1) = Lower.factor (o - (L.low - 8)) ∧ L.mean (n - 1) = L.mean (o - (L.low - 8)) := by decide +kernel) :
    (L.out t f).val W e = L.value A := by
  have r := p.octave.range ho.1; have := ho.2.2.2
  have k := k (A / 2 ^ 22 + 100).toNat (by omega); have z : (Int.toNat (A / 2 ^ 22 + 100) : ℤ) - 100 = A / 2 ^ 22 := by omega
  rw [z] at k
  simp only [Lower.out, Doubling.byOctave, Ex.val_add, Ex.val_mul, p.octave.pick, p.step.pick, (upTo_is (Nat.two_pow_pos _) p.step).2.2, (p.vals ho h hw).2.1, k.1, k.2.1, k.2.2, Lower.value]; rfl
omit [Deal] in
theorem under_low (L : lighter.laid.Lay (u.bits W e) 0 A) : A / 2 ^ 22 < 18 ∧ (lighter.laid.under u 0 10).val W e = if A / 2 ^ 22 < 10 then 1 else 0 := by
  have := (show ∀ k ≤ 32, lighter.laid.octaves.start k + 2 ^ lighter.laid.octaves.width k ≤ if lighter.laid.octaves.start k < 10 then 10 else 18 by decide +kernel) _ L.octave.le
  have := L.octave.low; have := L.octave.high
  rw [Doubling.under, Doubling.byOctave, L.octave.pick]; omega
omit [Deal] in
theorem steps_low {x y : Ex} (b : Bits (t.bits W e) 163) (h : ∀ r ∈ logStep.rules t 0 x ++ fading.laid.rules t 78 (logStep.out t 0 + y), prime ∣ r.val W e) :
    ∃ A D, (|A| ≤ 2 ^ 43 ∧ |D| ≤ 2 ^ 29 ∧ |logStep.value A| ≤ 2 ^ 40) ∧ (prime ∣ A - x.val W e ∧ prime ∣ D - (logStep.value A + y.val W e)) ∧
      (logStep.knots.Lay (t.bits W e) 0 A ∧ fading.laid.Lay (t.bits W e) 78 D) ∧ (fading.laid.argument t 78).val W e = D := by
  simp only [List.forall_mem_append] at h
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := Curve.lay logStep_ok b h.1 (by decide)
  obtain ⟨D, d1, d2, d3⟩ := Doubling.lay laid_ok.1 b h.2 (by decide)
  exact ⟨A, D, ⟨a1, d1, a5⟩, ⟨a2, by rwa [Ex.val_add, a4] at d2⟩, ⟨a3, d3⟩, (d3.vals laid_ok.1 b).1⟩
theorem now_val {f k} {u' : Cell} (h : Bits (u.bits W e) 164) (h' : Bits (u'.bits W e) 118) (p : fading.laid.Lay (u.bits W e) 78 A) (hA : fading.value A = k.decay) (q : lighter.laid.Lay (u'.bits W e) 0 (k.height - (wordsOf (t.bits W e)).depth / 16))
    (r : above.Lay (v.bits W e) 178 (((wordsOf (t.bits W e)).depth / 16 + k.lift) / 2 ^ 22 - f)) : let x := wordsOf (t.bits W e); let y := x.depth - 2 ^ 29 * x.jump + k.decay
    (now wider t u' v).val W e = x.low wider f k - 2 ^ (73 + 2 * wider) * y ∧ (deep t 0 - .num (2 ^ 29) * jumps.value t 32 + fading.out u 78).val W e = y := by
  simp only [now, deep, beside, List.zipWith, Ex.val_total, List.map, List.sum_cons, List.sum_nil, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_num, total, age, length, Cell.val_number, Cell.val_plane, jump_val, spell_two,
    out_val laid_ok.1 p h (by omega), out_val laid_ok.2 q h' (by omega), (under_low q).2, (above_val r).2, hA, St.low, St.slack, St.beside, St.total, St.age, St.length, St.jump, le_sub_iff_add_le']
  simp only [wordsOf, Super.MambaRules.read]; exact ⟨by ring, trivial⟩
theorem before_val (h : Bits (t.bits W e) 213) : let x := wordsOf (t.bits W e); (before wider t).val W e = x.before wider - 2 ^ (73 + 2 * wider) * x.depth := by
  have q := (spell_cut h 85 39 38).1; have r := (spell_cut h 124 39 38).1; have c : _ = (wordsOf (t.bits W e)).carry 0 := (carried_val (m := wider) h).1
  simp only [Nat.reduceAdd, Nat.reduceSub, spell_one] at q r
  simp only [before, beside, List.zipWith, Ex.val_total, List.map, List.sum_cons, List.sum_nil, Ex.val_mul, Ex.val_add, Ex.val_num, c, Cell.val_number, Cell.val_plane, coming_val, St.before, St.beside, St.same, spell_two]
  generalize (wordsOf (t.bits W e)).carry 0 = y; simp only [wordsOf, Super.MambaRules.read, q, r]; ring
variable [Shape]
set_option maxHeartbeats 800000 in
theorem holds (h : (stateRules i).At W e) : (wordsOf ((own i).bits W e)).Keeps wider := by
  obtain ⟨b, z⟩ := laid_at h
  simp only [List.forall_mem_append, List.forall_mem_cons, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_one, coming_val, jump_val, Cell.val_number, Cell.val_plane] at z
  obtain ⟨⟨⟨-, -, -, z1, z2, z3, z4, z5, z6, -⟩, z7⟩, z8⟩ := z
  have z9 := z7 _ (.head _); have z10 := z7 _ (.tail _ (.head _)); have z11 := z8 _ (.head _)
  simp [jumps, upTo, Pieces.pick, Pieces.width, List.range_succ, weigh, sum_range_succ] at z1 z9 z10 z11
  have hm := wider_le
  unfold wordsOf; generalize (own i).bits W e = b', wider = m at *
  have := St.far_le hm; have := b (213 + 5 * m) (by omega)
  replace b : Bits b' (213 + 5 * m) := fun k hk => b k (by omega)
  have g (f n) (hw : f + n ≤ 213 + 5 * m := by omega) := b.spell f n hw
  have := g 0 32; have := g 32 4; have := g 85 39; have := g 124 39; have := g 163 (10 + m); have := g (173 + m) (10 + m); have := g (183 + 2 * m) (10 + m); have := g (193 + 3 * m) (10 + m); have := g (203 + 4 * m) (10 + m)
  have := b 32 (by omega); have := b 33 (by omega); have := b 34 (by omega); have := b 35 (by omega)
  have o : spell b' 32 4 = b' 32 + 2 * b' 33 + 4 * b' 34 + 8 * b' 35 := by simp [spell, sum_range_succ]
  have q (k) (hk : k < 120 := by omega) := b.le (show k < _ by omega)
  have := q 36; have := q 37; have := q 38; have := q 39; have := q 40; have := q 41; have := q 42
  have n {x y : ℤ} (h : prime ∣ x * y) (hx : -2 ^ 41 ≤ x ∧ x ≤ 2 ^ 41 := by omega) (hy : -2 ^ 41 ≤ y ∧ y ≤ 2 ^ 41 := by omega) := never h (abs_le.2 hx) (abs_le.2 hy)
  have := n z1; have := n z2; have := n z3; have := n z4; have := n z5; have := n z6; have := n z9; have := n z10; have := n z11
  simp only [St.Keeps, St.Holds, St.jump, St.same, MambaRules.read]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩
/-- The gain's words. -/
theorem gain_lay (b : Bits ((gains i).bits W e) 256) (h : ∀ r ∈ (gainTab i).own.zero, prime ∣ r.val W e) : let g := (gains i).bits W e
    ∃ A X, (|A| ≤ 2 ^ 29 ∧ prime ∣ A - (deep (own i) 4 + (exponent i 1 - .num (2 ^ 22 * 22))).val W e ∧ gaining.Lay g 0 A) ∧ (prime ∣ X - (A / 2 ^ 22 - (mine i "floor" [head]).val W e) ∧ above.Lay g 178 X) ∧
      spell g 230 13 + spell g 243 13 + 1 = gaining.within A ∧ |spell g 185 45 * gaining.within A + spell g 230 13| ≤ 2 ^ 60 ∧
      prime ∣ spell g 185 45 * gaining.within A + spell g 230 13 - ((mine i "skip" [head]).val W e * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) := by
  simp only [gainTab, prescribed, laid, if_true, List.nil_append, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨z1, z2, z3⟩, z4, z5, -⟩ := h
  obtain ⟨A, a1, a2, a3⟩ := Doubling.lay Doubling.all_ok.2.2 b z1 (by decide)
  obtain ⟨X, L⟩ := Pieces.lay above_ok b z3 (by decide)
  have v := a3.vals Doubling.all_ok.2.2 b; have p := gaining.within_le A 4092 8185; have := b.spell 230 13; have := b.spell 243 13
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, v, L.value, Doubling.byOctave, a3.octave.pick] at z2 z4 z5
  exact ⟨A, X, ⟨a1, a2, a3⟩, ⟨z2, L⟩, by have := zero_of_le z4 (by omega) (by omega); omega,
    (abs_add_le' (abs_mul_le (b.abs_spell 185 45) (abs_le.2 ⟨by omega, p.2⟩)) (b.abs_spell 230 13)).trans (by norm_num), z5⟩
def markOf (W : World) (i : ℕ) (e : Env) (j k : ℕ) : ℤ := (marksAt i (.on [edge]) (.num k)).bits W e j
/-- What the marks' two rules say. -/
theorem marks_val (based : Based data W) (he : Ok e) : let t := markOf W i e
    (marksTab i).own.zero.map (·.val W e) = [∑ k ∈ range 32, t 0 k + 64 * (∑ k ∈ range 32, t 1 k + ∑ k ∈ range 32, t 1 k * if 8 ≤ k then 1 else 0) + 4096 * ∑ k ∈ range 32, t 2 k + 262144 * ∑ k ∈ range 32, t 3 k - 266305,
      8192 * ∑ k ∈ range 32, t 0 k * k + 1024 * ∑ k ∈ range 32, t 1 k * k + 32 * ∑ k ∈ range 32, t 2 k * k + ∑ k ∈ range 32, t 3 k * k - (edges i).val W e] := by
  intro t
  have v (j k) : (marksAt i (.on [edge]) (.on [mark])).bits W (Function.update e mark k) j = t j k := by simp [t, markOf, marksAt, Cell.bits, heads]
  have d (k) (m : k ∈ range (mark.top + 1)) : (datum "scan/beyond" [mark]).val W (Function.update e mark k) = (if 8 ≤ k then 1 else 0) ∧ (datum "mamba/count" [mark]).val W (Function.update e mark k) = k :=
    ⟨(datum_val based (ok_at he m) _ _ _).trans (by simp [KL.Mamba.truth]), (datum_val based (ok_at he m) _ _ _).trans (by simp)⟩
  clear_value t
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl) <;> beta_reduce <;> rw [Ex.val_sub, Ex.val_sum] <;> refine congrArg₂ _ ?_ rfl <;> simp only [mul_add, mul_sum, ← sum_add_distrib] <;> refine sum_congr rfl fun k m => ?_ <;>
    simp only [Ex.val_add, Ex.val_mul, Ex.val_ofNat, Cell.val_plane, v, d k m] <;> ring
/-- The marks are the one-hots of their edge's digits. -/
theorem marks_lay (based : Based data W) (he : Ok e) (h : (marksTab i).own.At W e) : ∃ x : ℕ → ℕ, (x 0 < 32 ∧ x 1 < 8 ∧ x 2 < 32 ∧ x 3 < 32) ∧
    (∀ j < 4, ∀ k < 32, markOf W i e j k = if k = x j then 1 else 0) ∧ prime ∣ 8192 * x 0 + 1024 * x 1 + 32 * x 2 + x 3 - (edges i).val W e := by
  have b (j) (hj : j < 4) : Bits (markOf W i e j) 32 := fun k hk => h.bits (marksAt i (.on [edge]) (.num k), _) (.tail _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)) j hj
  have z := List.forall_mem_map.2 h.zero; rw [marks_val based he] at z
  have z1 := z _ (.head _); have z2 := z _ (.tail _ (.head _)); clear z h
  generalize markOf W i e = t at *
  have s0 := (b 0 (by omega)).sum; have s1 := (b 1 (by omega)).sum; have s2 := (b 2 (by omega)).sum; have s3 := (b 3 (by omega)).sum
  have s : 0 ≤ ∑ k ∈ range 32, t 1 k * (if 8 ≤ k then 1 else 0) ∧ ∑ k ∈ range 32, t 1 k * (if 8 ≤ k then 1 else 0) ≤ ∑ k ∈ range 32, t 1 k :=
    ⟨sum_nonneg fun k m => by have := (b 1 (by omega)).le (mem_range.1 m); split_ifs <;> omega, sum_le_sum fun k m => by have := (b 1 (by omega)).le (mem_range.1 m); split_ifs <;> omega⟩
  have s' : ∑ k ∈ range 32, t 1 k * (if 8 ≤ k then 1 else 0) ≤ 24 := (sum_le_sum (g := fun k => if 8 ≤ k then 1 else 0) fun k m => by have := (b 1 (by omega)).le (mem_range.1 m); split_ifs <;> omega).trans (by decide)
  have := zero_of_le z1 (by omega) (by omega)
  obtain ⟨a, ha, A⟩ := (b 0 (by omega)).one_hot (by omega)
  obtain ⟨u, hu, U⟩ := (b 1 (by omega)).one_hot (by omega)
  obtain ⟨p, hp, P⟩ := (b 2 (by omega)).one_hot (by omega)
  obtain ⟨q, hq, Q⟩ := (b 3 (by omega)).one_hot (by omega)
  rw [sum_hot ha A, sum_hot hu U, sum_hot hp P, sum_hot hq Q] at z2
  have := sum_hot hu U fun k => if 8 ≤ k then 1 else 0
  exact ⟨fun j => [a, u, p, q].getD j 0, ⟨ha, show u < 8 by omega, hp, hq⟩, fun j hj => by interval_cases j; exacts [A, U, P, Q], z2⟩
end KL.Reach.MambaRules
