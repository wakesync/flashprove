-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridState.lean: what the words of a token and head spell. After SuperState. -/
import KL.HybridMambaRules
import KL.SuperState
namespace KL.Super.Hybrid.MambaRules
open Super.MambaRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying
open Nemotron.Axis (mark)
variable [Shape] {W : World} {B : Batch} {i : ℕ} {e : Env} {t u v : Cell} {w m : ℕ} {x y z : Ex} {A : ℤ}

theorem holds (h : (stateRules B i).At W e) : (MambaRules.read (more B) ((own B i).bits W e)).Holds (more B) := by
  obtain ⟨b, z⟩ := laid_at h
  simp only [List.forall_mem_append, List.forall_mem_cons, Ex.val_mul, Ex.val_add, Ex.val_sub, Ex.val_one, coming_val, jump_val, Cell.val_number, Cell.val_plane] at z
  obtain ⟨⟨⟨-, -, z1, z2, z3, z4, z5, z6, -⟩, z7⟩, z8⟩ := z
  have z9 := z7 _ (.head _); have z10 := z7 _ (.tail _ (.head _)); have z11 := z8 _ (.head _)
  simp [jumps, upTo, Pieces.pick, Pieces.width, List.range_succ, weigh, sum_range_succ] at z1 z9 z10 z11
  have hm : more B ≤ 3 := by have := more_is (B := B); omega
  generalize (own B i).bits W e = b', more B = m at *
  have := St.room_le hm
  replace b : Bits b' (213 + 5 * m) := fun k hk => b k (by omega)
  have g (f n) (hw : f + n ≤ 213 + 5 * m := by omega) := b.spell f n hw
  have := g 0 32; have := g 32 4; have := g 85 39; have := g 124 39; have := g 163 (10 + m); have := g (173 + m) (10 + m); have := g (183 + 2 * m) (10 + m); have := g (193 + 3 * m) (10 + m); have := g (203 + 4 * m) (10 + m)
  have := b 32 (by omega); have := b 33 (by omega); have := b 34 (by omega); have := b 35 (by omega)
  have o : spell b' 32 4 = b' 32 + 2 * b' 33 + 4 * b' 34 + 8 * b' 35 := by simp [spell, sum_range_succ]
  have q (k) (hk : k < 120 := by omega) := b.le (show k < _ by omega)
  have := q 36; have := q 37; have := q 38; have := q 39; have := q 40; have := q 41; have := q 42
  have n {x y : ℤ} (h : prime ∣ x * y) (hx : -2 ^ 41 ≤ x ∧ x ≤ 2 ^ 41 := by omega) (hy : -2 ^ 41 ≤ y ∧ y ≤ 2 ^ 41 := by omega) := never h (abs_le.2 hx) (abs_le.2 hy)
  have := n z1; have := n z2; have := n z3; have := n z4; have := n z5; have := n z6; have := n z9; have := n z10; have := n z11
  simp only [St.Holds, St.jump, St.same, MambaRules.read]
  refine ⟨by omega, by omega, by omega, by omega⟩
/-- The gain's words. -/
theorem gain_lay (b : Bits ((gains B i).bits W e) 256) (h : ∀ r ∈ (gainTab B i).own.zero, prime ∣ r.val W e) : let g := (gains B i).bits W e
    ∃ A X, (|A| ≤ 2 ^ 29 ∧ prime ∣ A - ((own B i).number 4 28 + (exponent B i 1 - .num (2 ^ 22 * 22))).val W e ∧ gaining.Lay g 0 A) ∧ (prime ∣ X - (A / 2 ^ 22 - (matrix i "floor" heads).val W e) ∧ above.Lay g 178 X) ∧
      spell g 230 13 + spell g 243 13 + 1 = gaining.within A ∧ |spell g 185 45 * gaining.within A + spell g 230 13| ≤ 2 ^ 60 ∧
      prime ∣ spell g 185 45 * gaining.within A + spell g 230 13 - ((matrix i "skip" heads).val W e * 2 ^ (41 - (gaining.octaves.piece (A / 2 ^ 22) - 1)) + 2 ^ 44 * gaining.within A) := by
  simp only [gainTab, prescribed, laid, if_true, List.nil_append, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨z1, z2, z3⟩, z4, z5, -⟩ := h
  obtain ⟨A, a1, a2, a3⟩ := Doubling.lay Doubling.all_ok.2.2 b z1 (by decide)
  obtain ⟨X, L⟩ := Pieces.lay above_ok b z3 (by decide)
  have v := a3.vals Doubling.all_ok.2.2 b; have p := gaining.within_le A 4092 8185; have := b.spell 230 13; have := b.spell 243 13
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_one, Cell.val_number, v, L.value, Doubling.byOctave, a3.octave.pick] at z2 z4 z5
  exact ⟨A, X, ⟨a1, a2, a3⟩, ⟨z2, L⟩, by have := zero_of_le z4 (by omega) (by omega); omega,
    (abs_add_le' (abs_mul_le (b.abs_spell 185 45) (abs_le.2 ⟨by omega, p.2⟩)) (b.abs_spell 230 13)).trans (by norm_num), z5⟩
/-- The marks are the one-hots of their edge's digits. -/
theorem marks_lay (h : (marksTab B i).own.At W e) : let m := more B; let n := min m 1; ∃ u < 32, ∃ p < 32, ∃ q < 32, (m = 0 → u = 0) ∧ (∀ k < 32, let t := (marksAt B i (.on [edge]) (.num k)).bits W e
      (m ≠ 0 → t 0 = if k = u then 1 else 0) ∧ t n = (if k = p then 1 else 0) ∧ t (n + 1) = if k = q then 1 else 0) ∧
    ((∀ k ≤ 31, W ⟨.data, 0, "mamba/count"⟩ [k] = k) → prime ∣ 1024 * u + 32 * p + q - (KL.Mamba.known "mamba/count_rows" [[B.span], [pos]] - age m (own B i) - .tie (var edge) (num 1) * length m (own B i)).val W e) := by
  have b (j) (hj : j < 2 + min (more B) 1) : Bits (fun k => (marksAt B i (.on [edge]) (.num k)).bits W e j) 32 := fun k hk => h.bits (marksAt B i (.on [edge]) (.num k), _) (.tail _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)) j hj
  have v (j k) : (marksAt B i (.on [edge]) (.on [mark])).bits W (Function.update e mark k) j = (marksAt B i (.on [edge]) (.num k)).bits W e j := by simp [marksAt, Cell.bits, heads]
  have z1 := h.zero _ (.head _); have z2 := h.zero _ (.tail _ (.head _)); have hm : more B = 0 ∧ min (more B) 1 = 0 ∨ more B ≠ 0 ∧ min (more B) 1 = 1 := by omega
  dsimp only; generalize min (more B) 1 = n at *; generalize more B = m at *
  have one (j) (hj : j < 2 + n) := (b j hj).one_hot (by
    have s0 := (b 0 (by omega)).sum; have s1 := (b 1 (by omega)).sum; have s2 := (b (n + 1) (by omega)).sum
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hm <;> simp only [c, if_true, if_false, one_ne_zero, Ex.val_sub, Ex.val_sum, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Cell.val_plane, v, sum_add_distrib, ← mul_sum, Nemotron.Axis.mark_top, Nat.reduceAdd] at z1 s2 <;>
      have := zero_of_le z1 (by omega) (by omega) <;> interval_cases j <;> omega)
  obtain ⟨u, hu, U⟩ := one 0 (by omega)
  obtain ⟨p, hp, P⟩ := one n (by omega)
  obtain ⟨q, hq, Q⟩ := one (n + 1) (by omega)
  refine ⟨if m = 0 then 0 else u, by split_ifs <;> omega, p, hp, q, hq, (if_pos ·), fun k hk => ⟨fun c => by rw [if_neg (c := m = 0) (by omega)]; exact U k hk, P k hk, Q k hk⟩, fun c => ?_⟩
  rw [Ex.val_sub, Ex.val_sum, sum_congr rfl (g := fun k => (if m = 0 then 0 else 1024) * ((if k = u then 1 else 0) * (k : ℤ)) + 32 * ((if k = p then 1 else 0) * (k : ℤ)) + (if k = q then 1 else 0) * k) fun k hk => by
    have hk : k < 32 := mem_range.1 hk
    by_cases d : m = 0 <;> [rw [if_pos d, if_pos d]; rw [if_neg d, if_neg d]] <;> simp only [Ex.val_zero, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Cell.val_plane, v, U k hk, P k hk, Q k hk, KL.Mamba.known, Ex.val_leaf, List.map, vals_cons, vals_nil, Ix.val_one, update_self, c k (by omega)] <;> ring] at z2
  split_ifs at z2 ⊢ <;> simpa [sum_add_distrib, ← mul_sum, hu, hp, hq] using z2
end KL.Super.Hybrid.MambaRules
