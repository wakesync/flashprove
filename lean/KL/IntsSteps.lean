-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsSteps.lean: steps lay an integer in one way, and a neuron is forced. -/
import KL.IntsLay
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W W' : World} {e : Env} {t : Cell} {q : ℕ → ℤ}

def size (q : ℕ → ℤ) : ℕ → List (ℕ × ℕ) → ℤ
  | _, [] => spell q 0 27
  | first, (bits, step) :: more => 2 ^ step * spell q first bits + size q (first + bits) more
def Greedy (q : ℕ → ℤ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | first, (bits, step) :: more => (((∀ k < (more.headD (0, 27)).1, q (first + bits + k) = 0) ∧ ∀ k < (more.headD (0, 27)).2 - step, q (step + k) = 0) ∨
      ∀ k < bits, q (first + k) = 1) ∧ Greedy q (first + bits) more
def fits : ℕ → List (ℕ × ℕ) → Bool
  | first, [] => first = 42
  | first, (bits, step) :: more => 0 < bits ∧ bits + step ≤ 20 ∧ step ≤ (more.headD (0, 27)).2 ∧ first + bits + (more.headD (0, 27)).1 ≤ 42 ∧ (more.headD (0, 27)).2 ≤ 27 ∧ fits (first + bits) more
theorem spell_zeros {first n} (h : ∀ k < n, q (first + k) = 0) : spell q first n = 0 := sum_eq_zero fun k m => by rw [h k (mem_range.1 m), mul_zero]
theorem spell_flip (b : ℕ → ℤ) (first n) : spell (fun k => 1 - b k) first n = 2 ^ n - 1 - spell b first n := by
  induction n with
  | zero => simp
  | succ n ih => rw [spell_succ, spell_succ, ih]; ring
theorem size_range (h : Bits q 64) : ∀ l first, fits first l → 0 ≤ size q first l ∧ size q first l ≤ 2 ^ 27 + l.length * 2 ^ 20
  | [], _, _ => by have := h.spell 0 27; simp only [size, List.length_nil]; omega
  | (bits, step) :: more, first, f => by
    simp only [fits, decide_eq_true_eq] at f
    have := size_range h more _ f.2.2.2.2.2
    have a := h.spell first bits
    have := mul_nonneg (two_pow_pos step).le a.1
    have := (mul_le_mul_of_nonneg_left a.2.le (two_pow_pos step).le).trans (pow_add (2 : ℤ) step bits ▸ two_pow_le (m := 20) (by omega))
    simp only [size, List.length_cons]; omega
theorem size_short {first bits step more} (f : fits first ((bits, step) :: more)) (z : ∀ k < (more.headD (0, 27)).2 - step, q (step + k) = 0) :
    spell q 0 (more.headD (0, 27)).2 = spell q 0 step := by
  simp only [fits, decide_eq_true_eq] at f
  rw [← Nat.add_sub_cancel' f.2.2.1, spell_add, zero_add, spell_zeros z]; simp
theorem size_empty : ∀ l first, fits first l → Greedy q first l → (∀ k < (l.headD (0, 27)).1, q (first + k) = 0) → size q first l = spell q 0 (l.headD (0, 27)).2
  | [], _, _, _, _ => rfl
  | (bits, step) :: more, first, f, g, z => by
    have f' := f
    simp only [fits, decide_eq_true_eq] at f'
    have a := g.1.resolve_right fun a => by have := a 0 f'.1; have := z 0 f'.1; omega
    rw [size, spell_zeros (n := bits) z, size_empty more _ f'.2.2.2.2.2 g.2 a.1, size_short f a.2]; simp
theorem size_lays (h : Bits q 64) : ∀ l first, fits first l → Greedy q first l →
    left l (size q first l) = spell q 0 27 ∧ ∀ k, first + k < 42 → stepBit l (size q first l) k = q (first + k)
  | [], _, f, _ => ⟨rfl, fun k hk => by simp [fits] at f; omega⟩
  | (bits, step) :: more, first, f, g => by
    have f' := f
    simp only [fits, decide_eq_true_eq] at f'
    have a := h.spell first bits
    have key : taken bits step (size q first ((bits, step) :: more)) = spell q first bits := by
      rw [taken, size]
      rcases g.1 with z | z
      · rw [size_empty more _ f'.2.2.2.2.2 g.2 z.1, size_short f z.2, h.floor (add_comm _ _)]; omega
      · have : spell q first bits = 2 ^ bits - 1 := by
          have := spell_flip q first bits
          rw [spell_zeros fun k m => by rw [z k m, sub_self]] at this; omega
        have := Int.le_ediv_of_mul_le (a := spell q first bits) (two_pow_pos step) (b := 2 ^ step * spell q first bits + size q (first + bits) more)
          (by have := (size_range h more _ f'.2.2.2.2.2).1; linarith)
        omega
    have ih := size_lays h more _ f'.2.2.2.2.2 g.2
    simp only [left, stepBit, key]
    rw [size, add_sub_cancel_left]
    refine ⟨ih.1, fun k hk => ?_⟩
    split_ifs with c
    · exact (h.bit_spell c).symm
    · rw [ih.2 _ (by omega)]; congr 1; omega
theorem zero_of_sum {n} {f : ℕ → ℤ} (h : Bits f n) (z : ∑ k ∈ range n, f k = 0) : ∀ k < n, f k = 0 := fun k m =>
  (sum_eq_zero_iff_of_nonneg fun _ hi => (h.le (mem_range.1 hi)).1).1 z k (mem_range.2 m)
theorem greedy (h : Bits q 64) {σ : ℤ} (hσ : σ * σ = 1) (h1 : ∀ k, t.bits W e k - t.bits W e 27 = σ * q k) (h2 : ∀ k, 1 - t.bits W e 27 - t.bits W e k = σ * (1 - q k)) :
    ∀ l first, fits first l → Zero (stepRules t first l) W e → Greedy q first l
  | [], _, _, _ => trivial
  | (bits, step) :: more, first, f, z => by
    simp only [fits, decide_eq_true_eq] at f
    simp only [stepRules, zero_cons, Ex.val_mul, Ex.val_add, Ex.val_upTo, Ex.val_sub, Cell.val_plane, Ex.val_one, h1, h2, ← mul_sum, ← mul_add] at z
    refine ⟨?_, greedy h hσ h1 h2 more _ f.2.2.2.2.2 z.2⟩
    have a : Bits (fun k => q (first + bits + k)) (more.headD (0, 27)).1 := fun k m => h _ (by omega)
    have b : Bits (fun k => q (step + k)) ((more.headD (0, 27)).2 - step) := fun k m => h _ (by omega)
    have c : Bits (fun k => 1 - q (first + k)) bits := fun k m => by have := h (first + k) (by omega); dsimp only; omega
    have a' := a.sum; have b' := b.sum; have c' := c.sum
    have z := z.1
    rw [mul_mul_mul_comm, hσ, one_mul] at z
    rcases never (A := 100) (B := 100) z (by rw [abs_le]; omega) (by rw [abs_le]; omega) with z | z
    · exact .inl ⟨zero_of_sum a (by omega), zero_of_sum b (by omega)⟩
    · exact .inr fun k m => by have := zero_of_sum c z k m; omega
theorem value_plus (s : t.bits W e 27 = 0) : ∀ l first, (stepValue t first l).val W e = size (t.bits W e) first l
  | [], _ => by simp [stepValue, size, s]
  | (_, _) :: more, _ => by simp [stepValue, size, s, value_plus s more]
theorem value_minus (s : t.bits W e 27 = 1) : ∀ l first, (stepValue t first l).val W e = -1 - size (fun k => 1 - t.bits W e k) first l
  | [], _ => by simp [stepValue, size, s, spell_flip]; ring
  | (_, _) :: more, _ => by simp [stepValue, size, s, value_minus s more, spell_flip]; ring
theorem size_plane (h : Bits q 64) (s : q 27 = 0) (g : Greedy q 28 stages) {k} (hk : k < 42) : sizePlane stages (size q 28 stages) k = q k := by
  have := size_lays h stages 28 (by decide) g
  rw [sizePlane, this.1]
  split_ifs with a b
  · simpa using (h.bit_spell (first := 0) a).symm
  · rw [b, s]
  · rw [this.2 _ (by omega)]; congr 1; omega
theorem steps_lay (h : Bits (t.bits W e) 64) (z : Zero (stepRules t 28 stages) W e) :
    |(stepValue t 28 stages).val W e| ≤ 2 ^ 28 ∧ ∀ k < 42, t.bits W e k = stepPlane stages ((stepValue t 28 stages).val W e) k := by
  have l : stages.length = 12 := rfl
  rcases h 27 (by omega) with s | s
  · have g := greedy h (σ := 1) (by simp) (by simp [s]) (by simp [s]) _ _ (by decide) z
    have := size_range h stages 28 (by decide)
    rw [value_plus s]
    exact ⟨by rw [abs_le]; omega, fun k hk => by rw [stepPlane, if_neg (by omega), size_plane h s g hk]⟩
  · have h' : Bits (fun k => 1 - t.bits W e k) 64 := fun k m => by have := h k m; dsimp only; omega
    have g := greedy h' (σ := -1) (by simp) (by simp [s]) (by simp [s]) _ _ (by decide) z
    have := size_range h' stages 28 (by decide)
    rw [value_minus s]
    exact ⟨by rw [abs_le]; omega, fun k hk => by rw [stepPlane, if_pos (by omega), sub_sub_cancel, size_plane h' (by simp [s]) g hk]; simp⟩

theorem abs_silu {c b : ℕ → ℤ} {A : ℤ} (hA : 0 ≤ A) (h : Bits b 64) (s : 43 * ∑ k ∈ range 43, c k ^ 2 ≤ A ^ 2) : |c 0 + ∑ k ∈ range 42, c (k + 1) * b k| ≤ A := by
  have p : Bits (fun k => (if k = 0 then 1 else b (k - 1)) ^ 2) 43 := fun k m => by
    dsimp only; split_ifs; · simp
    rcases h (k - 1) (by omega) with h | h <;> simp [h]
  have := cauchy (n := 43) (f := c) (g := fun k => if k = 0 then 1 else b (k - 1)) hA
    ((mul_le_mul_of_nonneg_left p.sum.2 (sum_nonneg fun _ _ => sq_nonneg _)).trans (by rwa [mul_comm]))
  rw [sum_range_succ'] at this
  simpa [add_comm] using this
variable {B : Batch} {i : ℕ} {half : String} {g j : Ix} {gate : Ex} {D : Data}
theorem neurons_forced (hW : Based D W) (h : (neurons B i half g j gate).own.At W e) {G U A : ℤ} (hG : prime ∣ gate.val W e - G) (hG' : |G| ≤ 2 ^ 40)
    (hU : W ⟨.cell, i, half ++ "u"⟩ (vals e (B.token ++ [g, j])) = U) (hU' : |U| ≤ A) (hA : A ≤ 2 ^ 40)
    (ht : 0 ≤ W.weights i ("words/" ++ half ++ "times") [g.val e] ∧ W.weights i ("words/" ++ half ++ "times") [g.val e] ≤ 127)
    (hs : ∀ f < 3, 43 * ∑ k ∈ range 43, W.weights i ("words/" ++ half ++ "silu") [g.val e, f, k] ^ 2 ≤ ([2 ^ 19, 2 ^ 10, 2 ^ 26].getD f 0) ^ 2) :
    W ⟨.cell, i, half ++ "h"⟩ (vals e (B.token ++ [g, j])) = neuron (W.weights i) half (g.val e) G U ∧ |neuron (W.weights i) half (g.val e) G U| ≤ 144 * A + 1 := by
  obtain ⟨b, z⟩ := tab_at h
  have hh := abs_le.1 (whole_at h (.head _))
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number,
    vals_cons, vals_nil, Ix.val_num, hU] at z hh
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨x1, x2⟩ := steps_lay b z
  generalize (stepValue _ 28 stages).val W e = x at *
  have a0 := abs_silu (by norm_num) b (hs 0 (by omega))
  have a1 := abs_silu (by norm_num) b (hs 1 (by omega))
  have a2 := abs_silu (by norm_num) b (hs 2 (by omega))
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2
  rw [eq_of_small za (hW.small ..) (a0.trans (by norm_num)), eq_of_small zb (hW.small ..) (a1.trans (by norm_num))] at zs
  have a3 := abs_add_le' (abs_mul_le a0 a1) a2
  rw [eq_of_small zs (hW.small ..) (a3.trans (by norm_num))] at zh
  have a4 := abs_le.1 (abs_mul_le a3 hU')
  have r := b.spell 42 22
  have zh := zero_of_le zh (by omega) (by omega)
  have m := abs_le.1 (abs_mul_le (x := 1 + W.weights i ("words/" ++ half ++ "times") [g.val e]) (A := 128) (by rw [abs_le]; omega) x1)
  have hx := zero_of_le (z0.sub (hG.mul_left 96)) (by rw [abs_le] at hG'; omega) (by rw [abs_le] at hG'; omega)
  have hx : 96 * G / (1 + W.weights i ("words/" ++ half ++ "times") [g.val e]) = x := (floor_eq (r := 0) (by omega) le_rfl (by omega)).1
  have e (c : ℕ → ℤ) : ∑ k ∈ range 42, c k * stepPlane stages x k = _ := sum_congr rfl fun k m => by rw [← x2 k (mem_range.1 m)]
  simp only [neuron, hx, e, round, abs_le]
  omega
theorem neurons_one {Format : Tensors → Prop} (hn : half = "" ∨ half = "routed_") (hg : ∀ n ∈ gate.names, n ∉ (neurons B i half g j gate).cell.table :: (neurons B i half g j gate).inner)
    (ht : ∀ w e, Ok e → Format w → 0 ≤ w i ("words/" ++ half ++ "times") [g.val e] ∧ w i ("words/" ++ half ++ "times") [g.val e] ≤ 127) :
    (neurons B i half g j gate).One D Format := by
  intro W W' e he _ _ hF same h h' k hk
  have ht := ht _ e he hF
  have hg := gate.val_congr e fun n m => same n (hg n m)
  have hw : W'.weights = W.weights := funext₂ fun i k => same _ (by simp [neurons, tab, cell])
  have hu : W' ⟨.cell, i, half ++ "u"⟩ = W ⟨.cell, i, half ++ "u"⟩ := same _ (by rcases hn with rfl | rfl <;> simp [neurons, tab, cell])
  obtain ⟨b, z⟩ := tab_at h
  obtain ⟨b', z'⟩ := tab_at h'
  have hh := abs_le.1 (whole_at h (.head _))
  have hh' := abs_le.1 (whole_at h' (.head _))
  simp only [zero_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number,
    vals_cons, vals_nil, Ix.val_num, hw, hu, hg] at z hh z' hh'
  obtain ⟨z0, za, zb, zs, zh, z⟩ := z
  obtain ⟨z0', za', zb', zs', zh', z'⟩ := z'
  obtain ⟨x1, x2⟩ := steps_lay b z
  obtain ⟨y1, y2⟩ := steps_lay b' z'
  generalize (stepValue _ 28 stages).val W e = x at *
  generalize (stepValue _ 28 stages).val W' e = y at *
  have : prime ∣ (1 + W.weights i ("words/" ++ half ++ "times") [g.val e]) * (y - x) := by have := z0.sub z0'; rwa [sub_sub_sub_cancel_left, ← mul_sub] at this
  obtain rfl : y = x := by
    have := never (A := 128) (B := 2 ^ 29) this (by rw [abs_le]; omega) (by rw [abs_le] at *; omega)
    omega
  have low (k) (hk : k < 42) := (y2 k hk).trans (x2 k hk).symm
  by_cases c : k < 42
  · exact low k c
  have e (c : ℕ → ℤ) : ∑ k ∈ range 42, c k * (cell i (half ++ "neurons") (B.token ++ [g, j])).bits W' e k = _ := sum_congr rfl fun k m => by rw [low k (mem_range.1 m)]
  simp only [e] at za' zb' zs'
  rw [← Int.modEq_iff_dvd] at za zb zs zh za' zb' zs' zh'
  have s := (zs.symm.trans (((za.symm.trans za').mul (zb.symm.trans zb')).add_right _)).trans zs'
  have := ((zh.symm.sub zh'.symm).trans ((((s.mul_right _).add_right _).sub_right _).sub_right _)).dvd
  have r := b.spell 42 22
  have r' := b'.spell 42 22
  have := zero_of_le this (by omega) (by omega)
  have := b.inj b' (first := 42) (n := 22) (k := k) (by omega) (by omega) hk
  exact this
end KL.Ints
