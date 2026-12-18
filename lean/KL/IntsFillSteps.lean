-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsFillSteps.lean: the neurons' table can be filled. -/
import KL.IntsSteps
import KL.IntsFillCurve
namespace KL.Ints
open Finset Function Spec Nemotron
variable {W : World} {e : Env} {t : Cell} {q : ℕ → ℤ} {z : ℤ}

theorem tab_of {n inner zero within} (h : ∀ w, Bits (t.bits W e) w) (z : Zero zero W e)
    (hr : ∀ q ∈ within, q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2 := by simp) : (tab t n inner zero within).own.At W e := ⟨z, List.forall_mem_singleton.2 (h _), hr⟩
theorem whole_of {i key ixs} (h : |W ⟨.cell, i, key⟩ (vals e ixs)| ≤ 2 ^ 94) : ∀ q ∈ [Ints.whole i key ixs], q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2 := List.forall_mem_singleton.2 (abs_le.1 h)
theorem dvd_eq {x y : ℤ} (h : x = y) : prime ∣ x - y := by simp [h]
theorem steps_none (h0 : 0 ≤ z) : ∀ l first, fits first l → z < 2 ^ (l.headD (0, 27)).2 → left l z = z ∧ ∀ k, stepBit l z k = 0
  | [], _, _, _ => ⟨rfl, fun _ => rfl⟩
  | (bits, step) :: more, _, f, h => by
    simp only [fits, decide_eq_true_eq] at f
    have p := two_pow_pos bits
    have := steps_none h0 more _ f.2.2.2.2.2 (h.trans_le (two_pow_le f.2.2.1))
    simp [left, stepBit, show taken bits step z = 0 by rw [taken, Int.ediv_eq_zero_of_lt (b := 2 ^ step) h0 h]; omega, this, bit]
theorem steps_greedy : ∀ l first z, fits first l → 0 ≤ z → z < 2 ^ 27 → (∀ k < 27, q k = bit (left l z) k) → (∀ k, first + k < 42 → q (first + k) = stepBit l z k) → size q first l = z ∧ Greedy q first l
  | [], _, z, _, h0, h1, a, _ => ⟨(spell_congr fun k m => by rw [zero_add, a k m]; rfl).trans ((spell_bit z 27).trans (Int.emod_eq_of_lt h0 h1)), trivial⟩
  | (bits, step) :: more, first, z, f, h0, h1, a, b => by
    simp only [fits, decide_eq_true_eq] at f
    simp only [left, stepBit] at a b
    have p := two_pow_pos bits; have r := two_pow_pos step
    have d := Int.mul_ediv_add_emod z (2 ^ step); have := Int.emod_nonneg z r.ne'; have := Int.emod_lt_of_pos z r; have := Int.ediv_nonneg h0 r.le
    have T : taken bits step z = min (z / 2 ^ step) (2 ^ bits - 1) := rfl
    have := mul_le_mul_of_nonneg_left (show taken bits step z ≤ z / 2 ^ step by omega) r.le; have := mul_nonneg r.le (show 0 ≤ taken bits step z by omega)
    have c (k) (m : first + bits + k < 42) : q (first + bits + k) = stepBit more (z - 2 ^ step * taken bits step z) k := by rw [add_assoc, b _ (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    have ih := steps_greedy more _ _ f.2.2.2.2.2 (by omega) (by omega) a c
    refine ⟨by rw [size, ih.1, (spell_congr fun k m => by rw [b k (by omega), if_pos m, zero_add]).trans (spell_bit (taken bits step z) bits), Int.emod_eq_of_lt (by omega) (by omega)]; ring, ?_, ih.2⟩
    rcases (by omega : taken bits step z = z / 2 ^ step ∨ taken bits step z = 2 ^ bits - 1) with u | u
    · have lt : z - 2 ^ step * taken bits step z < 2 ^ step := by rw [u]; omega
      have n := steps_none (by omega) more _ f.2.2.2.2.2 (lt.trans_le (two_pow_le f.2.2.1))
      exact .inl ⟨fun k _ => by rw [c k (by omega), n.2], fun k _ => by rw [a _ (by omega), n.1, bit, Int.ediv_eq_zero_of_lt (by omega) (lt.trans_le (two_pow_le (by omega)))]; rfl⟩
    · exact .inr fun k m => by rw [b k (by omega), if_pos m, u]; exact (show ∀ b ≤ 20, ∀ k < b, bit (2 ^ b - 1) k = 1 by decide +kernel) _ (by omega) k m
theorem greedy_zero {σ : ℤ} (h1 : ∀ k, t.bits W e k - t.bits W e 27 = σ * q k) (h2 : ∀ k, 1 - t.bits W e 27 - t.bits W e k = σ * (1 - q k)) : ∀ l first, Greedy q first l → Zero (stepRules t first l) W e
  | [], _, _ => zero_nil
  | (bits, step) :: more, first, g => by
    simp only [stepRules, zero_cons, Ex.val_mul, Ex.val_add, Ex.val_upTo, Ex.val_sub, Cell.val_plane, Ex.val_one, h1, h2, ← mul_sum]
    refine ⟨?_, greedy_zero h1 h2 more _ g.2⟩
    rcases g.1 with z | z
    · rw [sum_eq_zero fun k m => z.1 k (mem_range.1 m), sum_eq_zero fun k m => z.2 k (mem_range.1 m)]; simp
    · rw [sum_eq_zero (f := fun k => 1 - q (first + k)) fun k m => by rw [z k (mem_range.1 m), sub_self]]; simp
theorem stepPlane_bits (x n) : Bits (stepPlane stages x) n := fun k _ => by
  have s : ∀ l z k, stepBit l z k = 0 ∨ stepBit l z k = 1 := fun l => by
    induction l with
    | nil => simp [stepBit]
    | cons a l ih => intro z k; unfold stepBit; split_ifs; exacts [bit_bits _ _ _ k.lt_succ_self, ih ..]
  have p (z) : sizePlane stages z k = 0 ∨ sizePlane stages z k = 1 := by unfold sizePlane; split_ifs; exacts [bit_bits _ _ _ k.lt_succ_self, .inl rfl, s ..]
  have := p x; have := p (-1 - x); unfold stepPlane; omega
theorem steps_fill {x} (h : ∀ k < 42, t.bits W e k = stepPlane stages x k) (hx : |x| < 2 ^ 27) : Zero (stepRules t 28 stages) W e ∧ (stepValue t 28 stages).val W e = x := by
  have g {q z} (h0 h1) (h : ∀ k < 42, q k = sizePlane stages z k) := steps_greedy (q := q) stages 28 z (by decide) h0 h1 (fun k m => by rw [h k (by omega), sizePlane, if_pos m])
    fun k m => by rw [h _ m, sizePlane, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have s := h 27 (by omega); rw [abs_lt] at hx
  simp only [stepPlane] at h s; split_ifs at h s
  · have g := g (q := fun k => 1 - t.bits W e k) (z := -1 - x) (by omega) (by omega) fun k m => by rw [h k m, sub_sub_cancel]
    exact ⟨greedy_zero (σ := -1) (by simp [s, sizePlane]) (by simp [s, sizePlane]) _ _ g.2, by rw [value_minus s, g.1]; ring⟩
  · have g := g (by omega) (by omega) h
    exact ⟨greedy_zero (σ := 1) (by simp [s, sizePlane]) (by simp [s, sizePlane]) _ _ g.2, by rw [value_plus s, g.1]⟩

variable (w : Layer) (half : String) (g : ℕ)
def scaled (gate : ℤ) : ℤ := 96 * gate / (1 + w ("words/" ++ half ++ "times") [g])
def siluForm (x : ℤ) (f : ℕ) : ℤ := w ("words/" ++ half ++ "silu") [g, f, 0] + ∑ k ∈ range 42, w ("words/" ++ half ++ "silu") [g, f, k + 1] * stepPlane stages x k
def silu (x : ℤ) : ℤ := siluForm w half g x 0 * siluForm w half g x 1 + siluForm w half g x 2
def neuronFields (gate up : ℤ) : List (ℕ × ℤ) := singles 42 (stepPlane stages (scaled w half g gate)) [(22, (silu w half g (scaled w half g gate) * up + 2 ^ 21) % 2 ^ 22)]
variable {w half g}
theorem silu_le (hs : ∀ f < 3, 43 * ∑ k ∈ range 43, w ("words/" ++ half ++ "silu") [g, f, k] ^ 2 ≤ ([2 ^ 19, 2 ^ 10, 2 ^ 26].getD f 0) ^ 2) (x) :
    |siluForm w half g x 0| ≤ 2 ^ 126 ∧ |siluForm w half g x 1| ≤ 2 ^ 126 ∧ |silu w half g x| ≤ 2 ^ 126 :=
  have a0 := abs_silu (A := 2 ^ 19) (by norm_num) (stepPlane_bits x 64) (hs 0 (by omega))
  have a1 := abs_silu (A := 2 ^ 10) (by norm_num) (stepPlane_bits x 64) (hs 1 (by omega))
  ⟨a0.trans (by norm_num), a1.trans (by norm_num), (abs_add_le' (abs_mul_le a0 a1) (abs_silu (A := 2 ^ 26) (by norm_num) (stepPlane_bits x 64) (hs 2 (by omega)))).trans (by norm_num)⟩
theorem neurons_fill {B : Batch} {i l} {u j : Ix} {gate : Ex} {G U : ℤ} (hw : W.weights i = w) (hg : u.val e = g) (hl : vals e (B.token ++ [u, j]) = l)
    (h : (∀ n, Bits (planes W ⟨.cell, i, half ++ "neurons"⟩ l) n) ∧ Spells (planes W ⟨.cell, i, half ++ "neurons"⟩ l) 0 (neuronFields w half g G U)) (hG : gate.val W e = G)
    (ha : W ⟨.cell, i, half ++ "a"⟩ l = siluForm w half g (scaled w half g G) 0) (hb : W ⟨.cell, i, half ++ "b"⟩ l = siluForm w half g (scaled w half g G) 1)
    (hs : W ⟨.cell, i, half ++ "s"⟩ l = silu w half g (scaled w half g G)) (hu : W ⟨.cell, i, half ++ "u"⟩ l = U) (hh : W ⟨.cell, i, half ++ "h"⟩ l = neuron w half g G U)
    (divides : 1 + w ("words/" ++ half ++ "times") [g] ∣ 96) (hx : |scaled w half g G| < 2 ^ 27) (hn : |neuron w half g G U| ≤ 2 ^ 94) : (neurons B i half u j gate).own.At W e := by
  obtain ⟨p, s, -⟩ := spells_singles h.2 (stepPlane_bits _ _)
  simp only [zero_add] at p s
  subst hl
  have st := steps_fill (t := cell i (half ++ "neurons") (B.token ++ [u, j])) p hx
  have f (c : ℕ → ℤ) := sum_congr (s₁ := range 42) rfl fun k m => congrArg (c k * ·) (p k (mem_range.1 m))
  refine tab_of h.1 ?_ (whole_of (hh ▸ hn))
  simp only [zero_cons, st.1, st.2, and_true, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_ofNat, Ex.val_one, val_held, val_weight, ixs_cell, val_pow2, Ex.val_upTo, Cell.val_plane, Cell.val_number, bits_cell,
    vals_cons, vals_nil, Ix.val_num, hw, hg, hG, ha, hb, hs, hu, hh, f, s (by omega) (by omega)]
  exact ⟨dvd_eq (Int.mul_ediv_cancel' (divides.mul_right G)).symm, dvd_eq rfl, dvd_eq rfl, dvd_eq rfl,
    dvd_eq (by rw [show neuron w half g G U = (silu w half g (scaled w half g G) * U + 2 ^ 21) / 2 ^ 22 from rfl]; omega)⟩
end KL.Ints
