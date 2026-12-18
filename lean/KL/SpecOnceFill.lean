-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecOnceFill.lean: the one-time program's honest advice. -/
import KL.SpecOnce
import KL.SpecTotal
namespace KL.Spec
open Finset Function Nemotron
variable {i : ℕ} {w : String → List ℕ → ℤ}
theorem sum_limbs (x : ℤ) (n) : ∑ k ∈ range n, 128 ^ k * (x / 128 ^ k % 128) = x % 128 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : (0 : ℤ) < 128 ^ n := by positivity
    have := Int.emod_nonneg x p.ne'; have := Int.emod_lt_of_pos x p
    have := mul_le_mul_of_nonneg_left (show x / 128 ^ n % 128 ≤ 127 by omega) p.le; have := mul_nonneg p.le (show 0 ≤ x / 128 ^ n % 128 by omega)
    rw [sum_range_succ, ih, pow_succ]
    exact (floor_eq (q := x / 128 ^ n / 128) (by linear_combination -Int.mul_ediv_add_emod x (128 ^ n) - 128 ^ n * Int.mul_ediv_add_emod (x / 128 ^ n) 128) (by omega) (by omega)).2.symm
/-- Limbs that spell a number which depends on these axes alone. -/
theorem fill_limbs (key : String) (vs : List Var) (n : ℕ) (F : Env → ℤ) (hv : ∀ e e', (∀ v ∈ vs, e v = e' v) → F e = F e') (h : ∀ e, Ok e → 0 ≤ F e ∧ F e < 128 ^ n) :
    Fills (KeyedAt i [key]) fun W => (∀ l, 0 ≤ W ⟨.cell, i, key⟩ l ∧ W ⟨.cell, i, key⟩ l ≤ 127) ∧
      ∀ e, Ok e → (Ex.upTo n fun k => .num (128 ^ k) * .leaf ⟨.cell, i, key⟩ (.num k :: each vs)).val W e = F e := by
  obtain ⟨f, rfl⟩ := (factorsThrough_iff (f := fun e : Env => vs.map e) F).1 fun e e' q => hv e e' (List.map_inj_left.1 q)
  refine (Fills.tensor key fun l => f l.tail / 128 ^ l.headD 0 % 128).imp fun W a => ?_
  have a (l) := a l (abs_le.2 (by omega))
  exact ⟨fun l => by rw [a]; omega, fun e he => by simpa [a, sum_limbs] using Int.emod_eq_of_lt (h e he).1 (h e he).2⟩
theorem fill_room (key : String) (vs : List Var) (n : ℕ) (F : Env → ℤ) (hv : ∀ e e', (∀ v ∈ vs, e v = e' v) → F e = F e') (h : ∀ e, Ok e → 0 ≤ F e ∧ F e < 128 ^ n) :
    Fills (KeyedAt i [key]) fun W => ∀ a : Ex, (∀ e, Ok e → a.val W e = F e) → (room ⟨.cell, i, key⟩ vs n a).Hold W := (fill_limbs key vs n F hv h).imp fun _ p _ q e he =>
  ⟨List.forall_mem_singleton.2 (by rw [Ex.val_sub, p.2 e he, q e he, sub_self]; exact dvd_zero _), nofun, List.forall_mem_singleton.2 (p.1 _)⟩
def Range.keys (r : Range) : List String := if r.limbs = 0 then [] else [r.key ++ "/limbs0", r.key ++ "/limbs1"]
theorem Range.fill {r : Range} (h : r.Holds w) (fits : r.limbs = 0 ∨ r.most - r.least < 128 ^ r.limbs) : Fills (KeyedAt i r.keys) fun W => W.weights i = w → (r.rules i).Hold W := by
  have h {e} (he : Ok e) := h _ (Ok.tops he r.axes)
  simp only [Range.keys, Range.rules]
  split_ifs with c
  · exact .none fun W q e he => ⟨nofun, nofun, List.forall_mem_singleton.2 (by simpa [← q, World.weights] using h he)⟩
  refine ((fill_room _ r.axes r.limbs (fun e => w r.key (r.axes.map e) - r.least) (fun e e' q => by rw [List.map_congr_left q]) fun e he => by have := h he; omega).appendAt
    (fill_room _ r.axes r.limbs (fun e => r.most - w r.key (r.axes.map e)) (fun e e' q => by rw [List.map_congr_left q]) fun e he => by have := h he; omega) (by simp)).imp fun W a q => .all ?_
  simp only [List.forall_mem_cons]
  exact ⟨a.1 _ (by simp [← q, World.weights]), a.2 _ (by simp [← q, World.weights]), nofun⟩
end KL.Spec
