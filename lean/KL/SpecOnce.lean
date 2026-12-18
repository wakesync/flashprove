-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecOnce.lean: the one-time program's ranges and rooms (plan/once.py). -/
import KL.SpecTiles
namespace KL.Spec
open Finset Function Nemotron

def Ex.upTo (n : ℕ) (f : ℕ → Ex) : Ex := .total ((List.range n).map f)
@[simp] theorem Ex.val_upTo {W e} (n f) : (Ex.upTo n f).val W e = ∑ k ∈ range n, (f k).val W e := by
  rw [Ex.upTo, Ex.val_total, List.map_map]; rfl
/-- No entry is negative: it is spelled by so many limbs of seven bits. -/
def room (advice : Nm) (vs : List Var) (limbs : ℕ) (a : Ex) : Rules where
  zero := [a - .upTo limbs fun k => .num (128 ^ k) * .leaf advice (.num k :: each vs)]
  within := [(advice, each (Axis.limb limbs :: vs), 0, 127)]
/-- Weights within a range. Without limbs it is shown as a set. -/
structure Range where
  key : String
  axes : List Var
  (least most : ℤ)
  limbs : ℕ := 0
def Range.rules (i : ℕ) (r : Range) : Rules :=
  let w : Nm := ⟨.weight, i, r.key⟩
  if r.limbs = 0 then {within := [(w, each r.axes, r.least, r.most)]} else .all [
    room ⟨.cell, i, r.key ++ "/limbs0"⟩ r.axes r.limbs (.leaf w (each r.axes) - .num r.least),
    room ⟨.cell, i, r.key ++ "/limbs1"⟩ r.axes r.limbs (.num r.most - .leaf w (each r.axes))]
def Range.Holds (r : Range) (w : String → List ℕ → ℤ) : Prop := ∀ l, List.Forall₂ (· ≤ ·) l (tops r.axes) → r.least ≤ w r.key l ∧ w r.key l ≤ r.most
def Range.ok (r : Range) : Bool := r.axes.Nodup ∧ (∀ v ∈ r.axes, v.name ≠ 26) ∧ r.limbs ≤ 17 ∧ |r.least| ≤ 2 ^ 120 ∧ |r.most| ≤ 2 ^ 120

variable {W : World} {e : Env}
theorem room_spelled {advice vs limbs a} (h : (room advice vs limbs a).Hold W) (hv : ∀ v ∈ vs, v.name ≠ 26) (hl : limbs ≤ 17) (he : Ok e) :
    ∃ x, 0 ≤ x ∧ x ≤ 2 ^ 124 ∧ prime ∣ a.val W e - x := by
  have hk (k) (hk : k < limbs) : 0 ≤ W advice (k :: vs.map e) ∧ W advice (k :: vs.map e) ≤ 127 := by
    have := (h _ (he.update (v := Axis.limb limbs) (i := k) (by simp; omega))).within _ (.head _)
    simp only [vals_each, List.map_cons, update_self] at this
    rwa [List.map_congr_left fun v m => update_other (by simpa using hv v m)] at this
  refine ⟨∑ k ∈ range limbs, 128 ^ k * W advice (k :: vs.map e), sum_nonneg fun k m => mul_nonneg (by positivity) (hk k (mem_range.1 m)).1, ?_, by simpa using (h e he).zero _ (.head _)⟩
  have := abs_sum_le (n := limbs) (A := 128 ^ 16 * 127) (f := fun k => 128 ^ k * W advice (k :: vs.map e)) fun k m =>
    abs_mul_le (by rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) (by have := hk k m; rw [abs_le]; omega)
  rw [abs_le] at this; omega
theorem room_nonneg {advice vs limbs a} (h : (room advice vs limbs a).Hold W) (hv : ∀ v ∈ vs, v.name ≠ 26) (hl : limbs ≤ 17) (he : Ok e)
    (ha : |a.val W e| ≤ 2 ^ 127 + 2 ^ 120) : 0 ≤ a.val W e := by
  obtain ⟨x, h0, h1, h2⟩ := room_spelled h hv hl he
  have := zero_of_small h2 (by rw [abs_le] at ha; rw [abs_lt, prime_val]; omega)
  omega
/-- Every index of a shape is reached. -/
theorem exists_env : ∀ {vs : List Var} {l : List ℕ}, vs.Nodup → List.Forall₂ (· ≤ ·) l (tops vs) → ∃ e, Ok e ∧ vs.map e = l
  | [], _, _, .nil => ⟨_, ok_zero, rfl⟩
  | v :: vs, i :: _, hn, .cons hi h => by
    obtain ⟨e, he, rfl⟩ := exists_env hn.of_cons h
    exact ⟨_, he.update hi, by
      rw [List.map_cons, update_self, List.map_congr_left fun u m => update_of_ne (ne_of_mem_of_not_mem m (List.nodup_cons.1 hn).1) ..]⟩
theorem Range.holds {r : Range} {i D} (ok : r.ok) (hW : Based D W) (h : (r.rules i).Hold W) : r.Holds (W.weights i) := fun l hl => by
  simp only [Range.ok, decide_eq_true_eq, abs_le] at ok
  obtain ⟨e, he, rfl⟩ := exists_env ok.1 hl
  have s := hW.small ⟨.weight, i, r.key⟩ (r.axes.map e)
  have s' := le_abs_self (W ⟨.weight, i, r.key⟩ (r.axes.map e))
  have s'' := neg_abs_le (W ⟨.weight, i, r.key⟩ (r.axes.map e))
  rw [prime_val] at s
  simp only [Range.rules] at h
  split_ifs at h
  · simpa [World.weights] using (h e he).within _ (.head _)
  · have a := room_nonneg (h.of_all (.head _)) ok.2.1 ok.2.2.1 he (by simp only [Ex.val_sub, Ex.val_leaf, vals_each, Ex.val_num, abs_le]; omega)
    have b := room_nonneg (h.of_all (.tail _ (.head _))) ok.2.1 ok.2.2.1 he (by simp only [Ex.val_sub, Ex.val_leaf, vals_each, Ex.val_num, abs_le]; omega)
    simp only [Ex.val_sub, Ex.val_leaf, vals_each, Ex.val_num] at a b
    exact ⟨by simp only [World.weights]; omega, by simp only [World.weights]; omega⟩
theorem Range.Holds.abs {r : Range} {w} (h : r.Holds w) {l} (hl : List.Forall₂ (· ≤ ·) l (tops r.axes)) {A : ℤ} (hA : -A ≤ r.least ∧ r.most ≤ A) : |w r.key l| ≤ A := by
  have := h l hl; rw [abs_le]; omega
end KL.Spec
