-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemFormat.lean: the one-time rules force the format of Nemotron's weights. -/
import KL.NemKit
namespace KL.Nemotron
open Finset Function Spec Axis
variable {W : World} {e : Env} {w : Layer} {i : ℕ} {r : Weight} {L : List Weight}
theorem map_le (he : Ok e) : ∀ vs : List Var, List.Forall₂ (· ≤ ·) (vs.map e) (tops vs) | [] => .nil | v :: vs => .cons (he v) (map_le he vs)
theorem sumOver_ok {f g : Env → ℤ} (h : ∀ e, Ok e → f e = g e) : ∀ vs {e}, Ok e → sumOver vs f e = sumOver vs g e
  | [], _, he => h _ he
  | _ :: vs, _, he => sum_congr rfl fun _ hi => sumOver_ok h vs (ok_at he hi)
def Weight.fits (L : List Weight) (r : Weight) : Bound → Bool
  | .none => true
  | .length most n => n ≤ 17 ∧ |most| ≤ 2 ^ 40
  | .total most n m k => n ≤ 17 ∧ |most| ≤ 2 ^ 40 ∧ m ≤ 4 ∧ k.all fun k => ∃ q ∈ L, q.key = k ∧ q.range.axes = r.lines
def Weight.ok (L : List Weight) (r : Weight) : Bool := r.range.ok ∧ |r.least| ≤ 2 ^ 24 ∧ |r.most| ≤ 2 ^ 24 ∧ volume (tops r.line) ≤ 2 ^ 15 ∧ r.fits L r.bound
theorem bounded_of (ok : ∀ r ∈ L, r.ok L) (R : ∀ r ∈ L, r.range.Holds (W.weights i)) (h : ∀ r ∈ L, (r.boundRules i r.bound).Hold W) : ∀ r ∈ L, r.Holds (W.weights i) := by
  simp only [Weight.ok, decide_eq_true_eq] at ok
  have A (r) (m : r ∈ L) (e) (he : Ok e) : |W.weights i r.key (r.range.axes.map e)| ≤ 2 ^ 24 := (R r m).abs (map_le he _) ⟨(abs_le.1 (ok r m).2.1).1, (abs_le.1 (ok r m).2.2.1).2⟩
  refine fun r m => ⟨R r m, fun e he => ?_⟩
  obtain ⟨o, -, -, v, b⟩ := ok r m
  have H := h r m
  simp only [Range.ok, decide_eq_true_eq] at o
  have n : ∀ v ∈ r.lines, v.name ≠ 26 := fun v m => o.2.1 v (List.mem_append_left _ m)
  have l (e) : (r.leaf i).val W e = W.weights i r.key (r.range.axes.map e) := by simp [Weight.leaf, World.weights]
  generalize r.bound = x at b H
  rcases x with _ | ⟨most, k⟩ | ⟨most, k, j, s⟩ <;> simp only [decide_eq_true_eq, Weight.fits, Weight.boundRules, Weight.Bounded] at b H ⊢
  · have := room_nonneg H n b.1 he
    have c := abs_sumOver (fun e he => abs_mul_le (A r m e he) (A r m e he)) r.line he
    have d := abs_mul_le b.2 b.2
    rw [Ex.val_sub, val_sums, sumOver_ok (fun e _ => by rw [Ex.val_mul, l]) _ he] at this
    simp only [sq, Ex.val_num, abs_le] at *; omega
  · have z (e) (he : Ok e) : (r.sizes i j).val W e = |W.weights i r.key (r.range.axes.map e)| := by
      have G := H.of_all (.head _)
      have hk (k) (hk : k < j) : 0 ≤ W (r.advice i 0) (k :: r.range.axes.map e) ∧ W (r.advice i 0) (k :: r.range.axes.map e) ≤ 127 := by
        have := (G _ (he.update (v := limb j) (i := k) (by simp; omega))).within _ (.head _)
        simp only [vals_each, List.map_cons, update_self] at this
        rwa [List.map_congr_left fun v m => update_other (by simpa using o.2.1 v m)] at this
      have s0 : 0 ≤ (r.sizes i j).val W e := by simpa [Weight.sizes] using sum_nonneg fun k m => mul_nonneg (by positivity : (0 : ℤ) ≤ 128 ^ k) (hk k (mem_range.1 m)).1
      have s1 : |(r.sizes i j).val W e| ≤ j * (128 ^ 3 * 127) := by
        simpa only [Weight.sizes, Ex.val_upTo, Ex.val_mul, Ex.val_num, Ex.val_leaf, vals_cons, Ix.val_num, vals_each] using abs_sum_le (n := j) (A := 128 ^ 3 * 127) (f := fun k => 128 ^ k * W (r.advice i 0) (k :: r.range.axes.map e)) fun k m =>
          abs_mul_le (by rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) (by have := hk k m; rw [abs_le]; omega)
      have s2 : |(r.sizes i j).val W e| ≤ 2 ^ 30 := by omega
      have c := abs_le.1 (abs_mul_le s2 s2); have d := abs_le.1 (abs_mul_le (A r m e he) (A r m e he))
      have := zero_of_le ((G e he).zero _ (.head _))
      simp only [Ex.val_sub, Ex.val_mul, l] at this
      rw [← abs_of_nonneg s0]; exact abs_eq_iff_mul_self_eq.2 (by omega)
    have c : (r.scaleEx i s).val W e = r.scale (W.weights i) e s ∧ |r.scale (W.weights i) e s| ≤ 2 ^ 24 := by
      cases s with
      | none => exact ⟨rfl, by simp [Weight.scale]⟩
      | some s =>
        obtain ⟨q, mq, rfl, a⟩ := by simpa using b.2.2.2
        exact ⟨by simp [Weight.scaleEx, Weight.scale, World.weights], by rw [Weight.scale, ← a]; exact A q mq e he⟩
    have d := abs_mul_le ((abs_sumOver (fun e he => (abs_abs _).trans_le (A r m e he)) r.line he).trans (show _ ≤ 2 ^ 39 by omega)) c.2
    have p := room_nonneg (H.of_all (.tail _ (.head _))) n b.1 he
    have q := room_nonneg (H.of_all (.tail _ (.tail _ (.head _)))) n b.1 he
    simp only [Ex.val_sub, Ex.val_mul, Ex.val_num, val_sums, sumOver_ok z _ he, c.1] at p q
    rw [abs_le] at p q d; have := abs_le.1 b.2.1; omega
end KL.Nemotron
