-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SpecHalved.lean: counts on some axes as digits of one number, whose squares add up (functions/ends/limits.py, halving). -/
import KL.SpecLimits
import KL.SpecOnce
namespace KL.Spec
open Finset Function
variable {W : World} {e e' : Env} {vs ws : List Var} {f g : Env → ℤ}
def summed : List Var → (Env → ℤ) → Env → ℤ | [], f, e => f e | v :: vs, f, e => ∑ j ∈ range (v.top + 1), summed vs f (update e v j)
theorem val_sums {x : Ex} : (x.sums vs).val W e = summed vs (x.val W) e := by induction vs generalizing e <;> simp [summed, *]
theorem summed_rel {P : Env → Prop} {R : ℤ → ℤ → Prop} (add : ∀ n (a b : ℕ → ℤ), (∀ j < n, R (a j) (b j)) → R (∑ j ∈ range n, a j) (∑ j ∈ range n, b j)) (k : ∀ e, P e → ∀ v ∈ vs, ∀ j ≤ v.top, P (update e v j))
    (h : ∀ e, P e → R (f e) (g e)) (p : P e) : R (summed vs f e) (summed vs g e) := by
  induction vs generalizing e with
  | nil => exact h e p
  | cons v vs ih => exact add _ _ _ fun j m => ih (fun e p u x => k e p u (.tail _ x)) (k e p v (.head _) j (Nat.le_of_lt_succ m))
theorem summed_local (h : ∀ e e', (∀ v ∈ vs ++ ws, e v = e' v) → f e = f e') (k : ∀ v ∈ ws, e v = e' v) : summed vs f e = summed vs f e' := by
  induction vs generalizing ws e e' with
  | nil => exact h _ _ k
  | cons u vs ih =>
    refine sum_congr rfl fun j _ => ih (ws := u :: ws) (fun e e' x => h e e' fun v m => x v (by simp at m ⊢; tauto)) fun v m => ?_
    by_cases c : v = u; · simp [c]
    simp [update_of_ne c, k v ((List.mem_cons.1 m).resolve_left c)]
/-- An entry's axes, and the order in which they may become digits. -/
structure Tally where
  (groups : List (List Var)) (order : List Var) (base : ℕ)
namespace Tally
variable (H : Tally)
def digits : List Var := H.order.foldl (fun d v => if H.base ^ volume (tops (d ++ [v])) < 2 ^ 47 then d ++ [v] else d) []
def others : List Var := H.groups.flatten.filter (· ∉ H.digits)
def ixs : List Ix := H.groups.map .on
def full (c : Ex) : Ex := let y := (Ex.upTo (volume (tops H.digits)) (fun j => .tie (radix H.digits) (num j) * .num (H.base ^ j)) * c).sums H.digits; (y * y).sums H.others
def mark (c : Ex) : Ex := if H.base = 1 then 0 else H.full c
/-- The mark of these counts, by entry. -/
def of (c : List ℕ → ℤ) : ℤ := summed H.others (fun e => summed H.digits (fun e => H.base ^ (radix H.digits).val e * c (vals e H.ixs)) e ^ 2) 0
def most : ℤ := H.of fun _ => H.base - 1
variable {H}
theorem val_full {P : Env → Prop} {x : Ex} {c : List ℕ → ℤ} (ok : ∀ e, P e → Ok e) (k : ∀ e, P e → ∀ v ∈ H.digits ++ H.others, ∀ j ≤ v.top, P (update e v j)) (h : ∀ e, P e → x.val W e = c (vals e H.ixs) ∧ |c (vals e H.ixs)| ≤ H.base - 1) (p : P e) :
    (H.full x).val W e = H.of c ∧ 0 ≤ H.of c ∧ H.of c ≤ H.most := by
  have kd e p v m := k e p v (List.mem_append_left _ m); have ko e p v m := k e p v (List.mem_append_right _ m)
  have move (c : List ℕ → ℤ) : summed H.others (fun e => summed H.digits (fun e => H.base ^ (radix H.digits).val e * c (vals e H.ixs)) e ^ 2) e = H.of c := summed_local (ws := []) (fun e e' x => congrArg (· ^ 2) (summed_local (ws := H.others) (fun e e' x => by
    have all (v) (m : v ∈ H.groups.flatten) : e v = e' v := x v (List.mem_append.2 ((em _).imp_right fun n => List.mem_filter.2 ⟨m, decide_eq_true n⟩))
    have r {l : List Var} (h : ∀ v ∈ l, e v = e' v) : (radix l).val e = (radix l).val e' := by induction l <;> simp_all
    rw [r fun v m => x v (List.mem_append_left _ m), ixs, vals, vals, List.map_map, List.map_map, List.map_congr_left (f := Ix.val e ∘ .on) (g := Ix.val e' ∘ .on) fun g m => r fun v n => all v (List.mem_flatten.2 ⟨g, m, n⟩)]) (by simpa using x))) nofun
  rw [most, ← move, ← move, full, val_sums]
  refine ⟨summed_rel (R := Eq) (fun _ _ _ h => sum_congr rfl fun j m => h j (mem_range.1 m)) ko (fun e p => ?_) p, (summed_rel (R := fun a b => 0 ≤ a ∧ a ≤ b) (fun _ _ _ h => ⟨sum_nonneg fun j m => (h j (mem_range.1 m)).1, sum_le_sum fun j m => (h j (mem_range.1 m)).2⟩) ko (fun e p => ⟨sq_nonneg _, sq_le_sq' ?_ ?_⟩) p)⟩
  · rw [Ex.val_mul, ← sq, val_sums]; refine congrArg (· ^ 2) (summed_rel (R := Eq) (fun _ _ _ h => sum_congr rfl fun j m => h j (mem_range.1 m)) kd (fun e p => ?_) p)
    rw [Ex.val_mul, (h e p).1, Ex.val_upTo, sum_eq_single_of_mem _ (mem_range.2 (radix_lt (ok e p) _)) fun j _ n => by simp [n.symm]]; simp
  all_goals
    have := abs_le.1 (summed_rel (vs := H.digits) (f := fun e => H.base ^ (radix H.digits).val e * c (vals e H.ixs)) (g := fun e => H.base ^ (radix H.digits).val e * (H.base - 1)) (R := fun a b => |a| ≤ b)
      (fun _ _ _ h => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j m => h j (mem_range.1 m))) kd (fun e p => by rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left (h e p).2 (by positivity)) p)
  exacts [this.1, this.2]
theorem val_mark {P : Env → Prop} {x : Ex} {c : List ℕ → ℤ} (ok : ∀ e, P e → Ok e) (k : ∀ e, P e → ∀ v ∈ H.digits ++ H.others, ∀ j ≤ v.top, P (update e v j)) (h : ∀ e, P e → x.val W e = c (vals e H.ixs) ∧ |c (vals e H.ixs)| ≤ H.base - 1) (p : P e) :
    (H.mark x).val W e = H.of c ∧ 0 ≤ H.of c ∧ H.of c ≤ H.most := by
  have y := val_full ok k h p; rw [mark]; split; swap; · exact y
  have z (vs e) : summed vs (fun _ => 0) e = 0 := by induction vs generalizing e <;> simp [summed, *]
  exact ⟨le_antisymm y.2.1 (y.2.2.trans_eq (by simp [most, of, z, *])), y.2⟩
end Tally
/-- A table's slots are the largest run of axes that fits the rows; digits begin with the last. -/
def laidOrder (vs : List Var) (width rows : ℕ) : List Var := let n := vs.length; let size (q : ℕ × ℕ) := volume (tops (vs.extract q.1 q.2))
  let runs := [n, n - 1].flatMap fun j => ((List.range (j + 1)).map (·, j)).filter (size · * width ≤ rows)
  let q := runs.foldl (fun b q => if size b < size q then q else b) (runs.headD (n, n)); (vs.take q.1 ++ vs.drop q.2 ++ vs.extract q.1 q.2).reverse
end KL.Spec
