-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Arithmetic on forms by merging sorted lists. -/
import Protocol.Floats.Site
import Protocol.Rows
namespace Readable.Kernel
open List
abbrev Coefs := List (ℕ × ℚ)
def total (l : Coefs) (p : ℕ) : ℚ := ((l.filter (·.1 = p)).map (·.2)).sum
@[simp] theorem total_cons (q) (l : Coefs) (p) : total (q :: l) p = (if q.1 = p then q.2 else 0) + total l p := by unfold total; by_cases q.1 = p <;> simp [*]
/-- The planes ascend from low on and stay under w. -/
def ascends (w : ℕ) : Coefs → ℕ → Bool | [], _ => true | q :: l, low => low ≤ q.1 && q.1 < w && ascends w l (q.1 + 1)
theorem total_below {w p} : ∀ {l low}, ascends w l low → p < low → total l p = 0
  | [], _, _, _ => rfl
  | q :: l, _, h, k => by simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at h; rw [total_cons, if_neg (by omega), total_below h.2 (by omega), add_zero]
theorem coef_eq {w p} : ∀ {l low}, ascends w l low → (l.lookup p).getD 0 = total l p
  | [], _, _ => rfl
  | q :: l, _, h => by
    simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at h; rw [total_cons, lookup_cons]
    by_cases e : q.1 = p; · simp [e, total_below h.2 (show p < q.1 + 1 by omega)]
    simp [e, beq_false_of_ne (Ne.symm e), coef_eq h.2]
theorem listed {w} : ∀ n low (l : Coefs), low + n = w → ascends w l low → ((range' low n).map fun p => (p, total l p)).filter (·.2 ≠ 0) = l.filter (·.2 ≠ 0)
  | _, _, [], _, _ => filter_eq_nil_iff.2 fun q m => by obtain ⟨_, -, rfl⟩ := mem_map.1 m; simp [total]
  | 0, _, q :: l, _, h => by simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at h; omega
  | n + 1, low, q :: l, e, h => by
    have k := h; simp only [ascends, Bool.and_eq_true, decide_eq_true_eq] at k; rw [range'_succ, map_cons, filter_cons]
    by_cases u : q.1 = low
    · rw [filter_cons, ← listed n (low + 1) l (by omega) (u ▸ k.2), map_congr_left (g := fun p => (p, total l p)) fun p m => by rw [total_cons, if_neg (by simp at m; omega), zero_add],
        total_cons, if_pos u, total_below k.2 (by omega), add_zero, ← u]
    · have a : ascends w (q :: l) (low + 1) := by simp [ascends, k]; omega
      rw [total_below a (by omega), ← listed n _ _ (by omega) a]; simp
def into (q : ℕ × ℚ) (rest : Coefs → Coefs) : Coefs → Coefs
  | [] => q :: rest [] | r :: l => if q.1 < r.1 then q :: rest (r :: l) else if q.1 = r.1 then (q.1, q.2 + r.2) :: rest l else r :: into q rest l
def merged : Coefs → Coefs → Coefs | [] => fun l => l | q :: l => into q (merged l)
theorem total_merged (p) : ∀ a b, total (merged a b) p = total a p + total b p
  | [], _ => (zero_add _).symm
  | q :: a, b => by
    rw [merged]; induction b with
    | nil => simp [into, total_merged p a, add_assoc]
    | cons r b ih => rw [into]; split_ifs <;> simp only [total_cons, total_merged p a, ih] <;> grind
def formBy (t : Grid) (l : Coefs) (const : ℚ) (other : Tensor) : Tensor := if ascends t.table.width l 0 then
  ({ id := t.table.id, name := t.table.name, axes := t.axes, kind := .form t ⟨l.filter (·.2 ≠ 0), const⟩, reads := [t.table.id], masks := t.masks } : Atom) else other
def slowly := @Grid.form
variable (t : Grid) (f g : Form) (c d : ℚ)
theorem form_by {l coef} (h : ascends t.table.width l 0 → coef = total l) : t.form coef c = formBy t l c (slowly t coef c) := by
  unfold formBy; split; swap; rfl
  rw [h ‹_›, Grid.form, range_eq_range', listed _ _ _ (zero_add _) ‹_›]
theorem form_same : t.form f.coef c = formBy t f.coefs c (slowly t f.coef c) := form_by _ _ fun h => funext fun _ => coef_eq h
theorem form_add : t.form (fun p => f.coef p + g.coef p) c = let s := slowly t (fun p => f.coef p + g.coef p) c
    cond (ascends t.table.width f.coefs 0 && ascends t.table.width g.coefs 0) (formBy t (merged f.coefs g.coefs) c s) s := by
  cases h : _ && _; rfl
  exact form_by _ _ fun _ => funext fun p => by rw [Bool.and_eq_true] at h; rw [total_merged, ← coef_eq h.1, ← coef_eq h.2]; rfl
theorem form_mul : t.form (fun p => d * f.coef p) c = formBy t (f.coefs.map fun q => (q.1, d * q.2)) c (slowly t (fun p => d * f.coef p) c) :=
  form_by _ _ fun h => funext fun p => by
    rw [← coef_eq h, Form.coef]; clear h; induction f.coefs with | nil => simp | cons q l ih => rw [map_cons, lookup_cons, lookup_cons]; cases p == q.1 <;> simp [ih]
theorem form_at (first : ℕ) (ks : List (ℕ × ℤ)) : t.form (fun p => ((ks.filter (first + ·.1 = p)).map fun q => (q.2 : ℚ)).sum) c =
    formBy t (ks.foldr (fun q => merged [(first + q.1, q.2)]) []) c (slowly t (fun p => ((ks.filter (first + ·.1 = p)).map fun q => (q.2 : ℚ)).sum) c) :=
  form_by _ _ fun h => funext fun p => by
    clear h; induction ks with | nil => rfl | cons q l ih => rw [foldr_cons, total_merged, ← ih, filter_cons]; by_cases first + q.1 = p <;> simp [*, total]
def wholly := @Form.whole
theorem form_whole {w} : f.whole w = cond (ascends w f.coefs 0) (f.const.num, (f.coefs.filter (·.2 ≠ 0)).map fun q => (q.1, q.2.num)) (wholly f w) := by
  cases h : ascends ..; rfl
  rw [cond_true, ← listed w 0 _ (zero_add _) h, Form.whole, range_eq_range', filter_map, filter_map, map_map]
  simp only [Function.comp_def, ← coef_eq h, ne_eq, Rat.num_eq_zero, Form.coef]
end Readable.Kernel
