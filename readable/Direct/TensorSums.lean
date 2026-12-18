-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums over the indices of variables. -/
import Protocol.Tensor
set_option linter.unusedSectionVars false
namespace Readable.Direct
open Finset Function
variable {R : Type} [CommRing R] {f g : (Axis → ℕ) → R} {η ξ : Axis → ℕ} {l l' : Axes} {v : Axis}

/-- The sum of f over all indices of these variables; the others keep theirs. -/
def sumOn : Axes → ((Axis → ℕ) → R) → (Axis → ℕ) → R
  | [], f, η => f η
  | v :: l, f, η => ∑ i ∈ range v.size, sumOn l f (update η v i)
/-- Every variable has an index of its axis. -/
def InRange (η : Axis → ℕ) : Prop := ∀ v, 0 < v.size → η v < v.size
/-- f reads only these variables. -/
def ReadsOnly (f : (Axis → ℕ) → R) (p : Axis → Prop) : Prop := ∀ η ξ, (∀ v, p v → η v = ξ v) → f η = f ξ
/-- These variables get these indices. -/
def assign (η : Axis → ℕ) (given : List (Axis × ℕ)) (v : Axis) : ℕ := (given.lookup v).getD (η v)

theorem InRange.zero : InRange 0 := fun _ h => h
theorem InRange.update (h : InRange η) {i} (hi : i < v.size) : InRange (update η v i) := fun w p => by
  by_cases e : w = v
  · subst e; simpa
  · simpa [e] using h w p
theorem ReadsOnly.mono {p q} (h : ReadsOnly f p) (le : ∀ v, p v → q v) : ReadsOnly f q := fun η ξ e => h η ξ fun v m => e v (le v m)
theorem ReadsOnly.mul {p} (h : ReadsOnly f p) (h' : ReadsOnly g p) : ReadsOnly (fun η => f η * g η) p := fun η ξ e => by simp only [h η ξ e, h' η ξ e]
theorem ReadsOnly.update {p} (h : ReadsOnly f p) (n : ¬ p v) (i) : f (update η v i) = f η :=
  h _ _ fun w m => update_of_ne (by rintro rfl; exact n m) ..
theorem sumOn_congr' (h : ∀ ξ, (∀ v ∈ l, ξ v < v.size) → (∀ v ∉ l, ξ v = η v) → f ξ = g ξ) : sumOn l f η = sumOn l g η := by
  induction l generalizing η with
  | nil => exact h η (by simp) (by simp)
  | cons v l ih =>
    refine sum_congr rfl fun i hi => ih fun ξ a b => h ξ (fun w m => ?_) fun w m => ?_
    · by_cases e : w ∈ l
      · exact a w e
      · obtain rfl : w = v := by simpa [e] using m
        simpa [b w e] using hi
    · simp only [List.mem_cons, not_or] at m; rw [b w m.2, update_of_ne m.1]
theorem sumOn_congr (r : InRange η) (h : ∀ ξ, InRange ξ → (∀ v ∉ l, ξ v = η v) → f ξ = g ξ) : sumOn l f η = sumOn l g η :=
  sumOn_congr' fun ξ a b => h ξ (fun v p => if m : v ∈ l then a v m else b v m ▸ r v p) b
theorem ReadsOnly.sumOn {p} (h : ReadsOnly f p) (l) : ReadsOnly (sumOn l f) fun v => p v ∧ v ∉ l := by
  induction l with
  | nil => exact h.mono (by simp)
  | cons v l ih =>
    refine fun η ξ e => sum_congr rfl fun i _ => ih _ _ fun w m => ?_
    by_cases c : w = v
    · simp [c]
    · simp [c, e w ⟨m.1, by simp [c, m.2]⟩]
theorem sumOn_append : sumOn (l ++ l') f η = sumOn l (sumOn l' f) η := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih => exact sum_congr rfl fun i _ => ih
theorem sumOn_perm (h : l.Perm l') : sumOn l f η = sumOn l' f η := by
  induction h generalizing η with
  | nil => rfl
  | cons v _ ih => exact sum_congr rfl fun i _ => ih
  | swap v w l =>
    by_cases e : v = w
    · rw [e]
    · simp only [sumOn]; rw [sum_comm]; simp only [update_comm e]
  | trans _ _ a b => exact a.trans b
theorem sumOn_same (h : l.Nodup) (h' : l'.Nodup) (e : ∀ v, v ∈ l ↔ v ∈ l') : sumOn l f η = sumOn l' f η :=
  sumOn_perm ((List.perm_ext_iff_of_nodup h h').2 e)
theorem sumOn_add : sumOn l (fun η => f η + g η) η = sumOn l f η + sumOn l g η := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih => simp only [sumOn, ih, sum_add_distrib]
theorem sumOn_zero : sumOn l (fun _ => (0 : R)) η = 0 := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih => simp [sumOn, ih]
theorem sumOn_listSum {α} (xs : List α) (f : α → (Axis → ℕ) → R) :
    sumOn l (fun η => (xs.map (f · η)).sum) η = (xs.map fun x => sumOn l (f x) η).sum := by
  induction xs with
  | nil => simp [sumOn_zero]
  | cons x xs ih => simp [sumOn_add, ih]
theorem sumOn_sum {α} (s : Finset α) (f : α → (Axis → ℕ) → R) : sumOn l (fun η => ∑ x ∈ s, f x η) η = ∑ x ∈ s, sumOn l (f x) η := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih => simp only [sumOn, ih]; rw [sum_comm]
theorem sumOn_mul (h : ReadsOnly g (· ∉ l)) : sumOn l (fun η => g η * f η) η = g η * sumOn l f η := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih => simp only [sumOn, ih (h.mono fun w m c => m (List.mem_cons_of_mem _ c)), h.update (v := v) (by simp), mul_sum]
theorem sumOn_smul (c : R) : sumOn l (fun η => c * f η) η = c * sumOn l f η := sumOn_mul (g := fun _ => c) fun _ _ _ => rfl
theorem sumOn_const (h : ReadsOnly f (· ∉ l)) : sumOn l f η = volume l * f η := by
  induction l generalizing η with
  | nil => simp [sumOn, volume]
  | cons v l ih =>
    simp [sumOn, ih (h.mono fun w m c => m (List.mem_cons_of_mem _ c)), h.update (v := v) (by simp), volume, mul_assoc]
/-- Variables with a single index don't count. -/
theorem sumOn_filter (r : InRange η) (p : Axis → Bool) (h : ∀ v ∈ l, p v = false → v.size = 1) : sumOn (l.filter p) f η = sumOn l f η := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih =>
    have ih := fun {η} r => ih (η := η) r fun w m => h w (List.mem_cons_of_mem _ m)
    cases e : p v
    · have s := h v (by simp) e; have : η v = 0 := by have := r v (by omega); omega
      simp [e, sumOn, s, ih r, ← this]
    · simp only [List.filter_cons, e, if_true, sumOn]; exact sum_congr rfl fun i hi => ih (r.update (mem_range.1 hi))
/-- Lists that have the same variables with several indices, each once. -/
theorem sumOn_live (r : InRange η) (h : (l.filter (·.size ≠ 1)).Nodup) (h' : (l'.filter (·.size ≠ 1)).Nodup)
    (e : ∀ v, v.size ≠ 1 → (v ∈ l ↔ v ∈ l')) : sumOn l f η = sumOn l' f η := by
  rw [← sumOn_filter r (·.size ≠ 1) (by simp), ← sumOn_filter (l := l') r (·.size ≠ 1) (by simp)]
  exact sumOn_same h h' fun v => by simpa using e v
/-- New names for the variables that f reads. A summed variable shares its new name with no other. -/
theorem sumOn_rename {p} (σ : Axis → Axis) (h : ReadsOnly f p) (size : ∀ v ∈ l, (σ v).size = v.size)
    (inj : ∀ v ∈ l, ∀ w, p w → σ w = σ v → w = v) : sumOn (l.map σ) (fun η => f (η ∘ σ)) η = sumOn l f (η ∘ σ) := by
  induction l generalizing η with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map, sumOn, size v (by simp)]
    refine sum_congr rfl fun i _ => (ih (fun w m => size w (by simp [m])) fun w m => inj w (by simp [m])).trans (h.sumOn l _ _ fun w m => ?_)
    by_cases e : w = v
    · simp [e]
    · simp [e, update_of_ne (mt (inj v (by simp) w m.1) e)]
/-- A sum with a single term. -/
theorem sumOn_single (h : l.Nodup) (σ : Axis → ℕ) (r : ∀ v ∈ l, σ v < v.size) :
    sumOn l (fun ξ => if ∀ v ∈ l, ξ v = σ v then f ξ else 0) η = f fun v => if v ∈ l then σ v else η v := by
  induction l generalizing η with
  | nil => simp [sumOn]
  | cons v l ih =>
    obtain ⟨n, h⟩ := List.nodup_cons.1 h
    rw [sumOn, sum_eq_single_of_mem (σ v) (mem_range.2 (r v (by simp)))]
    · rw [sumOn_congr' (g := fun ξ => if ∀ v ∈ l, ξ v = σ v then f ξ else 0) fun ξ _ b => by simp [b v n],
        ih h fun w m => r w (by simp [m])]
      congr; funext w; by_cases e : w = v <;> simp [e, n]
    · intro i _ ne; rw [sumOn_congr' (g := fun _ => 0) fun ξ _ b => by simp [b v n, ne], sumOn_zero]
end Readable.Direct
