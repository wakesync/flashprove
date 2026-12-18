-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Values that are affine in each vector of coins. -/
import Direct.Tree
import Direct.Match
noncomputable section
namespace Readable.Direct
open KL Finset Function
abbrev Vectors := Axis → ℕ → F
def Affine (n : ℕ) (f : (ℕ → F) → F) : Prop := ∃ (c : F) (a : ℕ → F), ∀ v, f v = c + ∑ i ∈ range n, v i * a i
variable {n : ℕ} {f g : (ℕ → F) → F}
theorem Affine.const (c) : Affine n fun _ => c := ⟨c, 0, by simp⟩
theorem Affine.add (h : Affine n f) (h' : Affine n g) : Affine n fun v => f v + g v := by
  obtain ⟨⟨c, a, x⟩, d, b, y⟩ := And.intro h h'; exact ⟨c + d, a + b, fun v => by simp [x, y, mul_add, sum_add_distrib]; ring⟩
theorem Affine.mul (h : Affine n f) (d) : Affine n fun v => f v * d := by
  obtain ⟨c, a, x⟩ := h; exact ⟨c * d, (a · * d), fun v => by simp [x, add_mul, sum_mul, mul_assoc]⟩
theorem Affine.entry {i} (h : i < n) : Affine n (· i) := ⟨0, Pi.single i 1, fun v => by simp [Pi.single_apply, h]⟩
theorem Affine.sum {f : ℕ → (ℕ → F) → F} {m} (h : ∀ i < m, Affine n (f i)) : Affine n fun v => ∑ i ∈ range m, f i v := by
  induction m with
  | zero => exact .const 0
  | succ m ih => simp only [sum_range_succ]; exact (ih fun i x => h i (by omega)).add (h m (by omega))
theorem Affine.sumOn {f : (ℕ → F) → Place → F} (h : ∀ η, InRange η → Affine n (f · η)) (A : Axes) {η} (r : InRange η) :
    Affine n fun v => sumOn A (f v) η := by
  induction A generalizing η with
  | nil => exact h η r
  | cons a A ih => exact .sum fun i x => ih (r.update x)
/-- The product of the vectors on these axes. -/
def onAxes (w : Vectors) (A : Axes) (η : Place) : F := (A.map fun a => w a (η a)).prod
theorem onAxes_congr {w w' : Vectors} {A η} (h : ∀ a ∈ A, w a = w' a) : onAxes w A η = onAxes w' A η :=
  congrArg _ (List.map_congr_left fun a m => by rw [h a m])
theorem Affine.onAxes {w : Vectors} {A : Axes} {a η} (d : A.Nodup) (r : η a < n) : Affine n fun v => onAxes (update w a v) A η := by
  induction A with
  | nil => exact .const 1
  | cons b A ih =>
    obtain ⟨k, d⟩ := List.nodup_cons.1 d
    by_cases e : b = a
    · subst e
      have this (v) : Direct.onAxes (update w b v) (b :: A) η = v (η b) * Direct.onAxes w A η := by
        rw [← onAxes_congr (w := update w b v) fun c m => update_of_ne (by rintro rfl; exact k m) ..]; simp [Direct.onAxes]
      simp only [this]; exact (entry r).mul _
    · have this (v) : Direct.onAxes (update w a v) (b :: A) η = Direct.onAxes (update w a v) A η * w b (η b) := by simp [Direct.onAxes, e, mul_comm]
      simp only [this]; exact (ih d).mul _
/-- Vectors that pick one entry. -/
theorem sumOn_pick {A : Axes} (d : A.Nodup) {f : Place → F} {η ξ : Place} (r : ∀ a ∈ A, η a < a.size) :
    sumOn A (fun ζ => onAxes (fun a i => if i = η a then 1 else 0) A ζ * f ζ) ξ = f fun a => if a ∈ A then η a else ξ a := by
  refine Eq.trans ?_ (sumOn_single d η r); congr; funext ζ
  split
  · rw [onAxes, List.prod_eq_one (by simp_all), one_mul]
  · rw [onAxes, List.prod_eq_zero (by simp_all), zero_mul]
end Readable.Direct
