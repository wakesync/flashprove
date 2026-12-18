-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberLines.lean: the shared range rules against the conditions on tensors. -/
import KL.EvalBoundsLines
import KL.CondDense
namespace KL.Eval
open Finset Conditions
theorem hasRadius_eq : @Eval.HasRadius = @Conditions.HasRadius := rfl
theorem HasRadius.congr {A B r} (h : ∀ x ∈ range 2 ×ˢ range 64, ∀ y ∈ range 2 ×ˢ range 64, A x y = B x y) : Conditions.HasRadius A r ↔ Eval.HasRadius B r :=
  exists_congr fun _ => forall₂_congr fun x a => forall₂_congr fun y b => by rw [h x a y b]
theorem inner_eq {K n w u v} {a b : ℕ → ℤ} (h : ∀ j < (gaugeOf K).1.length, ∀ c < n, w (u ++ [j, c]) = a (n * j + c) ∧ w (v ++ [j, c]) = b (n * j + c)) : innerOver K n w u v = gaugedInner (gaugeOf K).1 n a b :=
  sum_congr rfl fun _ _ => sum_congr rfl fun c m => congrArg₂ (· * ·) (sum_congr rfl fun j k => by rw [(h j (mem_range.1 k) c (mem_range.1 m)).1]) (sum_congr rfl fun j k => by rw [(h j (mem_range.1 k) c (mem_range.1 m)).2])
theorem steps_same : ∀ l z, Eval.takeSteps l z = Conditions.takeSteps l z | [], _ => rfl | (n, s) :: l, z => by simp only [Eval.takeSteps, Conditions.takeSteps, steps_same l]; rfl
theorem steps_length : ∀ l z, (Conditions.takeSteps l z).1.length = (l.map (·.1)).sum | [], _ => rfl | (n, s) :: l, z => by simp [Conditions.takeSteps, steps_length l]
theorem form_eq (c : ℕ → ℤ) (x) : let p := (1 :: stepBits fixedSteps 27 x).toArray; dot p.size (p.getD · 0) c = activationPart c x := by
  have l := steps_length fixedSteps (if x < 0 then -1 - x else x)
  unfold activationPart stepBits; rw [steps_same]; unfold fixedSteps at l ⊢
  generalize Conditions.takeSteps _ _ = q at l ⊢; obtain ⟨a, b⟩ := q; replace l : a.length = 14 := l
  have n : ((List.range 27).map (Conditions.bitOf b) ++ 0 :: a).length = 42 := by simp [l]
  dsimp only; rw [show Eval.bitOf = Conditions.bitOf from rfl]; generalize (List.range 27).map _ ++ _ = u at n ⊢
  split_ifs <;> simp only [dot, List.size_toArray, List.length_cons, List.length_map, n] <;> rw [sum_range_succ', add_comm] <;>
    refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun i m => ?_) <;> simp [mul_comm, List.getElem?_eq_getElem (n ▸ mem_range.1 m)]
theorem part_congr {c d : ℕ → ℤ} (h : ∀ k < 43, c k = d k) : activationPart c = activationPart d := funext fun x => by
  unfold activationPart; rw [h 0 (by decide)]; dsimp only; exact congrArg (_ + ·) (sum_congr rfl fun i m => by rw [h _ (by have := mem_range.1 m; omega)])
theorem piecewise_parts (c : ℕ → ℕ → ℤ) (x) : piecewiseBits fixedSteps ⟨3, fun j => ⟨43, c j⟩⟩ x = activationPart (c 0) x * activationPart (c 1) x + activationPart (c 2) x := by
  simp only [piecewiseBits, form_eq]
theorem slope_eq (c : ℕ → ℤ) (x) : piecewiseBits fixedSteps ⟨3, fun j => ⟨43, if j = 2 then c else 0⟩⟩ x = activationPart c x := by
  rw [piecewise_parts fun j => if j = 2 then c else 0]; simp [activationPart]
/-- The part of ActivationFits behind its three helpers. -/
def Bent (c : ℕ → ℕ → ℤ) (a M η γ F : ℤ) : Prop := let f j := activationPart (c j); let φ x := f 0 x * f 1 x + f 2 x; let z : ℤ := 85 * 2 ^ 15
  (∀ k < 27, 0 ≤ c 0 (k + 1) ∧ c 0 (k + 1) * γ ≤ 2 ^ k ∧ c 1 (k + 1) = 0 ∧ c 2 (k + 1) = η * c 0 (k + 1)) ∧
  (∀ s ∈ [(0 : ℤ), 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 17, 21, 29, 37, 45, 53, 69, 85], ∀ x ∈ [2 ^ 15 * s, -2 ^ 15 * s], |φ x| ≤ M ∧ |φ (x - 1)| ≤ M) ∧
  (F + 1) * γ - (a * maxSum - z) ∈ Set.Icc 1 (2 ^ 28) ∧ |φ z + (f 1 z + η) * F| ≤ M ∧ |φ (-z - 1) - (f 1 (-z - 1) + η) * F| ≤ M
def Typed (c : ℕ → ℕ → ℤ) (a M : ℤ) : Prop := (∀ j < 3, (∀ k < 43, IsSigned 25 (c j k)) ∧ 43 * ∑ k ∈ range 43, c j k ^ 2 ≤ 2 ^ [38, 20, 52].getD j 0) ∧ 0 < a ∧ a ≤ 16 ∧ a ∣ 96 ∧ 0 ≤ M ∧ M * maxSum < 2 ^ 45
theorem activation_iff {c a M} : Eval.ActivationFits c a M ↔ Typed c a M ∧ ∃ η γ F, (IsSigned 22 η ∧ IsUnsigned 22 γ ∧ IsUnsigned 27 F) ∧ Bent c a M η γ F := by
  simp only [Eval.ActivationFits, slope_eq]; simp only [Typed, Bent, piecewise_parts, and_assoc]
variable {w : String → List ℕ → ℤ} {half : String} {g : ℕ} {c : ℕ → ℕ → ℤ} (h : ∀ j < 3, ∀ k < 43, w ("words/" ++ half ++ "silu") [g, j, k] = c j k)
include h
theorem small_iff : SmallCoefficients w half g ↔ ∀ j < 3, 43 * ∑ k ∈ range 43, c j k ^ 2 ≤ 2 ^ [38, 20, 52].getD j 0 :=
  forall₂_congr fun j a => by rw [sum_congr rfl fun k m => by rw [h j a k (mem_range.1 m)]]
theorem bent_iff : let n name := w ("words/" ++ half ++ name) [g]; Conditions.ActivationFits w half g ↔
    (n "gates" * (1 + n "times") = 96 ∧ n "gates" ≤ 16 ∧ n "curve" * maxSum < 2 ^ 45) ∧ Bent c (n "gates") (n "curve") (n "half_silu") (n "grain") (n "farthest") := by
  simp only [Conditions.ActivationFits, Bent, part_congr (h 0 (by decide)), part_congr (h 1 (by decide)), part_congr (h 2 (by decide))]
  exact and_congr_right' (and_congr_left' (forall₂_congr fun k m => by rw [h 0 (by decide) _ (by omega), h 1 (by decide) _ (by omega), h 2 (by decide) _ (by omega)]))
end KL.Eval
