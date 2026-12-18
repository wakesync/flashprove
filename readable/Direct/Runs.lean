-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The runs of a toss, drawn one after the other. -/
import KL.Law
import FaceProof.IopSound
noncomputable section
namespace Readable.Direct
open KL FlashProve FlashProve.Compiler FlashProve.Iop.Proof VerifiableInference
open scoped ENNReal Classical

theorem mean_append (n m : ℕ) (f : List Bytes → List Bytes → ℝ≥0∞) :
    mean (List.range (n + m)) (fun c => f (c.take n) (c.drop n)) = mean (List.range n) fun c => mean (List.range m) (f c) := by
  simp only [mean_ofFn List.nodup_range List.length_range, ← (Fin.appendEquiv n m).tsum_eq, ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  have e : (List.ofFn fun i => digestBytes (Fin.appendEquiv n m (u, v) i)) = (List.ofFn fun i => digestBytes (u i)) ++ List.ofFn fun i => digestBytes (v i) := by
    rw [List.ofFn_add]; simp [Fin.appendEquiv]
  rw [e, List.take_left' (by simp), List.drop_left' (by simp), ← mul_assoc]
  simp only [PMF.uniformOfFintype_apply]
  rw [← Fintype.card_congr (Fin.appendEquiv n m), Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (.inr (by simp)) (.inl (by simp))]
/-- The mean over the strings of these runs. -/
def meanOf (counts : List ℕ) (f : Raw → ℝ≥0∞) : ℝ≥0∞ := mean (List.range counts.sum) fun c => f (rawOf counts c)
theorem Pr_meanOf (counts) (E : Raw → Prop) : Pr counts E = meanOf counts fun raw => if E raw then 1 else 0 := chance_mean ..
theorem meanOf_cons (n ns) (f : (ℕ → ℕ) → Raw → ℝ≥0∞) : meanOf (n :: ns) (fun raw => f (raw 0) fun l => raw (l + 1)) =
    mean (List.range n) fun c => meanOf ns (f (rawOf [n] c 0)) := by
  refine Eq.trans (congrArg (mean _) (funext fun c => congrArg₂ f (funext fun i => ?_) (funext₂ fun l i => ?_)))
    (mean_append n ns.sum fun c c' => f (rawOf [n] c 0) (rawOf ns c'))
  · by_cases h : i < n <;> simp [rawOf, h]
  · simp [rawOf, add_assoc]
theorem meanOf_nil (a : ℝ≥0∞) : meanOf [] (fun _ => a) = a := mean_fixed ..
theorem Pr_three (a b c : ℕ) (E : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Pr [a, b, c] (fun raw => E (raw 0) (raw 1) (raw 2)) =
    mean (List.range a) fun u => mean (List.range b) fun v => mean (List.range c) fun w =>
      if E (rawOf [a] u 0) (rawOf [b] v 0) (rawOf [c] w 0) then 1 else 0 := by
  rw [Pr_meanOf, meanOf_cons a _ fun u raw => if E u (raw 0) (raw 1) then 1 else 0]
  refine congrArg _ (funext fun u => ?_)
  rw [meanOf_cons b _ fun v raw => if E _ v (raw 0) then 1 else 0]; rfl
end Readable.Direct
