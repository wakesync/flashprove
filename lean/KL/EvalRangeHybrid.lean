-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalRangeHybrid.lean: the ranges of int_hybrid are decided. -/
import KL.EvalBoundsHybrid
import KL.EvalRangeKit
namespace KL.Eval.Hybrid
deriving instance DecidableEq for Blockwise
/-- The largest helper that is allowed. -/
def mostHead (s : ℤ) : ℤ := if s = 0 then 2 ^ 44 - 1 else min (2 ^ 44 - 1) (4096 * 2078277632 ^ 2 / s)
theorem ends_iff {vocab width inputs} {e h : Mat ℤ} {unused scale Q} (q : 0 ≤ Q) : endsOk vocab width inputs e h unused scale Q (mostHead (scale ^ 2 * Q)) ↔ EndsFit vocab width inputs (e · ·) (h · ·) unused scale Q := by
  refine ⟨ends_of, fun ⟨a, b, c, K, d, f, g⟩ => ?_⟩
  simp only [endsOk, Bool.and_eq_true, decide_eq_true_eq, each_iff, upTo_iff, dot, ← sq, mostHead, mul_right_comm _ _ Q] at f ⊢
  have p : 0 ≤ scale ^ 2 * Q := by positivity
  generalize scale ^ 2 * Q = s at *; generalize hM : (4096 * 2078277632 ^ 2 : ℤ) = M at *; have m : 0 ≤ M := hM ▸ by positivity
  refine ⟨⟨a, b, c, ?_, ?_⟩, fun v l => ⟨⟨(g v l).1, (g v l).2.1⟩, (g v l).2.2.trans ?_⟩⟩
  · have := Int.ediv_nonneg m p; unfold IsUnsigned; split <;> omega
  · split; · simp [*]
    exact (mul_le_mul_of_nonneg_left (min_le_right ..) p).trans (Int.mul_ediv_self_le ‹_›)
  · have := d.2; split_ifs with _ z; exacts [le_rfl, by omega, le_min (by omega) (Int.le_ediv_of_mul_le (by omega) (mul_comm K s ▸ f))]
local instance (a b x : ℤ) : Decidable (x ∈ Set.Icc a b) := inferInstanceAs (Decidable (a ≤ x ∧ x ≤ b))
local instance (a b x : ℤ) : Decidable (x ∈ Set.Ico a b) := inferInstanceAs (Decidable (a ≤ x ∧ x < b))
instance (k x) : Decidable (x ∈ bytes k) := inferInstanceAs (Decidable (InBytes k x))
instance (n x) : Decidable (x ∈ within n) := by unfold within; infer_instance
instance (S n v) [∀ x, Decidable (x ∈ S)] : Decidable (AllIn S n v) := decidable_of_iff (upTo n (v · ∈ S)) (by simp [AllIn])
def inBytes (n : ℕ) (u : ℤ) (v : Vec ℤ) : Bool := upTo n fun i => -128 * u ≤ v i ∧ v i ≤ 127 * u
instance (k n v) : Decidable (AllIn (bytes k) n v) := decidable_of_iff (inBytes n ((256 ^ k - 1) / 255) v) (by simp only [inBytes, upTo_iff, decide_eq_true_eq]; rfl)
instance (k r c W B m n) : Decidable (ShortRows k r c W B m n) := decidable_of_iff (each r fun i => AllIn (bytes k) c (W i) ∧ m * dot c (W i) (W i) ≤ n * B ^ 2) (by simp only [each_iff, decide_eq_true_eq]; rfl)
instance (r d W) : Decidable (OnBytes r d W) := by unfold OnBytes; infer_instance
instance (r d W B) : Decidable (OnValues r d W B) := by unfold OnValues; infer_instance
instance (C : Conv) (n d a b) : Decidable (C.InBounds n d a b) := by unfold Conv.InBounds; infer_instance
instance (M : Mamba2) (d) : Decidable (M.InBounds d) := by unfold Mamba2.InBounds; infer_instance
instance (A : Attention) (d) : Decidable (A.InBounds d) := by unfold Attention.InBounds; infer_instance
instance (E : MoE) (d) : Decidable (E.InBounds d) := by unfold MoE.InBounds; infer_instance
instance : (B : Block) → ∀ d, Decidable (B.InBounds d) | ⟨.mamba2 _, _, _⟩, _ | ⟨.attention _, _, _⟩, _ | ⟨.moe _, _, _⟩, _ => by unfold Block.InBounds; infer_instance
instance (N : Ends) : Decidable N.InBounds := decidable_of_iff (_ ∧ _) (and_congr_right' (ends_iff (by positivity)))
instance (a b : Kind) : Decidable (a.Agree b) := by cases a <;> cases b <;> unfold Kind.Agree <;> infer_instance
instance (N : Network scheme) : Decidable (InBounds N) := by unfold InBounds; infer_instance
def inBounds (N : Network scheme) : Bool := InBounds N
theorem inBounds_iff {N} : inBounds N ↔ InBounds N := decide_eq_true_iff
end KL.Eval.Hybrid
