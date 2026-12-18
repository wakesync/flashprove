-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterFleet.lean: kits on common masters hide after any short first step. -/
import KL.AfterTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Star
/-- Zero knowledge from every short table without a clash, but for failing searches. -/
def After.Tabled {I : Interface} {A B : Type} (sim : VerifiableInference.Table → ServiceSimulator I A B) (s : Service I) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  (∀ T, (sim T).AnswersConsistently leak limits) ∧ ∀ [At.Given], At.size ≤ 2 ^ 32 → s.world.SimulatedAt (sim At.table) leak limits (ε + 2 * At.law At.stuck)
namespace After
open Prob HashCore HashCore.ZK HashCore.Hide.Twin2
variable {α : Type}
theorem anew {F : Hash → ℝ≥0∞} (meas : Measurable F) : ∀ (a : ROA α) (T : Ans), expect (tabled a T) (fun z => ∫⁻ h, F (ovr z.2 h) ∂uniformRandomOracle) = ∫⁻ h, F (ovr T h) ∂uniformRandomOracle
  | .done _, _ => expect_pure ..
  | .sample _ next, T => (expect_bind ..).trans ((expect_congr _ fun i => anew meas (next i) T).trans (expect_const ..))
  | .query x next, T => by
    refine (expect_bind ..).trans ((expect_congr _ fun z : Digest × Ans => anew meas (next z.1) z.2).trans ?_)
    rw [Twin2.AtStart.answer_eq, askL]
    cases e : T x; swap; · exact expect_pure ..
    refine (expect_map ..).trans (Eq.trans (expect_congr _ fun d => MeasureTheory.lintegral_congr fun h => congrArg F (funext fun y => ?_)) (lintegral_resample x (meas.comp (measurable_ovr T))).symm)
    by_cases c : y = x <;> simp [ovr, c, e]
def Short (n : ℕ) (T : Ans) : Prop := ∃ l : Entries, ¬ Clash l ∧ l.length ≤ n ∧ T = (l.lookup ·)
theorem kept {N} : ∀ (a : ROA α) n (l : Entries), a.QueryBound n → l.length + n ≤ N → expect (tabled a (l.lookup ·)) (fun z => if Short N z.2 then 0 else 1) ≤ expect (lrun (logged a l) (l.lookup ·)) fun l => if Clash l then 1 else 0
  | .done _, _, l, _, le => by
    refine (expect_pure ..).trans_le (le_of_le_of_eq ?_ (expect_pure ..).symm)
    by_cases c : Clash l; exacts [by rw [if_pos c]; split <;> simp, (if_pos ⟨l, c, by omega, rfl⟩).trans_le zero_le]
  | .sample _ next, n, l, b, le => (expect_bind ..).trans_le ((expect_mono _ fun i => kept (next i) n l (by cases n <;> exact b i) le).trans_eq (expect_bind ..).symm)
  | .query x next, n + 1, l, b, le => by
    refine (expect_bind ..).trans_le (le_of_le_of_eq ?_ (expect_bind ..).symm)
    rw [Twin2.AtStart.answer_eq]
    refine expect_mono_support _ fun z m => ?_
    have e : z.2 = (((x, z.1) :: l).lookup ·) := funext fun y => by
      unfold askL at m; split at m <;> rename_i u
      · cases (PMF.mem_support_pure_iff ..).1 m; by_cases c : y = x; exacts [by simpa [c] using u, by simp [List.lookup_cons, beq_false_of_ne c]]
      · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; by_cases c : y = x; exacts [by simp [c], by simp [List.lookup_cons, c, beq_false_of_ne c]]
    have := kept (N := N) (next z.1) n ((x, z.1) :: l) (b _) (by simp; omega)
    rwa [← e] at this
end After
end FlashProve.Compiler
