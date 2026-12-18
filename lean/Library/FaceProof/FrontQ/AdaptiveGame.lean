-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/FrontQ/AdaptiveGame.lean: the interleaved run of a party that sees each answer before its next step (Face/AdaptiveVerdicts' AdaptiveParty): its own
queries are priced once, each answer's program asks on the interleaved log.  Nothing here names a protocol.
-/
import FaceProof.RoundGame
import FaceProof.AdaptiveVerdictsGame

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game
open MeasureTheory VerifiableInference.AdaptiveParty

/-- **The interleaved run**: what was sent, with the values of the answers; its length; the answers' questions are in the log; and a weight of the log is at most the party's queries at the top and the answers' questions. -/
theorem party_path {X R : Type} {h : Hash} {answer : X → DeterministicOracleAlgorithm R} {V : ℕ} (hv : ∀ x, (answer x).asExperimentStep.QueryBound V) :
    ∀ {a : AdaptiveParty X R} {q n : ℕ} {xs : Qs} {r : List (X × R)} {ys : Qs}, a.Bound q n → Reach h (a.interact answer) xs r ys →
      ∃ sent : List X, r = sent.map (fun x => (x, (answer x).evaluate h)) ∧ sent.length ≤ n ∧ ys.length ≤ xs.length + q + n * V ∧
        Logged h (logOf h ys) (sent.flatMap fun x => asks h (answer x)) ∧
        ∀ (φ : Log → ℝ≥0∞) (top : ℝ≥0∞) (w : Bytes → ℝ≥0∞), (∀ τ, φ τ ≤ top) → (∀ τ, τ <:+ logOf h ys → φ τ ≤ w (site τ)) →
          sumL φ (logOf h ys) ≤ sumL φ (logOf h xs) + q * top + ((sent.flatMap fun x => asks h (answer x)).map w).sum
  | .stop, q, n, xs, r, ys, _, e => by
    refine ⟨[], e.1, Nat.zero_le _, by rw [e.2]; omega, logged_nil, fun φ top w _ _ => ?_⟩
    rw [e.2]
    exact le_trans le_self_add le_self_add
  | .query x next, q, n, xs, r, ys, b, e => by
    obtain ⟨q, rfl, b⟩ := bound_query.1 b
    obtain ⟨sent, e1, l, len, lg, ac⟩ := party_path hv (b (h x)) e
    refine ⟨sent, e1, l, by rw [List.length_cons] at len; omega, lg, fun φ top w t p => (ac φ top w t p).trans ?_⟩
    refine add_le_add ?_ le_rfl
    refine (add_le_add (sumL_logOf (h := h) t xs [x]) le_rfl).trans (le_of_eq ?_)
    simp only [List.length_singleton]
    push_cast
    ring
  | .sample _ next, q, n, xs, r, ys, b, ⟨i, e⟩ => party_path hv (bound_sample.1 b i) e
  | .send x next, q, n, xs, r, ys, b, e => by
    obtain ⟨n, rfl, b⟩ := bound_send.1 b
    obtain ⟨d, zs, e1, e⟩ := reach_bind (a := (answer x).asExperimentStep) e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (next d).interact answer) e
    obtain ⟨rfl, lg1, ac1⟩ := reach_asks _ _ e1
    have len1 := (e1.bound (hv x)).2
    obtain ⟨sent, e3, l, len, lg, ac⟩ := party_path hv (b _) e2
    have s := suffix_logOf (h := h) (reach_suffix e2)
    refine ⟨x :: sent, by rw [e3, List.map_cons], Nat.succ_le_succ l, by rw [Nat.succ_mul]; omega, ?_, fun φ top w t p => ?_⟩
    · rw [List.flatMap_cons, logged_append]
      exact ⟨fun y hy => s.subset (lg1 y hy), lg⟩
    · rw [List.flatMap_cons, List.map_append, List.sum_append]
      refine (ac φ top w t p).trans ?_
      refine (add_le_add (add_le_add (ac1 φ w fun τ q => p τ (q.trans s)) le_rfl) le_rfl).trans (le_of_eq ?_)
      ring

end FlashProve.Compiler
