-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RequestClass.lean: the class that the prover claims (functions/ends/model.py, score). -/
import KL.Model
namespace KL.Ends
open Finset
/-- A branch with its logits and the sizes of its ends. Its claim is a score. -/
structure Player where
  ends : Model
  logits : Spec.Tensors → List ℕ → FlashProve.Row
  branch : Spec.Branch
  sampler : Spec.Tensors → Sampler := fun w => .plain ends.vocabulary (logits w)
  exact : ∀ w, (sampler w).Exact ends.vocabulary := by exact fun _ => Sampler.plain_exact
  claims : branch.claim = fun w prompt reply => (request prompt reply).Valid { ends.toTerms with rows := min ends.rows (32 * ends.toBatch.longest) } ∧ (request prompt reply).ScoredBy ((request prompt reply).gaps (sampler w)) := by rfl
/-- Classes are tried from here on: those with E = 1 come first if the reply ends in one of these tokens. -/
def since (stops reply : List ℕ) : ℕ := if ∃ x ∈ reply.getLast?, x ∈ stops then 21 else 0
open Classical in
/-- The first true class has the first G and K that hold, and E = 1 just if the reply ends in a stop whose gap is under half a nat. -/
theorem Player.claimed {S : Player} {w words reply stops c} (h : ((List.range 42).rotate (since stops reply)).find? (fun c => S.branch.claim w (c :: words) reply) = some c) : let r := request (c :: words) reply
    (∀ d < 42, S.branch.claim w (d :: words) reply → c % 7 ≤ d % 7 ∧ c / 7 % 3 ≤ d / 7 % 3) ∧ (r.E = 1 ↔ (∃ x ∈ reply.getLast?, x ∈ stops) ∧ r.gaps (S.sampler w) (r.length - 2) < 512) := by
  obtain ⟨yes, i, hi, rfl, first⟩ := List.find?_eq_some_iff_getElem.1 h
  simp only [List.getElem_rotate, List.getElem_range, List.length_rotate, List.length_range, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at *
  have mix {a b d} (x : S.branch.claim w (a :: words) reply) (y : S.branch.claim w (b :: words) reply) (g : d % 7 = a % 7 ∧ d / 7 % 3 = b / 7 % 3)
      (z : d / 21 % 2 = 1 → (request (a :: words) reply).gaps (S.sampler w) ((request (a :: words) reply).length - 2) < 512) : S.branch.claim w (d :: words) reply := by
    rw [S.claims] at x y ⊢; exact ⟨x.1, by have := x.2.1; simp only [Request.G, request, List.headD_cons, ← g.1] at this; exact this, by have := y.2.2.1; simp only [Request.K, request, List.headD_cons, ← g.2] at this; exact this, z⟩
  have s : since stops reply = 21 ∧ (∃ x ∈ reply.getLast?, x ∈ stops) ∨ since stops reply = 0 ∧ ¬∃ x ∈ reply.getLast?, x ∈ stops := by unfold since; split <;> simp only [*] <;> simp
  have e : (i + since stops reply) % 42 / 21 % 2 = 1 → _ := (S.claims ▸ yes :).2.2.2
  generalize since stops reply = n at *
  refine ⟨fun d _ k => ⟨not_lt.1 fun lt => first (i - ((i + n) % 42 % 7 - d % 7)) (by omega) (mix k yes (by omega) fun _ => e (by omega)),
    not_lt.1 fun lt => first (i - 7 * ((i + n) % 42 / 7 % 3 - d / 7 % 3)) (by omega) (mix yes k (by omega) fun _ => e (by omega))⟩, show (i + n) % 42 / 21 % 2 = 1 ↔ _ from ⟨fun k => ⟨?_, e k⟩, fun k => by_contra fun no => ?_⟩⟩
  · exact s.elim (·.2) fun s => absurd (mix yes yes (by omega) (by omega)) (first (i - 21) (by omega))
  · exact s.elim (fun s => first (i - 21) (by omega) (mix yes yes (by omega) fun _ => k.2)) (·.2 k.1)
end KL.Ends
