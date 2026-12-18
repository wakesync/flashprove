-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperExperts.lean: the experts' tables have one setting, and their rules force the update. -/
import KL.SuperCut
import KL.SuperBounds
import KL.SuperRules
import KL.NemRoute
namespace KL.Super.ExpertRules
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries expertWeights anyExpert
open Nemotron.Axis
open Nemotron.ExpertRules (which router high low shares ratio hot score line_scale)
variable {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Site} {r : ℕ → Row} {t : Cell} {x y z : Ex} {finer : Bool}
theorem router_lay (b : Bits (t.bits W e) 156) (small : 2 * |y.val W e| < prime) (h : ∀ r ∈ [y - sigmoid.out t 0, t.number 114 42 - z] ++ sigmoid.rules t 0 x, prime ∣ r.val W e) :
    ∃ A, |A| ≤ 2 ^ 43 ∧ sigmoid.knots.Lay (t.bits W e) 0 A ∧ prime ∣ A - x.val W e ∧ y.val W e = sigmoid.value A ∧ |sigmoid.value A| ≤ 2 ^ 40 ∧ prime ∣ spell (t.bits W e) 114 42 - z.val W e := by
  simp only [List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨A, p, q, L, u, v⟩ := Curve.lay Curve.sigmoid_ok b h.2 (by decide)
  exact ⟨A, p, L, q, eq_of_small (by simpa [u] using h.1.1) small (v.trans (by norm_num)), v, by simpa using h.1.2.1⟩
end KL.Super.ExpertRules
