-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The coefficients of a form in a late claim. -/
import Modular.Exact
noncomputable section
namespace Readable.Direct.Mod
open KL
variable [Setting]
twinM Form.exactWeights
theorem makes_exactWeights {f : Form} {n} : Makes (Form.exactWeights.V f n) fun y => y.shape = [n] ∧ ∀ i < n, y [i] = f.coef i := by
  have box {i} (h : i < n) : In [i] (tops [n]) := .cons (Nat.le_sub_one_of_lt h) .nil
  have many (c : Prop) [Decidable c] : Makes (exactEntries.V [n] ((List.range n).map (f.coef · / (if c then 2 else 1 : ℤ)))) fun e =>
      ∀ i < n, (if c then 2 else 1 : ℤ) * e [i] = f.coef i := makes_exactEntries.mono fun e h i lt => by
    rw [h.2 _ (box lt) (by simpa [KL.flat, tops, KL.volume]), ← Halved.cast_intCast, ← Halved.cast_mul_of_ne_zero (.intCast _) (h.1 _ (by
      simp [KL.flat, tops, KL.volume, lt]; exact ⟨i, lt, rfl⟩))]
    split <;> simp [KL.flat, tops, KL.volume, lt, mul_div_cancel₀]
  unfold Form.exactWeights.V
  obtain ⟨_ | ⟨⟨p, c⟩, _ | _⟩, k⟩ := f
  on_goal 2 =>
    refine .pure ⟨rfl, fun i lt => (if_pos (box lt)).trans ?_⟩
    by_cases e : i = p <;> simp [onFirst, onNone, Form.coef, List.lookup_cons, e, beq_false_of_ne]
  all_goals exact (many _).bind fun e h => .pure ⟨rfl, fun i lt => (if_pos (box lt)).trans (h i lt)⟩
end Readable.Direct.Mod
