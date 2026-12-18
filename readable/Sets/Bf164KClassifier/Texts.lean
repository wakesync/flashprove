-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf16Classifier.Read
import Sets.Bf164KClassifier.Terms
import Consts.Texts.Told
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Bf164KClassifier
noncomputable def x (i : ℕ) : Inputs := ⟨Bf16Classifier.spec, parameters, key i, [], Bf16Classifier.contents⟩
def Z (i : ℕ) := small (terms i) (slots i) (spans i) (spans i ≠ 1) (2 ^ 42 - 1) hottest
noncomputable def known := memo ((List.range 3).map fun i => (text i, x i))
#lift x Z text lineup
theorem entries (k) : k ∈ (parameters.field "keys").items ↔ ∃ i : Fin count, key i = k := covered (by clear * -; quick)
theorem alike : ∀ i < count, ((lineup i).bytes = (lineup 0).bytes ∧ (terms i).toManner = (terms 0).toManner) ∧ (lineup i).lengthy = (lineup 0).lengthy := fun i h => by interval_cases i; all_goals exact ⟨⟨by kern, rfl⟩, by kern⟩
theorem ofKeys : ∀ i < count, ofKey (x i) Bf16Classifier.A Bf16Classifier.G (text i) := fun i h => by interval_cases i; all_goals (clear h; quick)
theorem wholes (i) (h : i < count) : (x i).whole (text i) := Texts.keyed (x := x i) (Bf16Classifier.ofSpec parameters (key i)) (ofKeys i h)
attribute [local irreducible] Inputs.whole in
theorem known_eq : @readKey = @known := by rw [known]; exact reads (List.forall_mem_map.2 fun i m => wholes i ((List.mem_range.1 m).trans_le (by decide)))
#memo known_eq
#memo meant_eq
noncomputable def fine (i : ℕ) : Bool := Texts.fine (x i) (Z i) (unlaid (lineup i)) (text i) true Bf16Classifier.read ∧ baseOf (text i) = 500000
#lift fine
theorem papers : ∀ i < count, fine i := fun i h => by interval_cases i; all_goals (clear h; quick)
theorem settings : ∀ i < count, tells (.ofText (Z i) (unlaid (lineup i)) (text i) "") true := fun i h => by interval_cases i; all_goals (clear h; quick)
end Sets.Bf164KClassifier
