-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Bf164KClassifier.Texts
import Sets.Bf16Classifier.Walk
import Consts.Floats
import Consts.Texts.Told
open KL KL.Dsl KL.Says Texts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sets.Bf164KClassifier
theorem listed : ∀ i < count, (lineup i, terms i, slots i, spans i) ∈ Floats.keys ++ Blend.keys := fun i h => by interval_cases i; all_goals (clear h; among)
theorem ties (i) (h : i < count) : Room (x i) (Z i) (lineup i) (text i) true := by
  have a := (of_decide_eq_true (papers i h)).1; have e : (x i).read = Bf16Classifier.read := Bf16Classifier.read_eq; have s := Floats.stated (T := Z i) (L := unlaid (lineup i)) (listed i h) (text i)
  refine ⟨fun y => ?_, ⟨_, _, _, Bf16Classifier.ofSpec parameters (key i), ofKeys i h⟩, by rw [e]; exact a, by rw [e]; exact ⟨by interval_cases i; all_goals exact Bf16Classifier.walk .., Bf16Classifier.offered, Bf16Classifier.keyed⟩, by interval_cases i; all_goals exact s⟩
  interval_cases i; all_goals cases y
end Sets.Bf164KClassifier
