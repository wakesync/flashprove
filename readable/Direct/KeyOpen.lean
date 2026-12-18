-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a key is made of. -/
import Direct.CircuitCompiled
import Protocol.TwinKey
namespace Readable
theorem except_ok {α β} {a : Except String α} {f : α → Except String β} {b} (e : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by cases a; exacts [(nomatch e), ⟨_, rfl, e⟩]
def Text.Gives (x : Text) (choices : Choices) (passes : Program → Bool) (P : Program) : Prop := x.expand choices = .ok P ∧ passes P ∨ x.direct.expand choices = .ok P
def Frame.committed (f : Frame) (commit link : Program) : Committed :=
  ⟨f.cards * f.rows.sum, 0, f.length, f.randomness, padStartOf f.randomness, f.n, f.copy.n, commit, link⟩
structure Key.Opened (K : Key) (x : Inputs) (passes : Program → Bool) (T : Texts) : Prop where
  texts : x.texts = .ok T
  batch : T.batch.Gives (x.choices "proof") passes K.batch
  weights : T.modelProof.Gives (x.choices "ranges") passes K.weights.commit ∧ (linkText T.modelFrame).Gives (x.choices "link") passes K.weights.link
  safeguard : T.guardProof.Gives (x.choices "guard") passes K.safeguard.commit ∧ (linkText T.guardFrame).Gives (x.choices "guard-link") passes K.safeguard.link
  is : K = { x with
    weights := T.modelFrame.committed K.weights.commit K.weights.link, safeguard := T.guardFrame.committed K.safeguard.commit K.safeguard.link
    batch := K.batch, kinds := K.batch.kinds, strings := matrixStrings, verdicts := T.verdicts
    slots := K.batch.own.head!.shape.prod, spans := if x.packed then x.terms.rows / 32 else 1 }
theorem key_opened {x passes K} (e : key x passes = .ok K) : ∃ T, K.Opened x passes T := by
  obtain ⟨T, t, e⟩ := except_ok e
  obtain ⟨_, a, e⟩ := except_ok e; obtain ⟨_, b, e⟩ := except_ok e; obtain ⟨_, c, e⟩ := except_ok e; obtain ⟨_, d, e⟩ := except_ok e; obtain ⟨_, f, ⟨⟩⟩ := except_ok e
  exact ⟨T, t, Text.expandChecked_ok a, ⟨Text.expandChecked_ok b, Text.expandChecked_ok c⟩, ⟨Text.expandChecked_ok d, Text.expandChecked_ok f⟩, rfl⟩
end Readable
