-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The records of a key's programs. -/
import Direct.TidyKey
import Direct.Recorded
namespace Readable.Direct
open KL List
variable {x : Text} {f g : Frame} {P : Program} {choices : Choices}
theorem OnceTwinned.recorded (h : OnceTwinned x f) (e : x.expand choices = .ok P) : P.Recorded := by
  obtain ⟨p, _⟩ := x; obtain ⟨a, m, rfl, h⟩ := h
  obtain ⟨S, rfl, u, w⟩ := setting_begun (p := p) [2, 3, indexZ] [(1, f.n, f.cards * f.rows.sum)]
  obtain ⟨v, h⟩ := h ⟨by simp [w], by simp [u]⟩ fun _ => by simp [u]
  obtain ⟨c, s, Q, run, last, rfl⟩ := expand_ok e
  exact (Direct.recorded h run (expand_clean e run) last :)
theorem BatchTwinned.recorded (h : BatchTwinned x f g) (e : x.expand choices = .ok P) : P.Recorded := by
  obtain ⟨p, _⟩ := x; obtain ⟨m, rfl, -, h⟩ := h
  obtain ⟨S, rfl, u, w⟩ := setting_begun (p := p) [2, 3, 9, 10, indexZ] [(1, f.n, f.cards * f.rows.sum), (8, g.n, g.cards * g.rows.sum)]
  obtain ⟨v, h⟩ := h ⟨by simp [w], by simp [u]⟩ ⟨by simp [w], by simp [u]⟩ fun _ => by simp [u]
  obtain ⟨c, s, Q, run, last, rfl⟩ := expand_ok e
  exact (Direct.recorded h run (expand_clean e run) last :)
theorem _root_.Readable.Inputs.Twinned.recorded {x : Inputs} {passes K} (h : x.Twinned) (e : key x passes = .ok K) :
    ∀ P ∈ [K.batch, K.weights.commit, K.weights.link, K.safeguard.commit, K.safeguard.link], P.Recorded := by
  obtain ⟨T, o⟩ := key_opened e; obtain ⟨a, b, c, -⟩ := h T o.texts
  have once {y f c P} (a : OnceTwinned y f) (e : y.Gives c passes P) : P.Recorded := by
    obtain ⟨e, -⟩ | e := e <;> exact OnceTwinned.recorded (f := f) (by exact a) e
  have : K.batch.Recorded := by obtain ⟨e, -⟩ | e := o.batch <;> exact BatchTwinned.recorded (by exact c) e
  simp [this, once a o.weights.1, once (link_twinned _) o.weights.2, once b o.safeguard.1, once (link_twinned _) o.safeguard.2]
end Readable.Direct
