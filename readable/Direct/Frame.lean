-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The start of a proof on stacks, for soundness. -/
import Direct.IndexLayer
import Direct.Oracle
import Direct.Twins.Link
noncomputable section
namespace Readable.Direct
open KL
def _root_.Readable.Oracles.start (stack : Array Stack) : Oracles := { stack }
twin Oracles.start
variable [Setting] {μ : Meanings} {i : IndexState.V} {o : Oracles.V} {s : State} {file : ℕ}
def _root_.Readable.Stack.V.New [Decoding] (z : Stack.V) : Prop := (∀ μ tie s, z.Fine μ tie s) ∧ z.tested = false ∧ z.promised = []
theorem fine_start [Decoding] {stack} (fine : s.Fine ∧ s.pending = []) (p : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2]) (h : ∀ z ∈ stack, z.New) :
    (Oracles.start.V stack).Fine μ s := by
  delta Oracles.start.V
  refine ⟨⟨fine.1, p⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨0, ?_⟩, ⟨fun z m => ⟨(h z m).1 .., by simp [(h z m).2]⟩, ?_⟩,
    ⟨?_, fun z m => by simp [(h z m).2]⟩, ?_, ?_⟩ <;> simp [fine.2]
/-- The oracle of a word that the verifier starts with. -/
def _root_.Readable.Frame.oracle (f : Frame) (word t : ℕ) : Oracle.V := let rows := f.cards * f.rows.sum
  ⟨{ n := f.n, t, randomness := f.randomness, padStart := padStartOf f.randomness, length := f.length }, rows,
    ⟨⟨word, f.n, rows, word = indexWord⟩, Setting.start word⟩, ⟨⟨[2, rows], Setting.start (word + 1)⟩, none⟩, ⟨⟨[2], Setting.start (word + 2)⟩, none⟩⟩
def _root_.Readable.Frame.Parted (f : Frame) (word : ℕ) : Prop := let o := f.oracle word 0
  outsideF Setting.ground.pt o.rowsWord o.points o.rows o.code.decoded
theorem wp_stackV {f : Frame} {word width} (h : f.Parted word) : wp (f.stackV word width) s fun z s' =>
    s' = s ∧ z.New ∧ ∃ t, z = { (default : Stack.V) with width, oracle := f.oracle word t } :=
  wp_mono (wp_newStack rfl fun _ _ => h) fun _ _ ⟨a, _, b, t, e⟩ => ⟨a, ⟨b, e ▸ ⟨rfl, rfl⟩⟩, t, e⟩
/-- The third stack is the index. -/
def StartsIndex (index : V (Stack.V × IndexState.V)) : Prop := ∀ s : State, s.Fine → wp index s fun y s' =>
  Gains s s' 0 ∧ y.1.New ∧ (∀ s, y.2.Fine s) ∧ ∀ o : Oracles.V, o.stack[2]? = some y.1 → y.2.Laid o
end Readable.Direct
