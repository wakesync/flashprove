-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EntrySpec.lean: files are kept only if they are tied to their spec. -/
import KL.PathsEntry
import KL.DslTie
namespace KL.Entry
open KL.Klv KL.Main
open Quick.Run (L)
/-- **klv keep with a spec.** -/
def keepSpecified (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text tokens build : String) (spec : Dsl.Files) (parameters : String) : Option ByteArray :=
  (Dsl.tiedKey pin src text spec parameters).bind fun _ => keepNamed pin src proofs once batch (some text) tokens build
/-- The same, with the texts read once. -/
def keepSpecifiedOnce (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text tokens build : String) (spec : Dsl.Files) (parameters : String) : Option ByteArray :=
  endsFar (farIn src) ((pinned none (fun T laid => let L' := Bridge.laidBy laid; if (Dsl.inputsOf spec parameters).any (·.ties T L' text) ∧ hashed src T then behind (.spawn (prio := .dedicated) fun _ => listed proofs T L')
    (keepPapers proofs once batch (some text) tokens s!"build {build}, pin {hex (L pin)}, {label text}, line-up " T L') else none) pin src).filter fun a => checked (noteOf a) = label text)
attribute [local irreducible] listed hashed keepPapers Dsl.Inputs.ties Dsl.inputsOf papers in
@[csimp] theorem keepSpecified_once : @keepSpecified = @keepSpecifiedOnce := by
  funext pin src proofs once batch text tokens build spec parameters
  unfold keepSpecified keepSpecifiedOnce endsFar keepNamed Dsl.tiedKey; rw [keep_eq]; unfold keepAbreast pinned
  generalize papers src = x
  split; swap; · simp
  rcases x with _ | ⟨T, _ | _⟩ <;> try simp; done
  dsimp only
  cases e : (Dsl.inputsOf spec parameters).find? (·.ties T (Bridge.laidBy (laidOf src)) text)
  · have : (Dsl.inputsOf spec parameters).any (·.ties T (Bridge.laidBy (laidOf src)) text) = false := by simpa using e
    simp [this]
  · have : (Dsl.inputsOf spec parameters).any (·.ties T (Bridge.laidBy (laidOf src)) text) = true := List.any_eq_true.2 ⟨_, List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
    simp [this]
theorem keepSpecified_eq {pin src proofs once batch text tokens build spec parameters a} (h : keepSpecified pin src proofs once batch text tokens build spec parameters = some a) :
    (∃ inputs, Dsl.tiedKey pin src text spec parameters = some inputs) ∧ keepNamed pin src proofs once batch (some text) tokens build = some a :=
  let ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 h; ⟨⟨x, a⟩, b⟩
end KL.Entry
