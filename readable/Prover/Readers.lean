-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The masks that the prover of a batch gives its readers. -/
import Direct.BatchKind
import Direct.BatchModed
import Prover.LongReaders
noncomputable section
namespace Readable.Direct
open KL Finset
abbrev Received := Bool → ℕ → List ℕ → (ℕ → ℕ → F) → F
/-- **A reader's mask**, from the notes, the tape, and its arrays and the lists σ. -/
def readerMask (future : List ℕ → List ℕ) (T : Ends.Terms) (slots : ℕ) (names : List ℕ) (receiving : Leaves F → Received)
    (numbers : ℕ → ℕ → F) (σ : Leaves F) (_ : List ℕ) : F :=
  (["number", "reveal"].map fun name => let n := T.keys.idxOf name + 1
  ∑ s ∈ range slots, let x := future [n, s, 0]; overAll names fun is =>
    σ (ownNumber n) [names.prod * s + KL.flat (tops names) is] *
    receiving σ (x[3]! ≠ 0) s is fun c i => numbers (2 * x[0]! + 2) (x[1]! + x[2]! * c + i)).sum
section
variable (K : Menu.Class)
/-- In a class, requests of several chunks go by their slot and are told the sum over cards. Others go by card and first span. -/
def _root_.Readable.Menu.Class.names : Axes := let _ := K.ends; if K.chunks > 0 then [] else [Model.card, Model.span]
def _root_.Readable.Menu.Class.toSpans : Receiving := fun layout total s is told => if total then ∑ i ∈ range K.spans,
  (if is[1]! = (layout false).getD (K.slots * K.spans * is[0]! + (K.spans * s + i)) 0 then (1 : F) else 0) * told is[0]! i
  else told is[0]! is[1]!
def _root_.Readable.Menu.Class.receiving : Receiving :=
  if K.chunks > 0 then fun _ _ _ _ told => ∑ c ∈ range 8, told c 0 else K.toSpans
end
/-- Readers receive what the seating of the batch's text says, in the layout that the lists show. -/
def _root_.Readable.Inputs.Masks (x : Readable.Inputs) (J : Roll.Job)
    (mask : (List ℕ → List ℕ) → (ℕ → ℕ → F) → Leaves F → Values) : Prop :=
  (∃ M : Model, ∃ names rows receiving, (∀ [Setting], ∃ seating plan start, Functions x M seating plan start ∧
      ∀ m, Setting.layout = J.lay m → Makes seating (·.Like names rows receiving)) ∧
    mask = (readerMask · M.terms M.slots (sizes names) (receiving <| J.layoutIn ·))) ∨
  (∃ K lines, (K, lines) ∈ x.menu ∧ mask = (readerMask · K.terms K.ends.slots (sizes K.names) (K.receiving <| J.layoutIn ·))) ∨
  (∃ M : Bfloat, (x.IsExact M ∨ ∃ H, x.IsHybrid H ∧ M = H.toBfloat) ∧ ∃ names rows receiving,
    (∀ [Setting] m, Setting.layout = J.lay m → Makes Bfloat.seating.V (·.Like names rows receiving)) ∧
    mask = (readerMask · M.terms M.slots (sizes names) (receiving <| J.layoutIn ·))) ∨
  ∃ M : Far, x.IsFar M ∧ mask = Chain.readerMask
end Readable.Direct
