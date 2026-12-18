-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a class, without what rests on the words, has the same protocol. -/
import Direct.BlindSound
import Protocol.Hiding.Batch
import Protocol.Listed
import Direct.Recorded
import Top.Iop
noncomputable section
namespace Readable
open KL List Direct Menu
variable {B : Start} {P : Program} {K : Key}
def Program.Tested (P : Program) : Prop := P.circuit.isSome ∧ wordsNumber ∉ (reachable P.steps.toArray {} (read P) []).1 ∧ opens P ∧ noted P.record
/-- A program that is in form if the words are shown, and passes the test. -/
structure Program.Worded (B : Start) (P : Program) : Prop where
  (tidy : P.Tidy B.worded) (blind : P.Blind (read P)) (words : P.circuit.bind (·.words) = some wordsNumber)
def Key.Worded (K : Key) : Prop := K.weights.commit.Worded K.weights.start ∧ K.batch.Worded K.start ∧ K.listing.batch.Worded K.start
theorem checks_read : ∀ c ∈ P.checks, ids c.terms ⊆ read P := fun c m i u =>
  let ⟨t, a, b⟩ := mem_flatMap.1 u; mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨t, mem_flatMap.2 ⟨c, m, a⟩, b⟩)))
theorem Program.Recorded.blinded (h : P.Recorded) : P.blinded.Recorded := h.like (filter_stays fun _ _ _ => rfl) fun _ => Subset.refl _
theorem Key.listing_blinded : K.blinded.listing = K.listing.blinded := rfl
theorem Key.hides_blinded : K.blinded.hides = K.hides ∧ K.blinded.small = K.small ∧ K.blinded.shared = K.shared := by
  simp only [hides, Committed.hides, small, forall_mem_cons]; exact ⟨rfl, rfl, rfl⟩
/-- **The same protocol.** -/
theorem Key.Worded.parameters (h : K.Worded) (X) : K.blinded.seen.parameters X = K.seen.parameters X := by
  have a (K : Key) (P : Program) c l s i (f : Origin → Origin) (e : f = id ∨ f = Origin.unplaced) :
      K.array l s (f ({ P with circuit := c }.origin X.files i)) = K.array l s (f (P.origin X.files i)) := by
    unfold Program.origin; dsimp only; split <;> try rfl
    rcases e with rfl | rfl <;> split <;> split <;> rfl
  have : K.blinded.seen = { K.seen with weights.commit.circuit := K.weights.commit.blinded.circuit, batch.circuit := K.batch.blinded.circuit } := by
    simp only [Key.seen, Key.blinded]; rw [h.1.blind.seen h.1.words, h.2.1.blind.seen h.2.1.words]
  rw [this]; generalize K.seen = J
  unfold Key.parameters Key.format; dsimp only; congr 1
  · congr 1; exacts [funext₂ fun l _ => by cases l <;> rfl, funext₂ fun _ _ => a J _ _ _ _ _ id (.inl rfl)]
  exacts [funext₃ fun _ _ _ => a J _ _ _ _ _ id (.inl rfl), congrArg (some <| Prod.mk _ ·) (funext₂ fun _ _ => a J _ _ _ _ _ _ (.inr rfl))]
end Readable
