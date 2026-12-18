-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/RoundLink.lean: round-by-round knowledge soundness with links. The one-time proof also shows a property of the anchor with its sample; at anchors with that property a link's proof ties as the one-time proof does.
-/
import Face.RoundForm
import Face.CompilerLink

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Compiler
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict : Type}

/-- TiesAt, and whatever the index is, the anchor with its sample has the property. -/
def Committed.EstablishesAt [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (errors : Bytes → List ℝ≥0∞) (Established : Oracle → Prop)
    (tied : Oracle → Bytes × Bytes → Oracle → Prop) (anchor : Oracle) (point : Bytes) : Prop :=
  ∀ options root answer (copies : ℕ → Oracle), root.length = 32 → answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) →
    (part.rounds string options).Enforces (fun index => Established (sampled (point ++ answer) anchor) ∧ (index.length = part.indexLength → ∀ copy values, 1 ≤ copy →
      copy ≤ part.copies → part.linked index copy values → tied (sampled (point ++ answer) anchor) (index, values) (copies copy)))
      [(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] (errors options)

/-- What one commitment owes for links, at points that separate. -/
structure Committed.LinkSound [DecidableEq Name] (part : Committed Name Secret) (link : LinkProof Name) (round : ℝ≥0∞) (Good : List Bytes → Prop)
    (Separates : Oracle → Bytes → Prop) (errors linkErrors : Bytes → List ℝ≥0∞) (tied : List Bytes → Oracle → Bytes × Bytes → Oracle → Prop) : Prop where
  established : ∃ Established : List Bytes → Oracle → Prop, ∀ string, Good string → ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Separates anchor point →
    part.EstablishesAt string errors (Established string) (tied string) anchor point ∧
    (part.via link).TiesAt string linkErrors (fun anchor data copy => Established string anchor → tied string anchor data copy) anchor point
  regular : (part.via link).Regular round linkErrors

/-- **Round-by-round knowledge soundness with links**: both commitments owe the above, the labels are apart, and total bounds the five proofs with four samples. -/
structure Protocol.RoundByRound.WithLinks {protocol : Protocol Weights Safeguard Verdict} {extract extract' goal} {error : Errors}
    (sound : protocol.RoundByRound extract extract' goal error) (links : protocol.Links) (total : ℝ≥0∞) where
  (modelErrors safeguardErrors : Bytes → List ℝ≥0∞)
  model : protocol.model.LinkSound links.model error.round sound.Good sound.Separates sound.modelErrors modelErrors
    fun string anchor data copy => ∃ weights ∈ extract anchor, sound.Fixes string data copy weights
  safeguard : ∀ part ∈ protocol.safeguard, part.LinkSound links.safeguard error.round sound.Good sound.SeparatesSafeguard sound.safeguardErrors safeguardErrors
    fun string anchor data copy => sound.FixesSafeguard string data copy (extract' anchor)
  labels : (links.model.label :: protocol.label :: protocol.model.label :: protocol.model.sampleLabel ::
    protocol.safeguard.toList.flatMap fun part => [part.label, part.sampleLabel, links.safeguard.label]).Nodup
  sum : ∀ a a' b b' c, (sound.sampleError + (sound.modelErrors a).sum) + (sound.sampleError + (modelErrors a').sum) +
    (protocol.safeguard.elim 0 fun _ => (sound.sampleError + (sound.safeguardErrors b).sum) + (sound.sampleError + (safeguardErrors b').sum)) + (sound.batchErrors c).sum ≤ total

end FlashProve.Compiler
