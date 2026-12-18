-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundTies.lean: the one-time proof ties at the point that is drawn after the anchor, but for the error of the sample.
-/
import Face.RoundByRound

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler
open VerifiableInference

variable {Name Secret Weights Safeguard Verdict : Type}

def Committed.Ties [DecidableEq Name] (part : Committed Name Secret) (string : List Bytes) (sampleError : ℝ≥0∞) (errors : Bytes → List ℝ≥0∞)
    (tied : Oracle → Bytes × Bytes → Oracle → Prop) : Prop :=
  ∀ anchor, part.anchor.2.Holds anchor →
    chance (List.range 1) (fun point => ¬ part.TiesAt string errors tied anchor point.flatten) ≤ sampleError

theorem Committed.ties_of_samples [DecidableEq Name] {part : Committed Name Secret} {string sampleError errors tied Separates}
    (sample : part.Samples Separates sampleError)
    (at_ : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Separates anchor point → part.TiesAt string errors tied anchor point) :
    part.Ties string sampleError errors tied := fun anchor holds => by
  refine le_trans ?_ (sample anchor holds)
  unfold chance eventProbability
  refine MeasureTheory.OuterMeasure.mono _ fun value no yes => no (at_ anchor _ holds ?_ yes)
  simp [List.range_succ, List.attach, List.attachWith, digestBytes, littleEndian]

variable {protocol : Protocol Weights Safeguard Verdict} {extract extract' goal} {error : Errors}
  (sound : protocol.RoundByRound extract extract' goal error)

theorem Protocol.RoundByRound.ties_model (string) (good : sound.Good string) :
    protocol.model.Ties string sound.sampleError sound.modelErrors fun anchor data copy => ∃ weights ∈ extract anchor, sound.Fixes string data copy weights :=
  Committed.ties_of_samples sound.sample.1 (sound.model string good)

theorem Protocol.RoundByRound.ties_safeguard (string) (good : sound.Good string) : ∀ part ∈ protocol.safeguard,
    part.Ties string sound.sampleError sound.safeguardErrors fun anchor data copy => sound.FixesSafeguard string data copy (extract' anchor) :=
  fun part mem => Committed.ties_of_samples (sound.sample.2 part mem) (sound.safeguard string good part mem)

end FlashProve.Compiler
