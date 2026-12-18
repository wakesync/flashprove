-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherRoundEach.lean: the compiler's theorems for one proof checked at several prompts.
-/
import Face.Final.FurtherRounds
import FaceProof.RoundEach
import Face.Seed
import FaceProof.RoundSplice
import FaceProof.SimulatorComposed
import Face.Numbering
import FaceProof.ProverBitCheckFits
import FaceProof.LookAlike
import Quick.RunNoise8
import Face.NamedSimulator
import FaceProof.GradingLift
import HashCoreProof.Sh.PrintedSound

/-!
The compiler's theorems for one proof checked at several prompts.
Each claim's check repeats the batch's hash queries, and the batch enforces the goal for all prompts of one seal at once, so
the error is that of one check, with 35 more queries of the verifier for each claim, and for verdicts the bit check's 34 more.
Honest runs in the compiler's games are not shown here.
-/

set_option autoImplicit false
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Final
open Compiler

section
variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors} {queries : ℕ}

/-- **The compiler keeps soundness at every variant**, at the error of one check, for a round-by-round sound, regular protocol of at most 2^32 slots whose verifier's queries are bounded: one proof checked at every variant of its prompt
(at most n variants) is accepted at a variant whose claim fails with chance at most the compiled error, whose verifier's queries are
one check's and 35 more for each variant. The variants need not share anything: the goal covers every prompt sealed as the slot's, and a variant
sealed otherwise opens the leaf only by a collision. -/
theorem compilerSoundAtEach {claim} {sound : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (nextToken sample prove) :
    SoundAtEachWith (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim variants
      (error.compiled (queries + n * 35)) :=
  Compiler.Proof.compile_soundAtEach regular few small variants fewVariants

/-- **The compiler keeps the soundness of verdicts for a client that tries variants**, at the error of one check with 35 more
queries for each variant and 34 for the bit check, if a verdict right of a variant is right of the prompt. -/
theorem compilerKeepsVerdictsTrying {textOnly IsRight}
    {sound : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error} (regular : sound.Regular)
    (few : ∀ commitments prompt output proof,
      ((compileBitCheck protocol textOnly).check commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (bridge : ∀ w g prompt output r, ∀ v ∈ variants prompt, IsRight w g v output r → IsRight w g prompt output r) :
    ∀ part ∈ protocol.safeguard, VerdictsSound ((compileBitCheck protocol textOnly).trying variants) (protocol.model.extractor extract)
      (part.extractor extract') IsRight (error.compiled (queries + n * 35 + 34)) :=
  fun _ m => Compiler.Proof.bitCheck_soundTrying regular few variants fewVariants bridge m

end

end FlashProve.Final
