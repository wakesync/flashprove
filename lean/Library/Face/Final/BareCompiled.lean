-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/BareCompiled.lean: soundness of the hashed protocol with NO credit for proofs of work. Two forms: the compiled verifier, with the tests of work not charged as tries; the same verifier with every test of work granted.
LIMITS FIRST. Not claimed.
(1) Tests of work pay nothing in the first term, but ALL queries, the tests too, stay in the squared term. That tests without number gain nothing is not stated at either verifier: against the granting one no test is needed, but one that is asked counts in q there too. For a committer it is not to be expected at these extractors, which read logged queries whatever their tag (by reading). In the games with many checks a prover sees the decisions of the verifier that it plays against, so the two games differ.
(2) The verifier that grants the tests still reads each number, refuses it from 2^(b+9) on and takes it into the state. It is the program with the digest 0 at every input of odd length whose last byte is 44 or 172; no other way to weaken a check is covered.
(3) One commitment (for verdicts one pair, one check, text or full), at most 256 variants of a prompt. Not restated: kept digests and helper files, links, ties, lists, boards and judges (whose errors credit further work), seeds, pools, a fixed public string, the forms at a noise function and under one oracle. The sort goes by the last byte, here 2 or 130; a repeated query counts again. Nothing is stated of hiding without work.
(4) Nothing says that the bounds are reached.
Random oracle; upper bounds, not attacks; definitions, not programs. Nothing was run.
-/
import FaceProof.BareCompiled.GrantedGame
import FaceProof.AdaptiveEachOne
import Face.HidesLinks
import Face.ProofServiceArgument
import FaceProof.IdealNoiseEnds
import FaceProof.IdealNoiseNumerals
import FaceProof.FurtherScored
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Probability.Independence.InfinitePi
import Face.Final.FurtherIopCompileMany
import QuickProof.ChMatHash
import Face.Final.IopLinked
import Face.ServiceGivesArgument

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Final
open Compiler

section
variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors} {queries n : ℕ}

/-- **The compiler without credit for work**, for any protocol of at most 2^32 slots whose verifier's queries are bounded; the term for collisions counts all q. If the protocol with its work left out is round-by-round sound and regular at some errors, then the compiled protocol WITH its work is sound at these errors, the error of a state being paid for the s queries that move a state alone. The same holds of the verifier and the bit check that grant every test. No bound on the bits is asked. -/
theorem compilerSoundWithoutCredit (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    (∀ {claim} {sound : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.replyGoal claim) error}, sound.Regular →
      (∀ commitment prompt output proof, (protocol.verify commitment prompt output proof).asExperimentStep.QueryBound queries) → ∀ nextToken sample prove,
      let ε (s q proofs : ℕ) := s * error.round + proofs * error.total + error.string + Compiler.collisionError (q + proofs * (queries + n * 35))
      SoundAdaptiveCounting (compile protocol nextToken sample prove) (protocol.model.extractor extract) claim variants MovesState ε ∧
      SoundAdaptiveCounting (grantingWork (compile protocol nextToken sample prove)) (protocol.model.extractor extract) claim variants MovesState ε) ∧
    ∀ {textOnly IsRight} {sound : protocol.withoutWork.RoundByRound extract extract' (protocol.withoutWork.verdictGoal textOnly IsRight) error}, sound.Regular →
      (∀ commitments shared, ((compileBitCheck protocol textOnly).read commitments shared []).asExperimentStep.QueryBound queries) → ∀ part ∈ protocol.safeguard,
      let ε (s q answers : ℕ) := s * error.round + answers * error.total + error.string + Compiler.collisionError (q + answers * (queries + n * 35 + protocol.slots * 34))
      VerdictsSoundAdaptiveCounting (compileBitCheck protocol textOnly) variants (protocol.model.extractor extract) (part.extractor extract') IsRight MovesState ε ∧
      VerdictsSoundAdaptiveCounting (bitCheckGrantingWork (compileBitCheck protocol textOnly)) variants (protocol.model.extractor extract) (part.extractor extract') IsRight MovesState ε :=
  ⟨fun regular few _ _ _ => ⟨Compiler.Proof.compile_soundFreeTests regular few small variants fewVariants, Compiler.Proof.compile_soundGranted regular few small variants fewVariants⟩,
    fun regular few _ m => ⟨Compiler.Proof.bitCheck_soundFreeTests regular few small variants fewVariants m, Compiler.Proof.bitCheck_soundGranted regular few small variants fewVariants m⟩⟩
end

end FlashProve.Final
