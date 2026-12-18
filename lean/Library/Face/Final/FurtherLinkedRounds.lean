-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherLinkedRounds.lean: the compiler keeps soundness with links, for any protocol.
Limit: one proof under one pair of commitments, with no proof left out.
-/
import FaceProof.LinkedSound

set_option autoImplicit false

namespace FlashProve.Final
open VerifiableInference Compiler

variable {Weights Safeguard Verdict : Type} {protocol : LinkedProtocol Weights Safeguard Verdict}

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {error : Errors} {total : ENNReal} {queries : ℕ}

/-- **The compiler keeps soundness with links.** -/
theorem compilerSoundWithLinks {claim} {sound : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (regular : sound.Regular)
    (links : sound.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (nextToken sample prove) :
    SoundForWith (compileLinked protocol nextToken sample prove) (protocol.model.extractor extract) claim
      (Errors.compiled { error with total } queries) :=
  Compiler.Proof.compileLinked_sound regular links few

/-- **The same at every variant of the prompt.** -/
theorem compilerSoundAtEachWithLinks {claim} {sound : protocol.RoundByRound extract extract' (protocol.replyGoal claim) error} (regular : sound.Regular)
    (links : sound.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (nextToken sample prove) :
    SoundAtEachWith (compileLinked protocol nextToken sample prove) (protocol.model.extractor extract) claim variants
      (Errors.compiled { error with total } (queries + n * 35)) :=
  Compiler.Proof.compileLinked_soundAtEach regular links few small variants fewVariants

/-- **The same for verdicts**, if a verdict that is right of a variant is right of the prompt. -/
theorem compilerKeepsVerdictsWithLinks {textOnly IsRight}
    {sound : protocol.RoundByRound extract extract' (protocol.verdictGoal textOnly IsRight) error} (regular : sound.Regular)
    (links : sound.WithLinks protocol.links total)
    (few : ∀ commitment prompt output proof, (protocol.check textOnly commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : protocol.slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (bridge : ∀ w g prompt output r, ∀ v ∈ variants prompt, IsRight w g v output r → IsRight w g prompt output r) :
    ∀ part ∈ protocol.safeguard, VerdictsSound ((compileBitCheckLinked protocol textOnly).trying variants) (protocol.model.extractor extract)
      (part.extractor extract') IsRight (Errors.compiled { error with total } (queries + n * 35 + 34)) :=
  fun _ => Compiler.Proof.bitCheckLinked_soundTrying regular links few small variants fewVariants bridge

end FlashProve.Final
