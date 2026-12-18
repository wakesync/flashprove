-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherIopCompileMany.lean: **what the compiler keeps for many proofs under one commitment**, against a prover that sees each decision: for one protocol, and for any family of public-coin
interactive oracle proofs of the shape of FurtherIopCompile with a regular layout. The games (Face/AdaptiveEach, Face/AdaptiveVerdicts) and round-by-round soundness (Face/Iop, Face/RoundByRound) are our own form.
-/
import FaceProof.IopCompileMany

/-!
LIMITS, first.
- Those of FurtherIopCompile: the random oracle model, classical adversaries, proof system and layout fixed before the hash function is drawn; the bounds on queries (few) are premises on the compiled programs.
- One mode for all proofs of a run; full weights files with each proof, no kept digests, no links. Each check pays the sum of all errors, those of the one-time proofs and samples too, also when the same weights files come again.
- The errors credit proofs of work as the round-by-round errors do. With no proof sent the error is above 0, though nothing can be accepted.
- For proofs the premises are those of soundness for one proof at every variant, and at one proof so is the error. For verdicts they differ from compile_verdicts: the bound is on a reading without evidence, which is the check of the batch; at most 2^32 slots;
  no premise ties a variant's verdict to the prompt, and the verdict is right of the variant that passed; at one answer the error counts 34 queries for each slot, not 34. The two commitments are told together, before the first answer; one check (text or full) for all answers.
- In the statements n bounds the variants of a prompt; the number of proofs is the last argument of the error, and one check is one proof at all its variants.
- A verifier that rejects everything meets the conclusions.
-/

set_option autoImplicit false
open VerifiableInference

namespace FlashProve.Final
open Compiler
variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict} {extract : Oracle → Option Weights}
  {extract' : Oracle → Option Safeguard} {error : Errors} {queries : ℕ}

/-- At one check the error is that of one proof. -/
theorem compiledForMany_one (error : Errors) (checkQueries q : ℕ) : error.compiledForMany checkQueries q 1 = error.compiled checkQueries q := by
  rw [Errors.compiledForMany, Errors.compiled, Nat.cast_one, one_mul, one_mul]

end FlashProve.Final

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {queries : ℕ}

/-- **Soundness for many proofs.** -/
theorem compile_soundAdaptive {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAdaptiveAtEachWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim variants
      (bounds.compiledForMany (queries + n * 35)) :=
  Proof.Family.soundAdaptive provers draws nextToken claims other provider sound regular few small variants n fewVariants

/-- **Verdicts of many answers.** -/
theorem compile_verdictsAdaptive (bitChecking : BitChecking (provers.laidOut family layout draws) other) {textOnly IsRight}
    (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitments shared,
      ((compileBitChecked family layout provers draws nextToken claims other bitChecking).read mode commitments shared []).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    VerdictsSoundAdaptiveAtEach ((compileBitChecked family layout provers draws nextToken claims other bitChecking).bitCheck mode textOnly) variants
      (family.extractor layout) (family.safeguardExtractor layout) IsRight (bounds.compiledForMany (queries + n * 35 + (family.at mode).slots * 34)) :=
  Proof.Family.verdictsAdaptive provers draws nextToken claims other bitChecking sound regular few small variants n fewVariants

end FlashProve.Iop
