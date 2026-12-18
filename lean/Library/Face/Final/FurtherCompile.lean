-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherCompile.lean: what the compiler keeps, for any family of protocols. One extractor serves all modes.
Limits: the random oracle model, classical adversaries, protocols fixed before the hash function is drawn.
-/
import FaceProof.CompileComplete

set_option autoImplicit false
open VerifiableInference

namespace FlashProve.Compiler.Protocols
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Protocols T Safeguard Verdict}
  (provers : Provers family Secrets Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles family Tape) (provider : T.Provider) {mode : T.Mode} {decode : Oracle → Option T.Weights} {decode' : Oracle → Option Safeguard}
  {error : Errors} {queries : ℕ}

/-- **Soundness.** -/
theorem compile_sound {claim} {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).replyGoal claim) error}
    (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, ((family.protocol mode).verify commitment prompt output proof).asExperimentStep.QueryBound queries) :
    SoundForWith ((compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode) claim
      (error.compiled queries) :=
  Proof.family_sound provers nextToken claims other provider regular few

/-- **Soundness at every variant of the prompt.** -/
theorem compile_soundAtEach {claim} {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).replyGoal claim) error}
    (regular : sound.Regular)
    (few : ∀ commitment prompt output proof, ((family.protocol mode).verify commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.protocol mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ)
    (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith ((compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode) claim
      variants (error.compiled (queries + n * 35)) :=
  Proof.family_soundAtEach provers nextToken claims other provider regular few small variants n fewVariants

/-- **Binding.** -/
theorem compile_binds (opens : family.offline.model.Opens decode)
    (few : ∀ weights randomness, (family.offline.model.commit family.offline.randomString weights randomness).asExperimentStep.QueryBound queries) :
    BindsWith ((compile family provers nextToken claims other).system provider mode) (family.offline.model.extractor decode)
      fun q => collisionError (q + queries) :=
  Proof.binds_reading family.randomness (Final.compilerBinds opens few) provers.sample

variable (bitChecking : BitChecking provers other)

/-- **Verdicts, for a client that tries variants**, if a verdict that is right of a variant is right of the prompt. -/
theorem compile_verdicts {textOnly IsRight}
    {sound : (family.protocol mode).RoundByRound decode decode' ((family.protocol mode).verdictGoal textOnly IsRight) error} (regular : sound.Regular)
    (few : ∀ commitments prompt output proof,
      ((compileBitCheck (family.protocol mode) textOnly).check commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    ∀ part ∈ family.offline.safeguard,
      VerdictsSound (((compileBitChecked family provers nextToken claims other bitChecking).bitCheck mode textOnly).trying variants)
        (family.offline.model.extractor decode) (part.extractor decode') IsRight (error.compiled (queries + n * 35 + 34)) :=
  Proof.family_verdicts provers nextToken claims other bitChecking regular few variants n fewVariants right

end FlashProve.Compiler.Protocols
