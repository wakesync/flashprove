-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/FurtherIopCompile.lean: what the compiler keeps, for any family of public-coin interactive oracle proofs of this shape (sample, copies, slots,
safeguard) and any regular layout. One extractor serves all modes.
Limits: the random oracle model, classical adversaries, proof system and layout fixed before the hash function is drawn. The bounds on queries (few) are
premises on the compiled programs. Binding of the weights speaks of the openings that are read off drawn values; this reading need not be onto.
-/
import FaceProof.IopCompile

set_option autoImplicit false
open VerifiableInference

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {queries : ℕ}

/-- **Soundness.** -/
theorem compile_sound {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries) :
    SoundForWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim (bounds.compiled queries) :=
  Proof.Family.sound provers draws nextToken claims other provider sound regular few

/-- **Soundness at every variant of the prompt.** -/
theorem compile_soundAtEach {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitment prompt output proof,
      ((compile family layout provers draws nextToken claims other).verify mode commitment prompt output proof).asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) claim variants
      (bounds.compiled (queries + n * 35)) :=
  Proof.Family.soundAtEach provers draws nextToken claims other provider sound regular few small variants n fewVariants

/-- **Binding.** -/
theorem compile_binds (decodes : family.model.Decodes) (regular : (family.model.word.2.tree layout.model.word).Regular)
    (few : ∀ weights drawn, ((family.model.dress layout.model).salted.commit layout.randomString weights drawn).asExperimentStep.QueryBound queries) :
    BindsWith ((compile family layout provers draws nextToken claims other).system provider mode) (family.extractor layout) fun q => Compiler.collisionError (q + queries) :=
  Proof.Family.binds provers draws nextToken claims other provider decodes regular few

/-- **Binding of the safeguard.** -/
theorem compile_bindsSafeguard (bitChecking : BitChecking (provers.laidOut family layout draws) other)
    (each : ∀ scheme ∈ family.safeguard, scheme.Decodes ∧ (scheme.word.2.tree layout.safeguard.word).Regular ∧
      ∀ secret drawn, ((scheme.dress layout.safeguard).salted.commit layout.randomString secret drawn).asExperimentStep.QueryBound queries) :
    Binds ((compileBitChecked family layout provers draws nextToken claims other bitChecking).commitSafeguard mode) (family.safeguardExtractor layout)
      fun q => Compiler.collisionError (q + queries) :=
  Proof.Family.bindsSafeguard provers draws nextToken claims other bitChecking each

/-- **Verdicts, for a client that tries variants**, if a verdict that is right of a variant is right of the prompt. -/
theorem compile_verdicts (bitChecking : BitChecking (provers.laidOut family layout draws) other) {textOnly IsRight}
    (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds)
    (few : ∀ commitments prompt output proof, ((compileBitChecked family layout provers draws nextToken claims other bitChecking).check mode textOnly
      commitments prompt output proof).asExperimentStep.QueryBound queries)
    (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    VerdictsSound (((compileBitChecked family layout provers draws nextToken claims other bitChecking).bitCheck mode textOnly).trying variants)
      (family.extractor layout) (family.safeguardExtractor layout) IsRight (bounds.compiled (queries + n * 35 + 34)) :=
  Proof.Family.verdicts provers draws nextToken claims other bitChecking sound regular few variants n fewVariants right

end FlashProve.Iop
