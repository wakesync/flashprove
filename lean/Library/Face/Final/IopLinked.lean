-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/IopLinked.lean: what the compiler keeps for verifiers that also take links: soundness, and the same for verdicts.
Limits: nothing here is said of completeness or hiding with links. No run in these games is shown.
-/
import FaceProof.IopLinked

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} (provers : Provers family Secrets Tape) (draws : Draws T Tape)
  (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) {mode : T.Mode} {errors : Errors}
  {bounds : Compiler.Errors} {total : ℝ≥0∞} {queries : ℕ}

/-! ## 1. What the compiler keeps -/

/-- **Soundness with links.** -/
theorem compile_soundWithLinks {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries) :
    SoundForWith (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
      (family.extractor layout) claim (Errors.compiled { bounds with total } queries) :=
  Proof.Family.soundWithLinks provers draws nextToken claims other provider sound regular links few

/-- **The same at every variant of the prompt.** -/
theorem compile_soundAtEachWithLinks {claim} (sound : (family.at mode).RoundByRound ((family.at mode).replyGoal claim) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n) :
    SoundAtEachWith (withLinks ((compile family layout provers draws nextToken claims other).system provider mode) (family.verifyWithLinks layout mode))
      (family.extractor layout) claim variants (Errors.compiled { bounds with total } (queries + n * 35)) :=
  Proof.Family.soundAtEachWithLinks provers draws nextToken claims other provider sound regular links few small variants n fewVariants

/-- **The same for verdicts.** -/
theorem compile_verdictsWithLinks {textOnly IsRight} (guarded : family.safeguard.isSome) (sound : (family.at mode).RoundByRound ((family.at mode).verdictGoal textOnly IsRight) errors)
    (regular : (family.at mode).Regular (layout.at family mode) errors bounds) (links : (family.at mode).RegularLinks (layout.at family mode) errors total)
    (few : ∀ commitment prompt output proof, ((family.linked layout mode).check textOnly commitment prompt output proof).run.asExperimentStep.QueryBound queries)
    (small : (family.at mode).slots ≤ 2 ^ 32) (variants : List Token → List (List Token)) (n : ℕ) (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
    (right : ∀ weights safeguard prompt output verdict, ∀ variant ∈ variants prompt,
      IsRight weights safeguard variant output verdict → IsRight weights safeguard prompt output verdict) :
    VerdictsSound ((family.bitCheckWithLinks layout mode textOnly).trying variants) (family.extractor layout) (family.safeguardExtractor layout) IsRight
      (Errors.compiled { bounds with total } (queries + n * 35 + 34)) :=
  Proof.Family.verdictsWithLinks guarded sound regular links few small variants n fewVariants right

end FlashProve.Iop
