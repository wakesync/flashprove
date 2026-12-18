-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/IopChargesOnce.lean: **the compiler on a family of interactive oracle proofs: many proofs under one commitment, a mode for each, links or none, each unlike file charged once.** No protocol is named. The game, round-by-round soundness and regular layouts (Face/ChargedOnce, Face/IopChargedOnce) are our own form.
-/
import FaceProof.ChargedOnce.Iop
import Face.Final.CompilerChargesOnce

/-!
LIMITS, first. Not claimed. The premises are met only at small examples without errors, not at FlashProve's proof system.
- **The counts are bounds on the prover, on every path, and a cheat picks them.** Against any prover each count is the number of proofs, and only the model's sample is paid once (compile_soundAtNamedModes). One-time files count once against any prover only for a client that holds those that came with the commitment; no program is tied to it. Upper bounds, not attacks. The counts bind on every path of the prover, also on paths that no hash function gives.
- All limits of CompilerChargesOnce, from which these statements follow, and of FurtherIopCompile: what a file is (Modes.file), one commitment to the model, replies only, nothing left out at a kept digest, the random oracle model, proofs of work credited in the charges, bounds on queries as premises, the checks' queries in the collision term at every proof.
- The premises are for the whole family: one set of good strings and one pair of relations for all modes. They give round-by-round soundness at each mode; the converse is shown where the strings and relations of one mode give those of the others, at the same errors. Regular layouts at finitely many modes give a regular layout of the family, at two places a mode, where the modes are apart, charges bound the parts and each mode is regular with links; the way back is not stated. The premises are asked of all modes, also of those that no prompt names. Both statements of section 1 ask the premises on links. The honest prover of these systems makes no link, and no statement reads it.
- A verifier that rejects everything meets the conclusions, and proofs that always reject meet the premises. No run in these games is shown here.
-/

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Iop
open Compiler
variable {T : ServiceTypes} {Safeguard Verdict Secrets : Type} {Tape : T.Mode → Type} {family : Family T.Mode T.Weights Safeguard Verdict}
  {layout : FamilyLayout T.Mode family.Name T.Proof} {errors : FamilyErrors T.Mode} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields : ℕ}

section
variable (provers : Provers family Secrets Tape) (draws : Draws T Tape) (nextToken : T.Mode → T.Weights → List Token → Option Token) (claims : ServiceClaims T)
  (other : OtherFiles (laidOut family layout provers draws) Tape) (provider : T.Provider) (someMode : T.Mode) {claim : T.Mode → T.Weights → List Token → List Token → Prop}
  (sound : family.RoundByRound (fun mode => (family.at mode).replyGoal (claim mode)) errors) (regular : family.Regular layout errors round string charge fields)
  (small : ∀ mode, (family.batch mode).slots ≤ 2 ^ 32) {naming : ModeNaming T.Mode} {variants : List Token → List (List Token)} {queries n : ℕ} (keeps : naming.Keeps variants n)
include sound regular small keeps

variable (few : ∀ mode commitment prompt output proof, ((family.linked layout mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries)
include few

/-- **With links**: each proof may bring a link for the model, the safeguard, both or none. At a named mode the verifier is Family.verifyWithLinks. -/
theorem compile_chargesOnceWithLinks :
    SoundAdaptiveByKinds (withLinks ((compile family layout provers draws nextToken claims other).atNamedMode provider someMode naming) ((family.modes layout).verifyLinked naming))
      (family.extractor layout) (naming.claim claim) variants ((family.modes layout).handed naming) (chargedOnceError round string charge fields (queries + n * 35)) :=
  Proof.Once.linked provers draws nextToken claims other provider someMode sound regular small keeps few

/-! ## 2. Against any prover -/

/-- **No bound on files**: every kind is paid at every proof, the safeguard's kinds only where there is one. -/
theorem compile_soundAtNamedModes :
    SoundAdaptiveAtEachWith (withLinks ((compile family layout provers draws nextToken claims other).atNamedMode provider someMode naming) ((family.modes layout).verifyLinked naming))
      (family.extractor layout) (naming.claim claim) variants fun q proofs => chargedOnceError round string charge fields (queries + n * 35) q proofs fun kind =>
        if family.safeguard = none ∧ kind ∈ [FileKind.sample, .safeguardOffline, .safeguardLink] then 0 else proofs :=
  (compile_chargesOnceWithLinks provers draws nextToken claims other provider someMode sound regular small keeps few).any _ fun kind ⟨no, m⟩ p π => by
    unfold Modes.handed
    cases naming p with
    | none => rfl
    | some x => cases kind <;> simp_all [Modes.file]

end

/-- **A regular layout keeps the family's premise** within round, string and charge: the premises sound and regular of CompilerChargesOnce. -/
theorem laidOutForAllModes {goal} (sound : family.RoundByRound goal errors) (regular : family.Regular layout errors round string charge fields) :
    ∃ compiled : (family.modes layout).RoundByRound family.model.extract family.offline.extractSafeguard goal round string charge, compiled.Regular fields :=
  ⟨_, Proof.Once.laidOutModes_regular sound regular⟩

end FlashProve.Iop
