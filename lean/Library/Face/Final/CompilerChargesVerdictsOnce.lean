-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/Final/CompilerChargesVerdictsOnce.lean: **the compiler, verdicts of many answers under one pair of commitments, each unlike file charged once**: any protocol with a safeguard, a mode for each answer, links or none, a provider that sees each decision and each reading. No protocol is named. The game (Face/ChargedOnceVerdicts) is our own form.
-/
import FaceProof.ChargedOnce.Verdicts

/-!
LIMITS, first. Not claimed.
- **The counts are bounds on the provider, on every path, and a cheat picks them**; no client that holds files is defined here. Against any provider each count is the number of answers, but for the two samples. Upper bounds, not attacks.
- Those of CompilerChargesOnce on what a file is (but that the safeguard's commitment is blanked and pays one sample), on the model, the modes and the collision term. The statement without links asks the premises on links too, also at one mode; compilerKeepsVerdictsAdaptive is not shown to follow. Those of FurtherIopCompileMany on verdicts: the two commitments are told together, before the first answer; one check (text or full) for all answers; the verdict is right of the variant that passed; the bound on queries (few) is on a reading without evidence, which is the check of the batch.
- The provider picks the mode, which comes with the files; nothing ties it to the prompt, and a client that wants one compares it itself. Client and bit check take the same mode and files; the variants of a prompt are the same at all modes. slots bounds the slots of every mode, and each answer counts 34 queries for each in the collision term. Nothing is left out at a kept digest.
- A file counts when it is handed, whatever the answer. The kind sample has one file at most (oneSampleOfTheSafeguard). A bit check that reads nothing meets the conclusions.
-/

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Final
open Compiler
variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict}

/-- All answers name the same sample, or none. -/
theorem oneSampleOfTheSafeguard (files other) : modes.bitChecked .sample files = modes.bitChecked .sample other := by
  simp [Modes.bitChecked, Modes.file]

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {textOnly : Bool}
  {IsRight : Mode → Weights → Safeguard → List Token → List Token → Verdict → Prop} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields queries n slots : ℕ}
  {sound : modes.RoundByRound extract extract' (fun mode => (modes.at mode).verdictGoal textOnly (IsRight mode)) round string charge} (regular : sound.Regular fields)
  (small : (∀ mode, (modes.batch mode).slots ≤ slots) ∧ slots ≤ 2 ^ 32) {variants : List Token → List (List Token)} (fewVariants : ∀ prompt, (variants prompt).length ≤ n)
include regular small fewVariants

/-- **Without links.** -/
theorem compilerChargesVerdictsOnce
    (few : ∀ mode commitments shared, ((compileBitCheck (modes.at mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) :
    ∀ part ∈ modes.safeguard, VerdictsSoundByKinds (modes.bitCheck textOnly) variants (modes.model.extractor extract) (part.extractor extract')
      (fun weights safeguard prompt output reading => IsRight reading.1 weights safeguard prompt output reading.2)
      (fun kind files => modes.bitChecked kind (files.1, files.2, none, none)) (chargedOnceError round string charge fields (queries + n * 35 + slots * 34)) :=
  fun _ mem => Compiler.Proof.Once.verdictsPlain regular small fewVariants mem few

/-- **With links.** -/
theorem compilerChargesVerdictsOnceWithLinks
    (few : ∀ mode commitments shared, ((compileBitCheckLinked (modes.linked mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) :
    ∀ part ∈ modes.safeguard, VerdictsSoundByKinds (modes.bitCheckLinked textOnly) variants (modes.model.extractor extract) (part.extractor extract')
      (fun weights safeguard prompt output reading => IsRight reading.1 weights safeguard prompt output reading.2)
      modes.bitChecked (chargedOnceError round string charge fields (queries + n * 35 + slots * 34)) :=
  fun _ mem => Compiler.Proof.Once.verdictsLinked regular small fewVariants mem few

end FlashProve.Final
