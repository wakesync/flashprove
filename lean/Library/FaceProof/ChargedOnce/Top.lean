-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Top.lean: many proofs at modes of the prover's choice, with links or without, each unlike file charged once.
-/
import FaceProof.ChargedOnce.Paid
import FaceProof.ChargedOnce.Each

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler.Proof.Once
open VerifiableInference HashCore HashCore.Game

theorem bound_left {α β : Type} {f : α → DeterministicOracleAlgorithm β} : ∀ {a : DeterministicOracleAlgorithm α} {n : ℕ}, (a >>= f).asExperimentStep.QueryBound n → a.asExperimentStep.QueryBound n
  | .done _, n, _ => by cases n <;> trivial
  | .query _ _, 0, b => b
  | .query _ _, _ + 1, b => fun d => bound_left (b d)

variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard}
  {claim : Mode → Weights → List Token → List Token → Prop} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields queries n : ℕ}
  {S : modes.RoundByRound extract extract' (fun mode => (modes.at mode).replyGoal (claim mode)) round string charge} (K : S.Regular fields)
  (small : ∀ mode, (modes.batch mode).slots ≤ 2 ^ 32) {naming : ModeNaming Mode} {variants : List Token → List (List Token)} (keeps : naming.Keeps variants n)

theorem gives {mode H c c' b} (shows : K.Shows mode H c c' b.1 b.2) : modes.Gives extract claim mode H c b :=
  let ⟨w, found, _, under, _, m, all⟩ := shows
  ⟨w, found, under, fun slot lt e s => all slot lt e (m ▸ s)⟩

include K small keeps

theorem linked (few : ∀ mode commitment prompt output proof, ((modes.linked mode).check false commitment prompt output proof).run.asExperimentStep.QueryBound queries) (nextToken sample prove) :
    SoundAdaptiveByKinds (modes.compileLinked naming nextToken sample prove) (modes.model.extractor extract) (naming.claim claim) variants (modes.handed naming)
      (chargedOnceError round string charge fields (queries + n * 35)) :=
  Modes.byKinds (A := modes.compileLinked naming nextToken sample prove) K small keeps (fun m π => (modes.batch m).files π.1)
    (fun m c π => modes.keptBatch m c ((modes.batch m).files π.1) π.2 (none, none) (none, none)) (fun m π => modes.file m ((modes.batch m).files π.1) π.2 (none, none) (none, none))
    (fun h c p o π => by
      show (modes.verifyLinked naming c p o π).evaluate h = _
      unfold Modes.verifyLinked
      cases naming p with
      | none => rfl
      | some x =>
        simp only [Option.elim_some, evaluate_bind, evaluate_pure]
        exact congrArg Option.isSome (check_at (protocol := modes.linked x.1) h false c x.2 o π))
    (fun m c π => ⟨_, by have := few m c [] [] π; rwa [check_split'] at this⟩) K.family K.few rfl K.seven
    (fun h H c m π b good of fine e l nb => gives K (K.linked_shows good m of fine nb (Check.does_of_at e) l))
    fun h H c good _ bad => ⟨_, fun m π => modes.part h H c m ((modes.batch m).files π.1) π.2, fun kind _ _ _ _ k e => Modes.part_same kind k e,
      fun m π a l => K.kept_paid good bad c m _ _ a _ _ l⟩

end FlashProve.Compiler.Proof.Once
