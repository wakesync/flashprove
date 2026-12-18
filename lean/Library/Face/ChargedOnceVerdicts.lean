-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/ChargedOnceVerdicts.lean: the game of many answers and their verdicts with a bound on the unlike files of each kind; the bit check at a mode that the files name. Definitions only; statements and limits: Face/Final/CompilerChargesVerdictsOnce.
-/
import Face.ChargedOnce
import Face.AdaptiveVerdicts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace VerifiableInference

/-- AdaptiveProverEach.HandsAtMost for a party. -/
def AdaptiveParty.HandsAtMost {Sent Seen File : Type} (file : Sent → Option File) (most : ℕ) : AdaptiveParty Sent Seen → (handed : Finset File) → Prop
  | .stop, _ => True
  | .query _ next, handed => ∀ answer, (next answer).HandsAtMost file most handed
  | .sample _ next, handed => ∀ draw, (next draw).HandsAtMost file most handed
  | .send sent next, handed => (handed ∪ (file sent).toFinset).card ≤ most ∧ ∀ seen, (next seen).HandsAtMost file most (handed ∪ (file sent).toFinset)

/-- VerdictsSoundAdaptiveAtEach, the same experiment and the same event. Of each kind the provider hands at most so many unlike files, on every path, and ε also reads these bounds. -/
def VerdictsSoundByKinds {Kind File Announced Weights Safeguard : Type} (bitCheck : BitCheck Announced) (variants : List Token → List (List Token))
    (extractor : Commitment → QueryLog → Option Weights) (extractor' : Announced → QueryLog → Option Safeguard)
    (IsRight : Weights → Safeguard → List Token → List Token → bitCheck.Reading → Prop) (file : Kind → bitCheck.ClientFiles → Option File) (ε : ℕ → ℕ → (Kind → ℕ) → ℝ≥0∞) : Prop :=
  ∀ (committerQueries providerQueries answers : ℕ) (most : Kind → ℕ) (State : Type)
    (committer : RandomizedOracleAlgorithm ((Commitment × Announced) × State)), committer.QueryBound committerQueries →
    ∀ provider : State → AdaptiveParty (List Token × List Token × bitCheck.ClientFiles × bitCheck.Evidence)
        (List (List Token × Bool) × (ℕ → Option bitCheck.Reading)),
      (∀ state, (provider state).Bound providerQueries answers) → (∀ state kind, (provider state).HandsAtMost (fun sent => file kind sent.2.2.1) (most kind) ∅) →
      Prob (do
          let ((commitments, state), queryLog) ← committer.withQueryLog
          let checked ← (provider state).interact (bitCheck.answer variants commitments)
          pure (extractor commitments.1 queryLog, extractor' commitments.2 queryLog, checked))
        {(extracted, extracted', checked) | ∃ prompt output files evidence each readings variant,
          ((prompt, output, files, evidence), each, readings) ∈ checked ∧ (variant, true) ∈ each ∧
          ∃ r ∈ readings (bitCheck.slot files), ¬ ∃ weights ∈ extracted, ∃ safeguard ∈ extracted', IsRight weights safeguard variant output r}
        ≤ ε (committerQueries + providerQueries) answers most

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference
variable {Mode Weights Safeguard Verdict : Type} (modes : Modes Mode Weights Safeguard Verdict)

/-- compileBitCheck at the mode that comes with the files; client and bit check take the same mode, and a reading names it. -/
def Modes.bitCheck (textOnly : Bool) : BitCheck where
  ClientFiles := Mode × modes.Proof
  Shared := Mode × ProofFiles
  Evidence := List Bytes
  Reading := Mode × Verdict
  shared files := (files.1, (compileBitCheck (modes.at files.1) textOnly).shared files.2)
  slot files := (compileBitCheck (modes.at files.1) textOnly).slot files.2
  check commitments prompt output files := (compileBitCheck (modes.at files.1) textOnly).check commitments prompt output files.2
  read commitments shared evidence := do
    let readings ← (compileBitCheck (modes.at shared.1) textOnly).read commitments shared.2 evidence
    pure fun slot => (readings slot).map (shared.1, ·)

/-- The same with links (compileBitCheckLinked). -/
def Modes.bitCheckLinked (textOnly : Bool) : BitCheck where
  ClientFiles := Mode × modes.Proof × LinkFiles
  Shared := Mode × ProofFiles × LinkFiles
  Evidence := List Bytes
  Reading := Mode × Verdict
  shared files := (files.1, (compileBitCheckLinked (modes.linked files.1) textOnly).shared files.2)
  slot files := (compileBitCheckLinked (modes.linked files.1) textOnly).slot files.2
  check commitments prompt output files := (compileBitCheckLinked (modes.linked files.1) textOnly).check commitments prompt output files.2
  read commitments shared evidence := do
    let readings ← (compileBitCheckLinked (modes.linked shared.1) textOnly).read commitments shared.2 evidence
    pure fun slot => (readings slot).map (shared.1, ·)

/-- The files of an answer, nothing left out. The bit check reads at the announced commitment and the client refuses files that name another, so the safeguard's commitment in the files is blanked: files unlike only there count once, and the kind sample has one file at most. -/
def Modes.bitChecked (kind : FileKind) (files : Mode × modes.Proof × LinkFiles) : Option (Option Mode × List Bytes) :=
  modes.file files.1 { (modes.batch files.1).files files.2.1 with safeguardCommitment := fun _ => false } files.2.2 (none, none) (none, none) kind

end FlashProve.Compiler
