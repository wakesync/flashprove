-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalText.lean: the served model and its judges in one game. -/
import KL.FinalJudgeAny
import KL.PolicyRoster
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- Told ahead, beside the commitment to the served weights: that to its safeguard, and each judge's name with its two. -/
structure ToldAhead (judges : ℕ) where
  safeguard : Commitment
  name : Fin judges ↪ String
  judge : Fin judges → Commitment × Commitment
/-- The check of klv judge with hold=: the tie, and both one-time proofs with their links. -/
def PickedJudge.hold (picked : PickedJudge) (ids : Commitment × Commitment) (files : ProofFiles × LinkFiles) : DeterministicOracleAlgorithm Bool := let P := picked.protocols
  do pure ((← picked.tie) && (← (AnyFiles.hold P.randomString P.model picked.safeguardPart P.modelLink P.safeguardLink ids files).run.underRule endRule).isSome)
variable (judges : ℕ)
/-- Each proof is of the served model or of a judge, with its files as in bitCheckWithJudge; or a judge's one-time proofs come alone. -/
def bitCheckOfTheText : BitCheck (ToldAhead judges) where
  ClientFiles := (bitCheckOfAnyFiles.ClientFiles ⊕ Fin judges × PickedJudge × Judge.Proof) ⊕ (Fin judges × PickedJudge) × ProofFiles × LinkFiles
  Shared := (bitCheckOfAnyFiles.Shared ⊕ Fin judges × PickedJudge × Judge.Proof) ⊕ Fin judges × PickedJudge
  Evidence := List Bytes
  Reading := (bitCheckOfAnyFiles.Reading ⊕ Fin judges × PickedJudge × Option (Option (Unit × ℕ))) ⊕ Fin judges × PickedJudge
  shared := .map (.map bitCheckOfAnyFiles.shared fun (j, picked, proof) => (j, picked, picked.bitCheck.shared proof)) (·.1)
  slot := Sum.elim (bitCheckWithJudge.slot ∘ .map id (·.2)) fun _ => 0
  check told prompt output
    | .inl (.inl files) => bitCheckOfAnyFiles.check (told.1, told.2.safeguard) prompt output files
    | .inl (.inr (j, files)) => bitCheckWithJudge.check (told.1, told.2.safeguard, told.2.judge j) prompt output (.inr files)
    | .inr ((j, picked), files) => picked.hold (told.2.judge j) files
  read told
    | .inl (.inl shared), evidence => do pure (Option.map (.inl ∘ .inl) ∘ (← bitCheckOfAnyFiles.read (told.1, told.2.safeguard) shared evidence))
    | .inl (.inr (j, shared)), evidence => do pure (Option.map (.inl ∘ .map id (j, ·)) ∘ (← bitCheckWithJudge.read (told.1, told.2.safeguard, told.2.judge j) (.inr shared) evidence))
    | .inr which, _ => pure fun _ => some (.inr which)
variable {judges} in
/-- True of the secrets that the queries up to the telling hold. -/
def TrueOfEach (told : Commitment × ToldAhead judges) (log : QueryLog) (prompt output : List Token) : (bitCheckOfTheText judges).Reading → Prop
  | .inl (.inl reading) => TrueOfItsFiles (·.weights told.1 log) (·.safeguard told.2.safeguard log) prompt output reading
  | .inl (.inr (j, reading)) => TrueOfEither (·.weights told.1 log) (otherSecrets (told.2.safeguard, told.2.judge j) log) prompt output (.inr reading)
  | .inr (j, picked) => (picked.weights (told.2.judge j).1 log).isSome ∧ (picked.safeguard (told.2.judge j).2 log).isSome
end
end KL.Final
