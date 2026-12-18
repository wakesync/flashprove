-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Sound
import Proofs.Goals.ExtraDecoding

/-! Scores under constraints that are named later. -/

open Statements Proofs.Extra.Transport Proofs.Core

theorem Proofs.Extra.scoresAlone : RarelyFooledRepeatedly (fun C (π : AnyProof flashProveTranslator) => π.accepted C)
    (fun C Q π accepted => accepted ∧ ¬ π.MeetsScore modelExtractor C Q) errorForAnyProtocol := by
  have e : errorWithSafeguards 0 = errorForAnyProtocol := by funext n k; simp [errorWithSafeguards]
  exact fooled Prod.fst (fun C => (C, finZeroElim)) (fun h x m => accepted_eq h x m) (fun _ _ _ _ b => ⟨b.1, fun ⟨a, w, u, v, _⟩ => b.2 ⟨a, w, u, v⟩⟩) (e ▸ inTurns (l := 0))

theorem Proved.scoresAreSoundAlone : delta% Statements.Goal.scoresAreSoundAlone :=
  ⟨modelExtractor, safeguardExtractor, flashProveBindsAndIsSound, Proofs.Extra.scoresAlone⟩
