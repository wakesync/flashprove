-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsHeads.lean: what the one-time proofs and links give a batch. -/
import KL.KlvMany
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat
variable {T : Papers} {M : Meaning} {round total : ℚ≥0} {R : Ready}
theorem heads_eq {inp} (log rule) (h : prepared T true round total = some R) (c c') (f : Shared) (later : Option ByteArray × Option ByteArray) : let S := T.reading M inp; let s := (drawString T.index.pieces).evaluate (hashBy rule)
    let at' {W} (part : Committed ℕ W) l c w x n := (Check.at (hashBy rule) (part.resolve l s c (L w) none (Option.map L x) none)).bind fun q => Check.at (hashBy rule) (part.check s c q.1 (L n) q.2)
    at' (S.model.scheme.dress S.model.schemeLayout).salted ⟨"link", S.model.scheme.rounds S.model.schemeLayout true⟩ c f.weights later.1 f.names =
      File.linked (blake rule) (Hash.drawn rule) (T.model.committed false) "link" (once T log {} T.model (R.model false)) (tied T log {} T.model true (R.model true)) c f.weights later.1 f.names ∧
    at' (S.indexScheme.dress S.guardLayout).salted ⟨"link2", S.indexScheme.rounds S.guardLayout true⟩ c' f.guardWeights later.2 f.guardNames =
      File.linked (blake rule) (Hash.drawn rule) (T.guard.committed true) "link2" (once T log T.index T.guard (R.guard false)) (tied T log T.index T.guard true (R.guard true)) c' f.guardWeights later.2 f.guardNames := by
  obtain ⟨-, -, A, -⟩ := prepared_safe (M := M) h
  intro S s
  have m := (File.linked_eq (s := s) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.model.scheme.dress S.model.schemeLayout).salted ⟨"link", S.model.scheme.rounds S.model.schemeLayout true⟩
    (once_eq fits.2.1 (A false false) log) (tied_eq fits.2.1 (A false true) log) c f.weights later.1 f.names).trans (show _ = File.linked _ _ (T.model.committed false) _ _ _ _ _ _ _ from rfl)
  have g := (File.linked_eq (s := s) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.indexScheme.dress S.guardLayout).salted ⟨"link2", S.indexScheme.rounds S.guardLayout true⟩
    (fun o => (index_once S _ o).trans (once_eq (fits.2.2.2 rule) (A true false) log o)) (fun o => (index_rounds S _ _ o).trans (tied_eq (fits.2.2.2 rule) (A true true) log o)) c' f.guardWeights later.2 f.guardNames).trans (show _ = File.linked _ _ (T.guard.committed true) _ _ _ _ _ _ _ from rfl)
  exact And.intro m g
end KL.Klv
