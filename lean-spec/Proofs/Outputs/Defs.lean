-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.VerifierDescription

/-! What it is for the page's language model to be the function that a setup of the implementation names. -/

namespace Statements

/-- The setup has the one function `P`, which samples plainly from the logits of `M`. -/
structure LanguageModel.Plays (M : LanguageModel) (S : KL.Final.Setup) (P : KL.Ends.Player) : Prop where
  one : S.functions = [P]
  tokens : M.tokens = P.ends.vocabulary
  first : M.firstToken = P.ends.start
  plain : ∀ w : S.Weights, P.sampler w.tensors = .plain P.ends.vocabulary (P.logits w.tensors)
  logits : ∀ (w : S.Weights) (text : List ℕ), (∀ u ∈ text, u < M.tokens) →
    M.logits w.tensors text = P.logits w.tensors text

/-- In every room, the page's model is the implementation's function. `Proofs.Outputs.Valid` has the
consequences, and `VerifierDescription.outputsAgree` in `Proofs.Outputs.Models` proves it for the page's models. -/
structure ParsedVerifierDescription.OutputsAgree {scope} (files : ParsedVerifierDescription scope) : Prop where
  plays : ∀ i, ∃ P, files.model.Plays (files.rooms.setup i) P

end Statements
