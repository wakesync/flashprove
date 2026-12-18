-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import Proofs.Earlier.HonestService
import Proofs.Formats.Alike
import Proofs.Outputs.Valid
import Proofs.Setup.Facts

/-! Every room plays the model of the first. -/

namespace Statements.ParsedVerifierDescription
open KL.Final

/-- Scopes whose models are the implementation's functions. -/
class _root_.Proofs.KnownOutputs (scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel) : Prop where
  agree : ∀ files : ParsedVerifierDescription scope, files.OutputsAgree

instance : Proofs.KnownOutputs constrainedModelOf := ⟨fun files => ⟨fun i => by
  obtain ⟨P, one, e⟩ := gives_iff.1 (Proofs.Formats.gives_at files i)
  have m : files.model = ⟨P.ends.vocabulary, P.ends.start, P.logits⟩ := congrArg (·.model) e
  exact ⟨P, one, by rw [m], by rw [m], fun w => Proof.oneRace w (Proofs.Outputs.format_of_one one w).2.1, fun _ _ _ => by rw [m]⟩⟩⟩

theorem full_outputsAgree {scope} [k : Proofs.KnownOutputs scope] (files : ParsedVerifierDescription scope) : files.OutputsAgree := k.agree files

theorem full_tokensAgree {scope} [Proofs.KnownOutputs scope] (files : ParsedVerifierDescription scope) : files.TokensAgree :=
  have O := files.full_outputsAgree
  ⟨fun i => (O.plays i).elim fun _ h => congrArg List.length h.one, O.tokens, O.firstToken⟩

end Statements.ParsedVerifierDescription
