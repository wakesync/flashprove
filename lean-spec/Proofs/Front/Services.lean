-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.FlashProveInterpreter
import Proofs.Earlier.Core
import Proofs.Formats.Theorems
import Proofs.Front.Claims
import Proofs.Own.Theorems

/-! The services of the provers that checked plans name. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Front
open Statements

variable {V : ParsedVerifierDescription}

theorem blind (T : Tables V) (X alone classes) : (T.provers X alone classes).DrawWithoutQueries :=
  have two {a b c d} : RandomizedAlgorithm.QueryBound (do
      let ρ ← RandomTape.sample a b
      let ρ' ← RandomTape.sample c d
      pure fun g : Bool => if g then ρ' else ρ) 0 :=
    Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_after (fun _ => trivial) fun _ => Keys.bound_pure ..
  ⟨two, two, fun _ _ => trivial⟩

end Proofs.Front
