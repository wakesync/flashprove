-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.SharedPlays
import Proofs.Extra.LiftDrafts

/-! The implementation's simulator, which also makes packages late. -/

noncomputable section
namespace Proofs.Core.Shared
open Proofs.Joint Proofs.Core.At
open FlashProve.Compiler (openingAt bitsInTurn)

structure LateStand (Mode A : Type) (slots : Mode → Option ℕ) extends Stand Mode A slots where
  join : M → List Bool → Option (List Bool × List ℕ)
  joins : ∀ m c, join (mode m) c = (slots m).map fun _ => (c, List.range c.length)
  shower : Shower (I := keyedFace M B') () openingAt bitsInTurn (2 ^ 24) program join

end Proofs.Core.Shared
