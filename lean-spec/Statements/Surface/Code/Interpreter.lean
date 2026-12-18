-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Earlier.Explicit
import Statements.Surface.Labels
import Proofs.Closed.AnyKeys
import Proofs.Closed.TwinKeys
set_option autoImplicit false
namespace Statements.Surface
open KL.Klv

/-- What the verifier holds: the programs of commit and link proofs from the commitments' texts, the rest from the batch's, and the labels in their places. -/
def VerifierText.kept (T : VerifierText) (labels : List Bytes) : Option Kept := do
  let k ← readKept T.batch.toByteArray
  let w ← readKept T.weights.toByteArray
  let s ← readKept T.safeguard.toByteArray
  let l i := labels.getD i []
  let half (h : Half) i := { h with frame := l i, bound := l (i + 1), indexFrame := l (i + 2) }
  pure { k with
    papers := { k.papers with model := half w.papers.model 2, guard := half s.papers.guard 5, describe := l 0, indexFrame := l 1 }
    model := w.model, link := w.link, guard := s.guard, guardLink := s.guardLink }

/-- The black box that runs verifier texts. -/
def textInterpreter : TextInterpreter where
  verify T labels layout key C C' π requests bySlot := match T.kept labels with
    | some k => Proofs.Closed.runKeyed k false layout key C ⟨π.weights, π.safeguard, C', π.batch, []⟩ requests bySlot
    | none => (requests.map fun _ => false, bySlot.map fun _ => false)
  sameWeights T labels C C₀ r π part := (T.kept labels).any fun k =>
    Proofs.ClosedTwin.runTwinKeyed k false C C₀ r ⟨π.weights, π.safeguard, C₀, π.batch, part.1⟩ part.2
  classDigest T := .ofList (((readKept T.batch.toByteArray).elim [] (·.papers.states)).map UInt8.toChar)

end Statements.Surface
