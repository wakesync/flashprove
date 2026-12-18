-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Face/SimulatorLinks.lean: the core of Face/Simulator, for a service with links.
-/
import Face.HidingAtString
import Face.ServiceLinks

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference
variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- The programs of the core, with one that makes the link with a given number. -/
structure LinkingDrafter (Mode Published Outcome Verdict Report : Type) (verdictOf : Report → Option Verdict)
    extends Drafter Mode Published Outcome Verdict Report verdictOf where
  link : Kept → ℕ → RandomizedOracleAlgorithm (List ProofFiles × Kept)

def LinkingDrafter.simulator (core : LinkingDrafter Mode Published Outcome Verdict Report verdictOf) (table : Table) (slots : ℕ) :
    LinkingSimulator (proofsOnly Mode Published Report) (List ProofFiles) (List Bool × List (Fin slots)) (List Report) :=
  { core.simulatorFrom table slots with
    link := fun (table, kept, drafts) number => ((core.link kept number).answeredBy Table.answer table).map fun made => (made.1.1, made.2, made.1.2, drafts) }

/-- The core that drafts as the given one until its first link, and after a link by what the link has left. -/
def Drafter.linking (before : Drafter Mode Published Outcome Verdict Report verdictOf) {Current : Type}
    (link : before.Kept → ℕ → RandomizedOracleAlgorithm (List ProofFiles × Current))
    (after : Current → before.Kept → Mode → RandomizedOracleAlgorithm (Draft Outcome)) : LinkingDrafter Mode Published Outcome Verdict Report verdictOf :=
  { before with
    Kept := Option Current × before.Kept
    start := before.start.bind fun started => .done (started.1, started.2.1, none, started.2.2)
    draft := fun (current, kept) => current.elim before.draft after kept
    link := fun (_, kept) number => (link kept number).bind fun made => .done (made.1, some made.2, kept) }

end FlashProve.Compiler
