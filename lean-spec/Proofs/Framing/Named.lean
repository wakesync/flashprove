-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.After
import Proofs.Prover.General
import Proofs.Serves.Main

/-! The page's provers under other frames are the implementation's under other names. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Prover Proofs.Writer Proofs.Batch HashCore.F128
open FlashProve.Compiler (Committed LinkedProtocol)

section page
variable (P : HolographicProtocol) (f : DomainSeparators) (d : P.BatchLayout → Bytes)

/-- VerifierDescription.iopWith has this form. -/
@[reducible] def reframe : HolographicProtocol := P.withSeparators f.label f.label' f.proofLabel f.proofLabel' d f.indexLabel f.commitIndexLabels

variable {P} in
@[reducible] def reprovers (H : HonestProvers P) : HonestProvers (reframe P f d) :=
  { H with
    modelCommitter w ρ ρ' := { H.modelCommitter w ρ ρ' with }
    safeguardCommitter secrets ρ ρ' := { H.safeguardCommitter secrets ρ ρ' with } }

abbrev names {Mode : Type} (e : Mode → Bytes) : KL.Names Mode := ⟨f.proofLabel, f.proofLabel', f.label, f.label', e⟩

variable {P}

theorem index_reframed {p I} (e : P.index p = some I) : (reframe P f d).index p = some { I with label := f.indexLabel (P.indexOf p) } :=
  List.getElem?_mapIdx.trans (congrArg (Option.map _) e)

theorem suits_reframed {H : HonestProvers P} {secrets Good relation slots p requests} (k : Suits H secrets Good relation slots p requests) :
    Suits (reprovers f d H) secrets Good relation slots p requests := ⟨k.1, k.2, k.3, k.4, k.5⟩
end page

open Lean Elab Tactic Meta in
/-- Leaves an equation between unfoldings to the kernel. -/
scoped elab "kernel_rfl" : tactic => liftMetaFinishingTactic fun goal => do
  let some (_, left, _) := (← instantiateMVars (← goal.getType)).consumeMData.eq? | throwError "not an equation"
  goal.assign (← mkEqRefl left)

open Lean Elab Term Meta in
/-- Leaves it to the kernel that a proof has the expected type. -/
scoped elab "kernel% " e:term:max : term <= expected => do
  let e ← withSynthesize (elabTerm e none)
  mkExpectedTypeHint (← instantiateMVars e) expected

end Proofs.Framing
