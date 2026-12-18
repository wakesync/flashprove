-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointCourt.lean: one service, a board, further services with links, and commitments alone, in one view. -/
import KL.JointAll
import KL.JointSearch
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star Kits
inductive Who (n : ℕ) | first | board | other (j : Fin n)
variable {n : ℕ}
def who : Fin (n + 2) → Who n := Fin.cases .first (Fin.cases .board .other)
variable (Mode Note : Type) (Other : Fin n → Type) (Files : Type) {Report : Type}
def Who.Turn : Who n → Type | .first => Mode | .board => Note | .other j => Option (Other j)
abbrev ownFace (Report : Type) : Interface := { Ride.Linked Unit Report with Mode, Published := Files }
abbrev anyFace (Report : Type) : Interface := { Ride.Linked Unit Report with Published := Files ⊕ List ProofFiles }
abbrev courtFace (Report : Type) (k : ℕ) : Interface := ((anyFace Files Report).all fun i => (who i).Turn Mode Note Other).also (Fin k → Posted)
variable {Mode Other Files}
def member (s : Service (ownFace Mode Files Report)) (t : ∀ j, Service (Ride.Linked (Other j) Report)) : ∀ w : Who n, Service ((anyFace Files Report).moded (w.Turn Mode Note Other))
  | .first => s.showing Sum.inl | .board => (board Note Report).showing Sum.inr | .other j => (t j).showing Sum.inr
variable {k : ℕ} (K : Fin k → Stock)
/-- **All as one.** -/
def court (s : ∀ w : Who n, Service ((anyFace Files Report).moded (w.Turn Mode Note Other))) (y : ∀ j, (K j).Root) : Service (courtFace Mode Note Other Files Report k) := (Service.all fun i => s (who i)).also fun _ => posts K y
variable (P : Program (ownFace Mode Files Report) (Option (List Bool × List ℕ)) (Option (List Report))) (node : Fin n → Node Report)
def memberProgram : ∀ w : Who n, Program ((anyFace Files Report).moded (w.Turn Mode Note fun j => (node j).T.Mode)) (Option (List Bool × List ℕ)) (Option (List Report))
  | .first => showing Sum.inl P | .board => showing Sum.inr (boardProgram Note Report _ _) | .other j => showing Sum.inr (node j).program
def courtProgram : Program (courtFace Mode Note (fun j => (node j).T.Mode) Files Report k) (Option (List Bool × List ℕ)) (Option (List Report)) := (Program.all fun i => memberProgram Note P node (who i)).also fun _ => posts K fun j => (K j).blank
variable {Note node}
def Who.told {A : Type} (a : VerifiableInference.Batch Mode → A) (b : A) (c : ∀ j, VerifiableInference.Batch (Option (Other j)) → A) : ∀ w : Who n, VerifiableInference.Batch (w.Turn Mode Note Other) → A
  | .first => a | .board => fun _ => b | .other j => c j
def Who.admits (a : Mode → List ClientRequest → Prop) (c : ∀ j, Option (Other j) → List ClientRequest → Prop) : ∀ w : Who n, w.Turn Mode Note Other → List ClientRequest → Prop
  | .first => a | .board => fun _ l => l = [] | .other j => c j
end FlashProve.Compiler.Joint
