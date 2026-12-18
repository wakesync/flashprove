-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Specs
import Statements.Unpadded
import KL.EvalFitsMember
import KL.EvalMain
set_option autoImplicit false
open KL
open KL.Dsl (Value)
open KL.Eval (LanguageModel Network Scheme)
namespace Statements

/-! **Resolution.** The implementation puts in the files and computes rotations in interval arithmetic. It refuses if a rounding isn't settled or a rotation stands outside the layers. -/
def resolveText (s : Spec) : Option Dsl.Spec :=
  if (s.inner.filled s.contents).turnsFound
  then some (s.inner.resolved s.contents) else none

/-! **Tests of membership.** The program kle runs the first three tests, and kld runs the last. -/
def testInstance {S : Scheme} (s : Dsl.Spec) (N : Network S) : Bool := N.fits s
def testModel : ModelTest where
  Helpers := Eval.Store × Lean.Json
  accepts s M x := M.served.any (·.misfit s = none) &&
    (M.inRange s x.1 x.2).toOption = some true
def testBlock (s : Dsl.Spec) (text : Dsl.Constraints) (B : Eval.ConstraintSet) : Bool :=
  B.fits text ∧ B.InBounds s.vocab s.depth
    ((s.families.map (·.width.most)).foldl max 0)
def testText (s member : Dsl.Spec) : Bool :=
  (Eval.fitsTight member s).toBool

/-! **The reference implementation.** These are the run of a model, with passes over some texts computed ahead, and the answer to a request, which fills in score and safeguard bits. -/
def referenceRun (s : Dsl.Spec) (M : LanguageModel) (ahead : List (List ℕ)) :
    Option Eval.Run :=
  M.served.map (·.on s ahead)
def referenceAnswer (R : Eval.Run) (B : Eval.ConstraintSet)
    (r : Eval.Request) : Option Request := do
  let x ← Eval.answer R B r
  pure { r with score := ⟨← x.sum, ← x.outliers, x.ends⟩, bits := x.bits }

end Statements
