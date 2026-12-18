-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.CardsSaysMenu
import KL.EvalTransformer
import KL.TransformerGlue
set_option autoImplicit false
open Finset KL.Eval
namespace Statements

/-! **The test of the fixed tables.** The test compares fixed tables with bounds on the exact functions, interval by interval, by calls of the implementation. -/
def testFixedTables (_ : Unit) : Bool :=
  open KL.Says KL.Eval.Int in
  (List.range' 6 35).all (fun s => tailOk ((ExpTable.exp16 s).soft 0) &&
    tailOk ((ExpTable.exp18 s).soft 0)) &&
  (List.range' 12 37).all (fun s =>
    [SigmoidTable.sigmoid10 s, .sigmoid11 s].all fun S =>
      sigmoidOk S.curve.1 S.curve.2 S.outBits) &&
  (warmOk (.ofFn fun k : Fin 32 => LogPosition.at ⟨1, 0⟩ k) &&
    tailOk { (default : KL.Ten.Soft) with
      exp := expCurve, coarse := expCoarse, fine := expFine, cells := none } &&
    sigmoidOk sigmoidCurve sigmoidOutput 11) &&
  (superOk () && walkOk () && shorterOk () && fallingTail ()) &&
  (Menu.Distant.joinOk () && Menu.Chunks.joinOk (KL.Ints.exp16 17)) &&
  Blend.curvesOk ()

end Statements
