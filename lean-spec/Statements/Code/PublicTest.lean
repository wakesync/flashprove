-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.DslWalkTen
import KL.SaysCurveSilu
import KL.SaysEveryKeys
import KL.TenForced
set_option autoImplicit false
open KL KL.Eval.Int KL.Says
namespace Statements

/-! **The test of a softmax.** The implementation's tests compare the table and the factors of blocks with the exponential. Scales, mask and blocks are compared with their bounds. -/
def testAttention (A : Attention) (context : ℕ) : Bool :=
  let T := A.softmax.curve
  let within (n : ℕ) : Bool :=
    context ≤ n || A.mask.any fun N => 0 < N ∧ N ≤ n
  (T.formed && tailOk (T.soft 0) && let least := 18 * 8192 * T.at 0
    (List.range A.heads).all fun h => least ≤ A.pvScale.getD h 0) &&
  A.softmax.blockwise.elim (within 8192) fun B =>
    (B.chunk ≤ 8192 ∧ B.block ≤ 8192) && (within B.block ||
      (0 < B.block ∧ T.cells.isSome ∧
        B.rescaleFactors.getD 0 0 = 2 ^ B.rescaleBits) &&
      within (8192 * 2 ^ B.guardBits) && Joined.joinOk (T.soft 0)
        ⟨B.rescaleBits, B.guardBits, B.rescaleFactors⟩)

/-! **The test of a gate.** The implementation's tests compare the gate with the sigmoid and bound its values. -/
def testGate (S : SigmoidTable) : Bool :=
  let (curve, form) := S.curve
  sigmoidOk curve form S.outBits &&
    [(0, 0), (1, 0), (0, 1)].all fun (above, below) =>
      curve.scan curve.lowest above below [(form, 0, 2 ^ S.outBits)]

/-! **The test of public numbers.** The parsed class definition has one model block, whose numbers are all public. In each layer, softmax, gate and all activations pass the implementation's tests. -/
def testPublicNumbers (s : Dsl.Spec) : Bool :=
  match s.families with
  | [model] => model.numbers.toOption.any fun x =>
    x.dims.toBool && x.layers.all fun (A, B) =>
      let silu (M : MLP) := siluOk M.ten M.gateUp.maxSum
      testAttention A x.ends.context &&
        A.norm.ten.ok (A.norm.code.bits + 3) && silu B.mlp &&
        B.routed.all fun R => testGate R.gate && silu R.expert
  | _ => false

end Statements
