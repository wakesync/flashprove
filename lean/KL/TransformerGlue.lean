-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TransformerGlue.lean: the numbers of int_transformer in the line-ups' types. -/
import KL.EvalTransformerText
import KL.Ten
import KL.DslWalkKit
import KL.SchemeTables
namespace KL.Eval.Int
open Dsl (Value)
def BitCurve.onPlanes (planes : List (ℕ × ℕ × ℕ)) (f : List (List ℤ)) : Bool :=
  (f.map (·.take 2)).IsChain (· < ·) ∧ f.all fun
    | [k, i, a] => a ≠ 0 ∧ planes.any fun p => k = p.1 ∧ p.2.1 ≤ i ∧ i < p.2.2
    | _ => false
def BitCurve.formed (x : BitCurve) (forms : ℕ) : Bool :=
  x.forms.length = forms && match x.cells with
  | none =>
    let on n := onPlanes
      [(0, 0, 1), (1, 0, x.shift), (2, 0, 1), (3, 0, 1), (8, 0, n)]
    x.gates.zipIdx.all (fun g => on g.2 g.1) ∧ x.forms.all (on x.gates.length)
  | some c =>
    let low := [(0, 0, 1), (1, x.shift - 6, x.shift + c.pins)]
    let code := (6, 0, c.lengths.length)
    (6 ≤ x.shift ∧ x.offset = 0 ∧ forms = 2 ∧
      c.cells.all fun u => u.length = 3 ∧ u.all (0 ≤ ·)) ∧
    x.gates.all (onPlanes low) ∧ onPlanes [code] (x.forms.getD 0 []) ∧
    onPlanes (low ++ [code, (7, 0, 1), (8, 0, x.gates.length)])
      (x.forms.getD 1 [])
def RMSNorm.formed (N : RMSNorm) : Bool := N.out.bits = N.code.bits + 3
def ExpTable.formed : ExpTable → Bool
  | exp16 s | exp18 s => 6 ≤ s
  | bitCurve B => B.formed 2
def SigmoidTable.formed : SigmoidTable → Bool
  | sigmoid10 s => 11 ≤ s
  | sigmoid11 s => 12 ≤ s
  | bitCurve B _ => B.formed 1
def Attention.formed (A : Attention) (E : Ends) : Bool :=
  A.norm.formed ∧ A.norm.residualGain.isNone ∧ A.softmax.curve.formed ∧
    A.temperature.all fun T => E.context + T.offset ≤ 33 * T.floor
def FeedForward.formed (B : FeedForward) (E : Ends) : Bool :=
  B.residual.norm.formed ∧ B.residual.norm.residualGain.isSome ∧
    B.residual.norm.code = E.embedding.norm.code ∧ 128 ∣ B.mlp.hidden ∧
    B.routed.all fun R => 128 ∣ R.expert.hidden ∧ R.gate.formed
def Ends.formed (E : Ends) : Bool :=
  E.embedding.norm.formed ∧ E.embedding.norm.residualGain.isSome
def ByteCode.coding : ByteCode → Ten.Coding | code10x2 => .two | code9x3 => .three | code11x2 => .fine | code11x3 => .finest
theorem ByteCode.tables_eq (x : ByteCode) : x.tables = x.coding.parts := by cases x <;> rfl
theorem ByteCode.bits_eq (x : ByteCode) : x.bits = x.coding.bits := by cases x <;> rfl
theorem ByteCode.outputs_eq (x : ByteCode) : x.outputs = x.coding.features := by cases x <;> rfl
def BitCurve.inCells (x : BitCurve) (c : CellCode) : Ints.Cells := let C := x.cellCurve c; ⟨x.shift, c.pins, C.units, c.lengths, c.rule, C.gates, C.coarse, C.constant, C.low, C.high, false⟩
theorem SigmoidTable.curve10 (s) : (sigmoid10 s).curve = Ints.sigmoid10 s := rfl
theorem SigmoidTable.curve11 (s) : (sigmoid11 s).curve = Ints.sigmoid11 s := rfl
def ExpTable.cells : ExpTable → Option Ints.Cells | exp16 n => Ints.exp16 n | exp18 n => Ints.exp18 n | bitCurve x => x.cells.map x.inCells
/-- With the shift of the mix. -/
def ExpTable.soft (x : ExpTable) (shift : ℕ) : Ten.Soft := match x, x.cells with
  | bitCurve y, none => { (default : Ten.Soft) with exp := y.curve, coarse := BitCurve.form (y.forms.getD 0 []), fine := BitCurve.form (y.forms.getD 1 []), shift }
  | _, cells => { (default : Ten.Soft) with shift, cells }
def Activation.steps : Activation → List (ℕ × ℕ) | piecewise l _ | piecewiseBits l _ => l
def RoPE.nearest (x : RoPE) : Bool := x.table matches .nearest ..
def RoPE.theta (x : RoPE) : Option Dsl.Decimal := match x.table with | .nearest θ _ => θ | _ => none
def RoPE.turn (x : RoPE) : Option (List (ℤ × ℤ)) := match x.table with | .recurrence z _ => z | _ => none
def RoPE.amplitude (x : RoPE) : ℕ ⊕ List ℤ := match x.table with | .nearest _ a => .inl a | .recurrence _ a => a
/-- **All numbers of a network but its weights.** -/
structure Numbers where
  (ends : Ends) (layers : List (Attention × FeedForward))
deriving DecidableEq
def Numbers.written (x : Numbers) : List Value := x.layers.map fun l => .list [l.1.written, l.2.written]
def Numbers.formed (x : Numbers) : Bool := x.ends.formed && x.layers.all fun l => l.1.formed x.ends && l.2.formed x.ends
end KL.Eval.Int
