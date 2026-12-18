-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalIntText.lean: formats, codes, curves and tables of int_transformer, with their written forms. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.DslValue
import KL.EvalIntTables

namespace KL.Eval.Int
open Dsl (Value Decimal)

/-! **Integer formats.** A _format_ names a set of integers in which weights lie: signed or unsigned integers of $b$ bits, int($b$) and uint($b$), integers of $n$ signed bytes, or an interval. -/
inductive Format
  | int (bits : ℕ) | uint (bits : ℕ) | bytes (count : ℕ) | range (low high : ℤ)
deriving DecidableEq, Inhabited

/-! **Clamped formats.** A _flag_ is one of the words none, signed and symmetric. A _clamped format_ consists of a number $b$ of bits, a number $h$ of saturating bits and a flag. -/
inductive Flag | none | signed | symmetric
deriving DecidableEq, Inhabited
structure Clamped where
  (bits saturatingBits : ℕ) (flag : Flag)
deriving DecidableEq, Inhabited

/-! **Byte codes.** The scheme has four _byte codes_, given by name.
The first number in the name is the number of bits of an input.
The second is the number $m$ of outputs.
Such a byte code has $r$ inputs, where $r = 2$ for code9x3 and $r = 1$ otherwise. For input $i < r$ and output $j < m$, its table has a constant $a_{ij}$ and a factor $a_{ij\ell}$ for each bit $\ell$ of the input. The tables on $11$ bits are listed apart (`twoByteCode`, `threeByteCode`). -/
inductive ByteCode | code10x2 | code9x3 | code11x2 | code11x3
deriving DecidableEq, Inhabited
def ByteCode.bits : ByteCode → ℕ
  | code10x2 => 10 | code9x3 => 9 | code11x2 | code11x3 => 11
def ByteCode.outputs : ByteCode → ℕ
  | code10x2 | code11x2 => 2 | code9x3 | code11x3 => 3
def ByteCode.tables : ByteCode → List (List (ℤ × List ℤ))
  | code10x2 => [[(-97, [0, 0, 1, 2, 3, 6, 12, 24, 49, 97]),
      (124, [-1, -2, 0, 0, -4, -8, -16, -32, -60, -124])]]
  | code9x3 => [[(-96, [1, 0, 0, 0, 0, 2, 4, 8, 16]),
      (112, [1, -1, -2, -4, -8, -13, -26, -52, -104]),
      (64, [2, 0, 0, 0, 0, 4, 8, 16, 32])],
    [(0, [1, 0, 2, 2, 6, 10, 20, 40, 80]),
      (0, [1, -1, 1, -1, 1, -1, -2, -4, -8]),
      (0, [1, -2, 0, -4, -4, -12, -24, -48, -96])]]
  | code11x2 => [twoByteCode]
  | code11x3 => [threeByteCode]

/-! **Fields of RMSNorm.** A _normalization_ has an integer $\epsilon$, a target norm $\lambda \in \mathbb{N}$, a shift $s \in \mathbb{N}$, a clamped format (`Int.Clamped`), a byte code (`Int.ByteCode`) and, optionally, a residual gain $g \in \mathbb{Z}$. -/
structure RMSNorm where
  (eps : ℤ) (targetNorm shift : ℕ) (out : Clamped) (code : ByteCode)
  residualGain : Option ℤ
deriving DecidableEq, Inhabited

/-! **Fields of CodedLinear.** A _coded linear map_ is applied to the bytes of a stream row (`Int.Row`). It has a format of its weights (`Int.Format`), a bound on its sums, and a bit that says whether the standard nonlinearity bound (`Int.ByteCode.Straight`) applies. Only range rules (`Transformer.InBounds`) read these fields. -/
structure CodedLinear where
  (weights : Format) (maxSum : ℕ) (nonlinearityBound : Bool)
deriving DecidableEq, Inhabited

/-! **Fields of bit_curve.** _Cells_ consist of lists of integers, whose first three entries form a triple $(\kappa, a, n)$, a number $p'$ of pins, a list of $b$ lengths and a matrix, the rule. The entries of the lengths and the rule are written and not read.
A _term_ is a list of integers, whose first three entries are a kind $k$, an index $i$ and a coefficient $c$. A _term list_ is a list of terms. A _written curve_ has a shift $s$, an offset, optional cells, and two lists of term lists: its gates and its outputs. An exponential table (`Int.ExpTable`) with cells does not read the offset, and a sigmoid table (`Int.SigmoidTable`) does not read the cells. -/
structure CellCode where
  (cells : List (List ℤ)) (pins : ℕ) (lengths : List ℤ) (rule : List (List ℤ))
deriving DecidableEq
structure BitCurve where
  (shift : ℕ) (offset : ℤ) (cells : Option CellCode)
  (gates forms : List (List (List ℤ)))
deriving DecidableEq

/-! **The form of a term list.** The _coefficient_ $f_{k,i}$ of a term list $f$ (`Int.BitCurve`) is that of its first term that begins with $k, i$, or $0$ if there is none.
A term list $f$ gives the form (`Ints.Form`) with the constant $f_{0,0}$. A term $(k, i, c)$ of kind $1$, $2$, $3$ or $8$ gives the plane low $i$, above, below or gate $i$ (`Ints.Plane`) with the factor $c$, where a negative $i$ counts as $0$. Other terms, and terms of another length, give nothing.
A written curve gives the bit curve (`Ints.Curve`) with $s$ low bits, its offset, and the forms of its gates. -/
def BitCurve.coefficient (f : List (List ℤ)) (kind i : ℕ) : ℤ :=
  (f.find? (·.take 2 = [(kind : ℤ), (i : ℤ)])).elim 0 (·.getD 2 0)
def BitCurve.form (f : List (List ℤ)) : Ints.Form :=
  (coefficient f 0 0, f.filterMap fun
    | [1, i, a] => some (.low i.toNat, a)
    | [2, _, a] => some (.above, a)
    | [3, _, a] => some (.below, a)
    | [8, i, a] => some (.gate i.toNat, a)
    | _ => none)
def BitCurve.curve (x : BitCurve) : Ints.Curve :=
  ⟨x.shift, x.offset, x.gates.map form⟩

/-! **The cell curve of a written curve.** With cells, a written curve (`Int.BitCurve`) whose first two outputs are $f$ and $f'$ (empty if missing) gives the following cell curve (`Int.CellCurve`).

- Each triple $(\kappa, a, n)$ gives the units $(\kappa, a), \dots, (\kappa, a + n - 1)$, where negative entries count as $0$.
- Each gate $g$ gives the constant $g_{0,0}$ (`Int.BitCurve.form`) and the $6 + p'$ factors $g_{1,i}$ from $i = s - 6$ on. In the same way, $f'$ gives the constant and the low factors.
- The coarse factors are $f_{6,i}$ for $i < b$.
- The high factors are $f'_{6,i}$ for $i < b$, then $f'_{7,0}$, then $f'_{8,i}$ for each gate $i$. -/
def BitCurve.cellCurve (x : BitCurve) (c : CellCode) : CellCurve :=
  let low f := (List.range' (x.shift - 6) (6 + c.pins)).map (coefficient f 1)
  let code f := (List.range c.lengths.length).map (coefficient f 6)
  let (f, f') := (x.forms.getD 0 [], x.forms.getD 1 [])
  { units := c.cells.flatMap fun u => (List.range (u.getD 2 0).toNat).map
      fun i => ((u.getD 0 0).toNat, (u.getD 1 0).toNat + i)
    gates := x.gates.map fun g => (coefficient g 0 0, low g)
    constant := coefficient f' 0 0, low := low f'
    coarse := code f
    high := code f' ++ coefficient f' 7 0 ::
      (List.range x.gates.length).map (coefficient f' 8) }

/-! **Exponential tables.** An _exponential table_ is exp16 or exp18 with a shift, or a written curve (`Int.BitCurve`). In the last case its shift is that of the written curve. -/
inductive ExpTable
  | exp16 (shift : ℕ) | exp18 (shift : ℕ) | bitCurve (curve : BitCurve)
deriving DecidableEq, Inhabited
def ExpTable.shift : ExpTable → ℕ
  | exp16 s | exp18 s => s
  | bitCurve B => B.shift

/-! **Sigmoid tables.** A _sigmoid table_ is sigmoid10 or sigmoid11 with a shift, or a written curve (`Int.BitCurve`) with a number $n$. Its number of _output bits_ is $10$, $11$ or $n$. It has a bit curve and an output form (`curveAt`). These are fixed ones (`Int.sigmoid10Curve`, `sigmoidCurve`) at its shift (`Int.atShift`), or the bit curve of the written curve (`Int.BitCurve.form`) and the form of its first output (empty if missing). -/
inductive SigmoidTable
  | sigmoid10 (shift : ℕ) | sigmoid11 (shift : ℕ)
  | bitCurve (curve : BitCurve) (outBits : ℕ)
deriving DecidableEq, Inhabited
def SigmoidTable.outBits : SigmoidTable → ℕ
  | sigmoid10 _ => 10 | sigmoid11 _ => 11 | bitCurve _ n => n
def SigmoidTable.curve : SigmoidTable → Ints.Curve × Ints.Form
  | sigmoid10 s => atShift sigmoid10Curve sigmoid10Output s
  | sigmoid11 s => atShift sigmoidCurve sigmoidOutput s
  | bitCurve B _ => (B.curve, BitCurve.form (B.forms.getD 0 []))

/-! **Fields of RoPE.** An _angle table_ is of one of two kinds. The kind nearest has a decimal number $\theta$ and an amplitude $a \in \mathbb{N}$. The kind recurrence has a _rotation_ $z_p \in \mathbb{Z}^2$ for each pair $p < 64$, and one amplitude $a \in \mathbb{N}$ or an integer $A_p$ for each pair. A _rotary position embedding_ (RoPE) has an angle table and, optionally, a period. -/
inductive AngleTable
  | nearest (theta : Decimal) (amplitude : ℕ)
  | recurrence (rotation : List (ℤ × ℤ)) (amplitude : ℕ ⊕ List ℤ)
deriving DecidableEq
structure RoPE where
  (table : AngleTable) (period : Option ℕ)
deriving DecidableEq

/-! **Fields of log_position.** A _temperature_ has a floor $n \in \mathbb{N}$ and an offset $o \in \mathbb{N}$. -/
structure LogPosition where
  (floor offset : ℕ)
deriving DecidableEq

/-! **Activation functions.** A _piecewise curve_ has a cut $c \in \mathbb{N}$ and four lists of integers: the line $\ell_0, \ell_1, \dots$, the lag, the slope and the lift. An _activation function_ has a list of steps (`takeSteps`) and either a piecewise curve for each group of neurons or three rows of coefficients for each group. -/
structure PiecewiseCurve where
  (cut : ℕ) (line lag slope lift : List ℤ)
deriving DecidableEq, Inhabited
inductive Activation
  | piecewise (steps : List (ℕ × ℕ)) (curves : List PiecewiseCurve)
  | piecewiseBits (steps : List (ℕ × ℕ)) (coefs : List (List (List ℤ)))
deriving DecidableEq, Inhabited

/-! **Embedding, head and used tokens.** An _embedding_ has a format of its weights (`Int.Format`) and a normalization (`Int.RMSNorm`). A _head_ has a projection, which is a coded linear map (`Int.CodedLinear`) or a linear map with a format. It has an optional bound on logits, a scale $\sigma \in \mathbb{Z}$, a shift $s$ and a number $\mu$ of mask bits. Only range rules (`Transformer.InBounds`) read the formats of weights and the bound. The _used tokens_ are all tokens, the first $n$, or those without a mark. -/
structure Embedding where
  (weights : Format) (norm : RMSNorm)
deriving DecidableEq, Inhabited
structure Head where
  (proj : CodedLinear ⊕ Format) (maxLogit : Option ℕ)
  (scale : ℤ) (shift maskBits : ℕ)
deriving DecidableEq
inductive UsedTokens | all | first (count : ℕ) | marked
deriving DecidableEq

/-! **Written numbers and arrays.** A missing optional field is written as the word none. An array whose axes are sizes is written along these axes, with $0$ for a missing entry and without surplus entries. Other lists are written as they are. -/
def nat (n : ℕ) : Value := .int n
def real (d : Decimal) : Value := .atom (.real d)
def orNone {α : Type} (f : α → Value) (x : Option α) : Value :=
  x.elim (.word "none") f
def along (n : ℕ) (f : ℕ → Value) : Value := .list ((List.range n).map f)
def vector (n : ℕ) (l : List ℤ) : Value := along n (.int <| l.getD · 0)
def matrix (n m : ℕ) (l : List (List ℤ)) : Value :=
  along n (vector m <| l.getD · [])
def list₁ (l : List ℤ) : Value := .list (l.map .int)
def list₂ (l : List (List ℤ)) : Value := .list (l.map list₁)
def list₃ (l : List (List (List ℤ))) : Value := .list (l.map list₂)

/-! **Written formats, normalizations and linear maps.** Formats, normalizations, linear maps, embedding and head are written as constructors with all fields (`Int.vector`). Flags and byte codes are words, the bit of the nonlinearity bound is standard or none, and used tokens are all, $n$ or private. -/
def Format.written : Format → Value
  | int b => .node "int" [("width", nat b)]
  | uint b => .node "uint" [("width", nat b)]
  | bytes n => .node "bytes" [("width", nat n)]
  | range low high => .node "range" [("low", .int low), ("high", .int high)]
def Flag.word : Flag → String
  | none => "none" | signed => "signed" | symmetric => "symmetric"
def Clamped.written (x : Clamped) : Value := .node "clamped"
  [("bits", nat x.bits), ("saturating_bits", nat x.saturatingBits),
    ("flag", .word x.flag.word)]
def ByteCode.word : ByteCode → String
  | code10x2 => "code10x2" | code9x3 => "code9x3"
  | code11x2 => "code11x2" | code11x3 => "code11x3"
def RMSNorm.written (x : RMSNorm) : Value := .node "RMSNorm"
  [("eps", .int x.eps), ("target_norm", nat x.targetNorm),
    ("shift", nat x.shift), ("out", x.out.written),
    ("code", .word x.code.word),
    ("residual_gain", orNone .int x.residualGain)]
def CodedLinear.written (x : CodedLinear) : Value := .node "CodedLinear"
  [("weights", x.weights.written), ("max_sum", nat x.maxSum),
    ("nonlinearity_bound",
      .word (if x.nonlinearityBound then "standard" else "none"))]
def linear (weights : Format) : Value :=
  .node "Linear" [("weights", weights.written)]
def Embedding.written (x : Embedding) : Value := .node "Embedding"
  [("weights", x.weights.written), ("norm", x.norm.written)]
def Head.written (x : Head) : Value := .node "Head"
  [("proj", x.proj.elim (·.written) linear),
    ("max_logit", orNone nat x.maxLogit), ("scale", .int x.scale),
    ("shift", nat x.shift), ("mask_bits", nat x.maskBits)]
def UsedTokens.written : UsedTokens → Value
  | all => .word "all" | first n => nat n | marked => .secret

/-! **Written tables.** Tables, RoPE, temperatures and activation functions are written as constructors with all fields (`Int.vector`). Angle tables and cells give fields of the constructor that holds them, and a piecewise curve is the list of its fields. A missing curve has the cut $0$ and empty lists. A written curve has none as its number of output bits in an exponential table. The field table names the kind of an angle table, and a field that this kind lacks is none. The scaling of RoPE is always none, and the scale of a temperature is always $0.1$. Amplitudes by pair are written as a list of the word by_pair and their array. With steps $(n_i, s_i)$, a row of coefficients has $29 + \sum_i n_i$ entries. -/
def BitCurve.written (x : BitCurve) (outBits : Option ℕ) : Value :=
  .node "bit_curve" [("shift", nat x.shift), ("offset", .int x.offset),
    ("out_bits", orNone nat outBits), ("cells", orNone (list₂ ·.cells) x.cells),
    ("pins", orNone (nat ·.pins) x.cells),
    ("lengths", orNone (list₁ ·.lengths) x.cells),
    ("rule", orNone (list₂ ·.rule) x.cells),
    ("gates", list₃ x.gates), ("forms", list₃ x.forms)]
def ExpTable.written : ExpTable → Value
  | exp16 s => .node "exp16" [("shift", nat s)]
  | exp18 s => .node "exp18" [("shift", nat s)]
  | bitCurve x => x.written none
def SigmoidTable.written : SigmoidTable → Value
  | sigmoid10 s => .node "sigmoid10" [("shift", nat s)]
  | sigmoid11 s => .node "sigmoid11" [("shift", nat s)]
  | bitCurve x n => x.written (some n)
def AngleTable.fields : AngleTable → List (String × Value)
  | nearest θ a => [("theta", real θ), ("rotation", .word "none"),
      ("scaling", .word "none"), ("amplitude", nat a),
      ("table", .word "nearest")]
  | recurrence z a => [("theta", .word "none"),
      ("rotation", along 64 fun p =>
        let (re, im) := z.getD p 0; list₁ [re, im]),
      ("scaling", .word "none"), ("amplitude",
        a.elim nat fun A => .list [.word "by_pair", vector 64 A]),
      ("table", .word "recurrence")]
def RoPE.written (x : RoPE) : Value :=
  .node "RoPE" (x.table.fields ++ [("period", orNone nat x.period)])
def LogPosition.written (x : LogPosition) : Value := .node "log_position"
  [("scale", real { mantissa := 1, exponent := -1 }),
    ("floor", nat x.floor), ("offset", nat x.offset)]
def PiecewiseCurve.written (x : PiecewiseCurve) : Value :=
  .list [nat x.cut, list₁ x.line, list₁ x.lag, list₁ x.slope, list₁ x.lift]
def Activation.written (x : Activation) (groups : ℕ) : Value :=
  let pairs (steps : List (ℕ × ℕ)) : Value :=
    .list (steps.map fun (bits, shift) => .list [nat bits, nat shift])
  match x with
  | piecewise steps curves => .node "piecewise" [("steps", pairs steps),
      ("curves", along groups fun g => (curves.getD g default).written)]
  | piecewiseBits steps coefs => .node "piecewise_bits" [("steps", pairs steps),
      ("coefs", along groups fun g =>
        matrix 3 (29 + (steps.map fun (bits, _) => bits).sum)
          (coefs.getD g []))]

end KL.Eval.Int
