-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The program for the one-time proofs and links of the weights or of the safeguard. -/
import FV.Lower.Rounds
import FV.Lower.Compile
import FV.Lower.Public
import KL.KlvKept
namespace FV.Low
open KL (Ahead Index dom givenZ givenAns indexZ)
open KL.Klv (Kept Papers Half)
namespace Once

/-- A public table. The large ones lie in the index, and a sealed file no longer has them. -/
def leafOf (I : Index) (h : Half) (i : ℕ) : Option Leaf :=
  if i ∉ [dom, givenAns, givenZ] ∧ i ∈ h.part.book.base ∧ I.made.lookup i = none then (h.data.lookup i).bind (Public.leaf ((h.part.data.lookup i).getD [])) else none

/-- As Klv.start and Half.pointed. -/
def start (I : Index) (h : Half) (points : Reg) : Known :=
  let k := ((({} : Known).set dom .dom).set givenZ (.raw 16 [1] 5)).set givenAns (.raw 16 [1, h.rows - 1] 6)
  h.data.foldr (fun q k => match leafOf I h q.1 with | some leaf => k.set q.1 leaf | none => k)
    (if indexZ ∉ h.part.book.base ∧ (h.part.near.filter (·.2.exact)).isSome then k.set indexZ (.raw 16 [1] points) else k)

/-- A leaf as a table of this shape. -/
def shown (k : Known) (i : ℕ) (shape : List ℕ) : M Reg := do
  let q ← dense (← found k.leaves[i]? s!"leaf {i} of the index is unknown")
  need (q.1 = shape) s!"leaf {i} of the index has the shape {q.1}"
  pure q.2

/-- Klv.tied behind its first query. The inputs are those of once_proof::inputs, and the outputs the last transcript and the index's two parts. -/
def tied (I : Index) (h : Half) (linking : Bool) (A : Ahead) : M (List Reg × Unit) := do
  let t := (h.tries linking).1; let part := h.committed false
  need (0 < h.rows ∧ A.ops.sane) "no rows, or steps that klv's evaluator doesn't take"
  let points ← literal (h.bound.drop (h.bound.length - 32))
  let index ← fixed (if linking then [] else h.roots)
  let r ← rounds A.works.toArray (fun _ => (.salted 3 false, false)) A.ops (start I h points)
    ((part.anchor.1, part.anchor.2, 3) :: (dom, part.sealShape, 4) :: index) 0 1 2
  let z ← shown r.1 t.z [1]
  let answers ← shown r.1 t.ans [1, h.rows - 1]
  pure ([r.2, z, answers], ())

def letters (label : String) : ByteArray := (label.toList.map fun letter => letter.toNat.toUInt8).toByteArray
/-- The sections that once_proof::first reads. -/
def parts (h : Half) (safeguard : Bool) (code linkCode : ByteArray) : List ByteArray := let part := h.committed safeguard
  [code, linkCode, letters part.label, letters (if safeguard then "link2" else "link"), h.frame.toByteArray, part.configuration.toByteArray,
    letters part.sampleLabel, (List.replicate h.rows 0).toByteArray]

def program (I : Index) (h : Half) (safeguard : Bool) (A B : Ahead) : Except String ByteArray := do
  let code ← compile 7 (tied I h false A)
  let linkCode ← compile 7 (tied I h true B)
  pack (parts h safeguard code.1 linkCode.1)
end Once

def onceProgram (k : Kept) (safeguard : Bool) : Except String ByteArray := let T := k.papers
  if safeguard then Once.program T.index T.guard true k.guard.1 k.guardLink.1 else Once.program {} T.model false k.model.1 k.link.1
end FV.Low
