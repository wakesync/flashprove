-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover of the binary claim. -/
import Direct.BinaryRoot
import Direct.FingerprintMath
import Direct.Twins.Queries
import Protocol.BinaryClaim
noncomputable section
namespace Readable.Direct
open KL Finset Three
twin_structure Spelled Binary FoldedRoot
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- Cards and columns of all these roots. -/
def columnsIn (l : List BinaryRoot.V) : Finset (Σ _ : Fin l.length, ℕ × ℕ) := univ.sigma fun k => range c ×ˢ range l[k.1].length
/-- A row on (card, i), by the number 2 ^ log2 n card + i. -/
def flatRow (n : ℕ) (f : ℕ → ℕ → E) (j : ℕ) : E :=
  if j / 2 ^ log2 n < c ∧ j % 2 ^ log2 n < n then f (j / 2 ^ log2 n) (j % 2 ^ log2 n) else 0
/-- Word j of mask t of the spelled array number k. -/
def maskWord (key k t j : ℕ) : Cell := maskCell true key (2 ^ 41 * k + 2 * t + j)
def Hid.maskE (h : Hid) (key k t : ℕ) : E := Bin.ext (fun l => h.tape (maskWord key k t l[0]!)) []
namespace Mind
variable (m : Mind)
/-- The elements under a root, on (card, column, row). -/
def under (h : Hid) (x : BinaryRoot.V) (card i r : ℕ) : E := Bin.word (m.rows x.oracle.id h [c * i + card, r]).val
def foldedRow (h : Hid) (x : FoldedRoot.V) (card i : ℕ) : E := Lines.fold x.fold.point (m.under h x.root card i) 0
def sums {ι : Type} (J : Finset ι) (n : ℕ) (w x : Hid → ι → ℕ → E) : Mind :=
  { m with summandE h r := Three.summed J (Lines.fold r <| w h ·) (Lines.fold r <| x h ·) (n - r.length) }
/-- The elements are masks, or those of the first operand. -/
def toSpell (key k n : ℕ) (masks : Bool) (h : Hid) (card i : ℕ) : E :=
  if masks then h.maskE key k (n * card + i) else Bin.ext (m.operand 0 0 h) [card, i]
def spelled (q : SecretV × ℕ × Bool) : Mind := m.fill q.1 fun h l =>
  bitsOfE (m.toSpell q.1.key q.2.1 q.1.shape[1]! q.2.2 h l[0]! l[1]!) l[2]!
def masksInE (q : SecretV × ℕ × ℕ) : Mind := m.operands fun _ _ h l => h.tape (maskWord q.1.key q.2.1 (q.2.2 + l[0]!) l[1]!)
def rowsInE (q : List BinaryRoot.V × List (Hashed × RootTerm.V)) : Mind := m.sums (columnsIn q.1) 6
  (fun _ j => q.1[j.1.1].weight (fun t => (q.2.filter (·.1 = t)).map (·.2)) j.2.1 j.2.2)
  fun h j => m.under h q.1[j.1.1] j.2.1 j.2.2
def foldedRows (all : List FoldedRoot.V) : Mind := m.operands fun j _ h l =>
  all[j]?.elim 0 fun x => (((m.foldedRow h x l[0]! l[1]!).co l[2]!).toNat : ℕ)
def lastRow (q : FoldedRoot.V × ℕ × RowWeightsV) : Mind :=
  m.sums {()} 15 (fun _ _ => flatRow q.2.1 (rowWeight q.2.1 q.2.2)) fun h _ => flatRow q.2.1 (m.foldedRow h q.1)
end Mind
at_hint "spelled" b : Secret × ℕ × Bool => (·.spelled b)
at_hint "masks in E" b : Secret × ℕ × ℕ => (·.masksInE b)
at_hint "rows in E" b : List BinaryRoot × List (Hashed × RootTerm) => (·.rowsInE b)
at_hint "folded rows" b : List FoldedRoot => (·.foldedRows b)
at_hint "last row" b : FoldedRoot × ℕ × RowWeights => (·.lastRow b)
end Readable.Direct
