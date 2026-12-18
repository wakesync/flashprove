-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Numbers in exact constraints, and steps modulo a drawn prime (spec/PROTOCOL.md, section 8). -/
import Protocol.Hiding.Bounds
import Protocol.Wholes
namespace Readable
open KL List

/-- The numbers in n limbs of 64 bits (last index), over 2 ^ g. -/
def asLimbs (x : Leaf) (n g : ℕ) : P (List Ix → Ex) := do
  if (← parameters).lazy then return fun is => x.reading 2 (is ++ [num n, num g])
  return fun is => total ((range n).map fun j => x (is ++ [num j]) * .number (2 ^ (64 * j))) * halfPower (num g)
/-- Public dyadic numbers. Unless they are short integers, they are given times 2 ^ g in n limbs of 64 bits. -/
def exactEntries (shape : List ℕ) (values : List ℚ) : P (List Ix → Ex) := do
  let g := (values.map (·.den.log2)).foldl max 0; let whole := values.map fun x => (x * 2 ^ g).num
  let bits : ℕ := (whole.map (·.natAbs.size)).foldl max 0
  require (values.all (·.den.isPowerOfTwo)) "a number isn't dyadic"
  if g = 0 ∧ bits ≤ 126 then return (← dense shape whole)
  let n : ℕ := (bits + 2) / 64 + 1
  asLimbs (← dense (shape ++ [n]) (whole.flatMap fun x => (range n).map (digitOf x 64 n (whole.any (· < 0))))) n g
def numberSize (c : ℚ) : ℕ := max c.num.natAbs.size c.den.size
/-- Public numbers of size 127 + bits (below). -/
def exactOn (axes : Axes) (bits : ℕ) (entry : List Ix → Ex) : P Atom :=
  (Atom.laid { name := "public", axes, kind := .known entry, bits }).numbered
def exactNumbers (axes : Axes) (values : List ℚ) : P Atom := do
  require (values.length = volume axes ∧ values.all (·.den.isPowerOfTwo)) "numbers"
  let entry : List Ix → Ex ← if let [x] := values then pure fun _ => .rational x else exactEntries (sizes axes) values
  exactOn axes (largest (values.map numberSize)) entry
/-- Size s says: at most 2 ^ s, in units of 2 ^ -s. Entries of tables and weights have size 190, as elements read nearest 0. -/
def sizeOfSum (atom : Atom → ℕ) (ts : List Term) : ℕ :=
  ts.length.size + largest (ts.map fun t => numberSize t.coef + (volume t.vars).size + (t.factors.map (atom ·.1)).sum)
def Atom.size : (fuel : ℕ) → Atom → ℕ
  | 0, _ => 2 ^ 16
  | fuel + 1, a => match a.kind with
    | .form t f => 191 + t.table.width.size + largest ((f.const :: f.coefs.map (·.2)).map numberSize)
    | .weight .. => 190 | .known _ => 127 + a.bits | .map .. | .link .. => 0 | .varying .. => 2 ^ 16
    | .named _ | .pending => sizeOfSum (size fuel) a.parts
def Tensor.size (a : Tensor) : ℕ := sizeOfSum (Atom.size 32) a.terms
/-- Draws q, which is prime and leaves a number of this size other than 0, but for the risk. -/
def drawPrime (size : ℕ) : P Leaf := do
  require (size < 2 ^ 16) "exact constraints are too large"
  work (← parameters).bitsWork
  made "prime" (← strings (209 * 16384) (.strings 0) (errPrime (2 * size + 1))) .prime
/-- The coefficients of a form by plane, in a late claim. -/
def Form.exactWeights (f : Form) (planes : ℕ) : P Leaf := do
  if let [(plane, c)] := f.coefs then return ← define "on planes" (arr i < planes; .rational c * same i plane)
  let even : ℤ := if f.coefs.all fun q => (q.2 / 2 : ℚ).den = 1 then 2 else 1
  let coefs ← exactEntries [planes] ((range planes).map (f.coef · / even))
  define "on planes" (arr i < planes; even * coefs [i])
def notLate {α : Type} (x : P α) : P α := do if (← get).late.isNone then x else throw "not in a late claim"
/-- A name for a script. A late claim has one script. -/
def scriptKey : P ℕ := do (← get).late.elim fresh (pure <| 2 ^ 40 + ·.q.id)
/-- The digits (last index) of integers, by default of residues. -/
def digitsOf (a : Arr) (width : ℕ) (count := 128 / width) (signed := false) : W Leaf := do
  let x ← computed "digits" (a.shape ++ [count])
  emit (.ghost x.id (.digits a.body.1 ((unmasked (← get).classed a.body.2).map asIntegers) 0 width count signed)); pure x
/-- Runs x modulo q, on a claim of its own, which ends without terms on secrets, and with 2 more bits of work
as the field is smaller. -/
def modulo {α : Type} (q : Leaf) (x : P α) : P α := do
  require (4 ≤ q.id ∧ q.shape = [1]) "prime"
  let (known, terms, reached) ← modifyGet fun s =>
    ((s.known, s.terms, s.reached), { s with late := some { q }, modulus := q, known := #[], terms := {}, work := s.work + 2 })
  let a ← x
  let s ← get; require (s.terms.isEmpty ∧ s.late.all (·.older.all (·.2.isEmpty))) "a late claim has terms left"
  modify fun s => { s with late := none, modulus := none, known, terms, reached, work := s.work - 2 }; pure a
/-- What a term has gained from the sum-checks after the first k. -/
def since (k : ℕ) : P Ex := return ((← get).late.bind (·.older[k]?)).elim 1 (·.1 [])
def Late.aged (x : Late) (key : ℕ × ℕ) : List ((List Ix → Ex) → Ex) :=
  x.older.flatMap fun (gain, terms) => (terms.getD key #[]).toList.map fun w => (gain [] * w ·)
/-- All terms on secrets come together. -/
def gatherAges : P Unit := modify fun s => s.late.elim s fun x =>
  { s with terms := ⟨(s.terms.keys ++ x.older.flatMap (·.2.keys)).eraseDups.map fun k => (k, s.terms.getD k #[] ++ x.aged k)⟩
           late := some { x with older := x.older.map (·.1, {}) } }
/-- Takes the public terms off the claim. -/
def takeKnown : P Leaf := absorb <* modify ({ · with known := #[] })
end Readable
