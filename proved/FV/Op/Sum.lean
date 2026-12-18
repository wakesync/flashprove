-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Constants, and sums of products over nested loops: the meaning of the instructions of op_sum.rs.

   Codes 0 and 1 are tables of constants modulo p and in E, with two words for each entry.
   Codes 2 and 3 are sums. Their words are the size, the number of nests, and the nests. Each nest takes the next of the arguments. -/
import FV.Op.Polys
namespace FV.Op.Sum

/-- The sum of f over the places that the loops go through. A loop is its number of turns and its stride. -/
def through {A K : Type} [AddCommMonoid A] [AddCommMonoid K] (f : A → K) : List (ℕ × A) → A → K
  | [], p => f p
  | l :: ls, p => ∑ i ∈ Finset.range l.1, through f ls (p + i • l.2)

/-- Places in the output, the two tables and the bytes. -/
abbrev At := ℕ × ℕ × ℕ × ℕ
/-- The width counts the arrays: with 2 there is one table, and with 4 a byte moves the second table's index. -/
structure Nest where
  (width step mask : ℕ) (first : At) (loops : List (ℕ × At))
deriving DecidableEq, Inhabited

/-- What the place p adds to entry k. -/
def term {K : Type} [CommRing K] (width step mask : ℕ) (a b : ℕ → K) (byte : ℕ → ℕ) (k : ℕ) (p : At) : K :=
  if p.1 = k then a p.2.1 * if 2 < width then b (p.2.2.1 + if 3 < width then step * (byte p.2.2.2 &&& mask) else 0) else 1 else 0
noncomputable def Nest.val (R : Base) (n : Nest) (x : List Val) (k : ℕ) : R.K :=
  through (term n.width n.step n.mask ((x.getD 0 .none).tab R) ((x.getD 1 .none).tab R) (x.getD 2 .none).byte k) n.loops n.first
noncomputable def added (R : Base) : List Nest → List Val → ℕ → R.K
  | [], _, _ => 0
  | n :: ns, x, k => n.val R x k + added R ns (x.drop (n.width - 1)) k

variable (w : ℕ → ℕ)
def readAt (width k : ℕ) : At := (w k, w (k + 1), if 2 < width then w (k + 2) else 0, if 3 < width then w (k + 3) else 0)
def readLoop (width k j : ℕ) : ℕ × At := (w (k + (width + 1) * j), readAt w width (k + (width + 1) * j + 1))
/-- The nest at word k, and the next word's number. Its head is width - 2 + 4 loops + 256 inner, where inner only says how many of
the last loops the Rust is to list. Then come the step and the mask if there are bytes, the first places, and the loops. -/
def readNest (k : ℕ) : Nest × ℕ :=
  let width := w k % 4 + 2; let loops := w k / 4 % 64; let start := if 3 < width then k + 3 else k + 1
  (⟨width, if 3 < width then w (k + 1) % 2 ^ 32 else 0, if 3 < width then w (k + 2) % 256 else 0, readAt w width start,
    (List.range loops).map (readLoop w width (start + width))⟩, start + width + (width + 1) * loops)
def readNests : (count k : ℕ) → List Nest
  | 0, _ => []
  | n + 1, k => let q := readNest w k; q.1 :: readNests n q.2
/-- The nests of an instruction with the code 2 or 3. -/
def nestsOf (words : List ℕ) : List Nest := let a := words.toArray; readNests (a.getD · 0) (a.getD 1 0) 2

noncomputable def constants (R : Base) (w : List ℕ) : Val := .table R (w.length / 2) fun i => R.ofWord (w.getD (2 * i) 0 + 2 ^ 64 * w.getD (2 * i + 1) 0)
noncomputable def sum (R : Base) (x : List Val) (w : List ℕ) : Val := .table R (w.getD 0 0) (added R (nestsOf w) x)
noncomputable def eval (code : ℕ) (x : List Val) (w : List ℕ) : Val := match code with
  | 0 => constants .F w | 1 => constants .E w | 2 => sum .F x w | 3 => sum .E x w | 4 => Polys.eval .F x w | 5 => Polys.eval .E x w | _ => .none
end FV.Op.Sum
