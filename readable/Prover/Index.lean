-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The operands of the four sum-checks on the index. -/
import Direct.BooksBase
import Direct.IndexEndMath
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct
variable [Setting]
def pairs (ws : List ArrV) : List (ℕ × (ℕ → F)) := ws.map fun w => (Arr.size.V w, (w [·]))
def gatherWeights (g : Gather) (coef : F) (r : Reduced.V) (part cell entry : ℕ) : List ArrV :=
  ⟨[g.values], clip (tops [g.values])
    (onFirst fun v => onNone (coef * eqAtV (r.points[cell]!.drop g.bits.sum) 0 * Reduced.eq.V r entry v))⟩ ::
    (g.bits.zip (starts g.bits)).map (fun q => eqArr ((r.points[cell]!.drop q.2).take (log2 (2 ^ q.1))) (2 ^ q.1)) ++
    [r.weights[part]!]
/-- The runs of planes under their weights. -/
def runs (plane : List ℕ → ℕ → F) (first : ℕ) (ws : List ArrV) : List Values :=
  ((pairs ws).zip (starts ((pairs ws).map (·.1)) first)).map fun q is => ∑ v ∈ range q.1.1, q.1.2 v * plane is (q.2 + v)
variable (string : Raw) (σ : Values)
local notation "c" => Setting.parameters.cards
local notation "eq" => Reduced.eq.V
local notation "coef" => Reduced.coef.V
def syndromeOperands (t : MatrixTerm.V) : List Values := [fun is => if is[2]! < t.A.blocks then t.W is else 0,
  fun is => weighed t.A c string σ t.a.shape[0]! t.a is[0]! is[1]! is[2]! is[3]!]
def weightOf (s : Side.V) (card i : ℕ) : F := (s.terms.map fun p => coef p.2 1 * p.1.a [s.side, card, i]).sum
def signOperands (s : Side.V) : List Values := [fun is => weightOf s is[0]! is[1]!, fun is => σ [is[0]!, is[1]! % period],
  fun is => column s.A c string s.side (eq s.terms[0]!.2) is[0]! is[1]!]
def onPlaces (r : Reduced.V) (card i : ℕ) : F := eq r 0 card * eq r 1 i
def sumOperands (T : ℕ → Values) (q : Side.V × Reduced.V × (Gather × Gather) × ℕ) : List Values := let (s, r, g, j) := q
  (fun is => firstSums s.A c string s.side j (onPlaces r) is[0]! is[1]! is[2]!) ::
    runs (fun is row => if is[1]! < g.1.cells then T (s.first + (1 + j)) [is[0]!, row, 16 * is[1]! + is[2]!] else 0) 0
      (gatherWeights g.2 (coef r 2 * eq s.terms[0]!.2 1 j) s.terms[0]!.2 0 2 3)
def fine (A : Matrix) : List ℕ := [c, (A.gathers c)[0]!.1.cells, c, 2 ^ A.dealings[0]!.1 / block, block / c]
def along (shape : List ℕ) (f : ℕ → ℕ → F) : Values := fun is => f is[0]! (digits.V (is.zip shape).tail)
def placeOperands (T : ℕ → Values) (p : Side.V × Reduced.V × List Reduced.V) : List (List Values) := let (s, parted, before) := p
  [along (fine s.A) (onPlaces parted), along (fine s.A) (T s.first [·, 1, ·])] :: [1, 2].map fun j =>
    along [c, s.A.places / c] (onPlaces parted) :: runs (fun is row => T s.first [is[0]!, row, is[1]!]) (s.A.rows c)[j]!
      (gatherWeights (s.A.gathers c)[j]!.1 (coef before[j]! 0) before[j]! 0 1 2)
at_hint "over syndromes" b : List MatrixTerm × Secret =>
  Mind.onSecrets [b.2] fun v => b.1.map (syndromeOperands Setting.string v[0]!)
at_hint "over signs" b : List Side × Secret => Mind.onSecrets [b.2] fun v => b.1.map (signOperands Setting.string v[0]!)
at_hint "over first sums" b : Kept × List (Side × Reduced × (Gather × Gather) × ℕ) =>
  Mind.onIndex b.1 fun T => b.2.map (sumOperands Setting.string T)
at_hint "over places" b : Kept × List (Side × Reduced × List Reduced) => Mind.onIndex b.1 fun T => b.2.flatMap (placeOperands T)
end Readable.IndexEnd
