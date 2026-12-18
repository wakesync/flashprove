-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a region's terms on u are worth. -/
import Direct.Twins.Pages
import Direct.StageWeigh
noncomputable section
open scoped Classical
namespace Readable
open KL Direct Finset
variable [Setting]
local notation "c" => cardCount
/-- The weights on z(card, claim, page, row), and by claim and page those on (a, lane) that make z. -/
def Region.V.onValues (R : Region.V) (claims : List MemberClaim.V) : Values := fun l => (R.labels.deal l[2]!).elim 0 fun y =>
  let t := R.members[y.1]!; (claims.map fun z => if z.member = y.1 ∧ z.number = l[1]! ∧ l[3]! < Table.rows.V t then
    z.weights [l[0]!, y.2 / t.J2, y.2 % t.J2, l[3]!] else 0).sum
def Region.V.onPlaces (R : Region.V) (claims : List MemberClaim.V) (on : ℕ → F) (p a lane : ℕ) : F :=
  (claims.map fun z => if z.member = R.kind p then on z.number * z.toRowValues.weight a lane else 0).sum
namespace OnPages.V
variable (x : OnPages.V) (L : Layout) (f : Folded.V)
abbrev slab := x.region.toTable.slab x.first
/-- The weights on z at the point that step 1 left. -/
def values : F := let r := x.left; let eq := Reduced.eq.V r
  Reduced.coef.V r 0 * overAll (r.weights.map Arr.size.V) fun l => eq 0 l[0]! * eq 1 l[1]! * eq 2 l[2]! * eq 3 l[3]! * x.region.onValues x.claims l
/-- The masked weights on u and on its squares. -/
def linear : Row F := let r := x.left; let eq := Reduced.eq.V r; x.slab.spread fun side p _ a => Reduced.coef.V x.lanes 0 *
  (x.onTotals (x.region.kind p) + if a < x.slab.A then (∑ card ∈ range L.half, f.onCard [card] * eq 0 (L.half * side + card)) * x.ofL *
    Reduced.coef.V r 1 * eq 2 p * Layout.lanes (f.onLane [·]) (x.region.onPlaces x.claims (eq 1) p) a else 0)
def squares : Row F := x.slab.spread fun _ p _ _ => Reduced.coef.V x.lanes 0 * x.onSquares (x.region.kind p)
def worth (u v : Row F) : F := x.values + L.dot (x.linear L f) u + L.dot x.squares v
structure Fits : Prop where
  (region : x.region.Fine) (mem : x.slab ∈ L.tables)
  left : ∃ n, x.left.weights.map (·.shape) = [[c], [n], [x.slab.J1], [L.rows]] ∧ ∀ z ∈ x.claims, z.member < x.region.members.length ∧ z.number < n
  lanes : ∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] = Reduced.eq.V x.lanes 0 high * Reduced.eq.V x.lanes 1 low
end OnPages.V
/-- A region's table with the number of its first Gram matrix, the region, and the claims on its members. -/
abbrev Direct.Lodger := ((Placed.V × ℕ) × Region.V) × List MemberClaim.V
namespace Direct.Lodger
variable (q : Lodger)
abbrev slab := q.1.1.1.slab
/-- The weights and z. -/
def operand (L : Layout) (X : Wide F) : ℕ → Values
  | 0 => q.1.2.onValues q.2
  | _ => fun l => L.values X q.slab (q.1.2.onPlaces q.2 (if · = l[1]! then 1 else 0) l[2]!) l[0]! l[2]! 0 l[3]!
/-- What step 1 leaves of z, page by page. -/
def parts (r : Reduced.V) : List (Layout.Left F) := let eq := Reduced.eq.V r; (List.range q.slab.J1).map fun p =>
  ⟨q.slab.page p, 0, 0, fun card _ _ => Reduced.coef.V r 1 * eq 0 card * eq 2 p, q.1.2.onPlaces q.2 (eq 1) p⟩
def onPages (r lanes : Reduced.V) (two : TwoRows.V) (ofQ ofL : F) : OnPages.V :=
  ⟨q.1.2, q.1.1.1.first, q.2, r, lanes, ofL, fun k => ofQ * two.onSquares (q.1.1.2 + k), fun k => ofL * two.onTotals (q.1.1.2 + k)⟩
end Direct.Lodger
end Readable
