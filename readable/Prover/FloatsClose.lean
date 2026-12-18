-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover in the closing of a late claim: quotient, carries, advice and riders. -/
import Floats.Runs
import Floats.Push
import Dyadic.Body
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset Polynomial
variable [Setting] {ω : World}
local notation "c" => cardCount
omit [Setting] in
/-- The number in the range of w bits with a sign that leaves the same rest. -/
def wrapped (w : ℕ) (n : ℤ) : ℤ := (n + 2 ^ (w - 1)) % 2 ^ w - 2 ^ (w - 1)
omit [Setting] in
/-- Word i of k; the top one has the sign. -/
def wordOf (k : ℤ) (i : ℕ) : ℤ := if i < 7 then k / 2 ^ (72 * i) % 2 ^ 72 else wrapped 73 (k / 2 ^ (72 * i))
omit [Setting] in
/-- What has to be 0: the spelled sum P less q k and (256 - X) carries. -/
def slack {R : Type} [CommRing R] (X P : R) (q : ℕ) (k carry : ℕ → R) : R :=
  P - spellAt 4 false X q * ∑ i ∈ range 8, X ^ (9 * i) * k i - (256 - X) * ∑ i ∈ range 80, X ^ i * carry i
def quotientOf (x : LateSum.V) (P : ℤ[X]) : ℕ → ℤ := wordOf (P.eval 256 / x.modulus)
def carryOf (x : LateSum.V) (P : ℤ[X]) (i : ℕ) : ℤ :=
  wrapped (LateSum.width.V x c) (-(slack X P x.modulus (C <| quotientOf x P ·) 0 /ₘ (X - C 256)).coeff i)
namespace Mind
variable (m : Mind) (x : LateSum.V) (h : Hid)
def whole : Tabs ℤ := fun id l => (x.read (m.get "table" · h) id l).valMinAbs
def numbers (y : Number) (l : List ℕ) : ℤ := (y.at (m.meanings h) l).valMinAbs
/-- Words that the cards hold in runs of n, by the spelled sum. -/
def carries (y : SecretV) (n : ℕ) (f : ℤ[X] → ℕ → ℤ) : Mind :=
  m.fill y fun h l => f (x.poly (m.whole x h) (m.numbers h)) (n * l[0]! + l[1]!)
def advice (pages : List Page.V) : Mind := pages.foldl (fun m x => m.set "table" x.table.id fun _ => x.bits) m
end Mind
/-- The forms of a section's digits on a table, on (card, chunk, i). -/
def spelledIn (s : Section.V) (first : ℕ) (T : Values) : Values := fun l => let w := 128 / s.digits
  ∑ k ∈ range 126, Section.w.V s (k / w) * 2 ^ (k % w) * T [l[0]!, first + l[1]!, l[2]! / 32, k, l[2]! % 32] -
    if s.signed then ∑ d ∈ range 15, 128 * Section.w.V s d else 0
def pageOperands (pages : List Page.V) (n : ℕ) : Operands := fun _ θ =>
  (pages.flatMap fun x => (Page.firsts.V x).map fun q => spelledIn q.1 q.2 (θ x.table.id))[n]!
/-- u under the weights on chunks, on (card, block, i). -/
def hurried (f : Folded.V) (t : Placed.V) (w : LeftOnU.V) (u : Values) : Values :=
  fun l => ∑ side ∈ range f.sides, ∑ j1 ∈ range t.toTable.J1,
  ∑ j2 ∈ range t.toTable.J2, w.onChunk side j1 j2 * u [l[0]!, side, Placed.blockAt.V t j1 j2 l[1]!, l[2]!]
/-- What a rider weighs. -/
def Ride.operand (y : Ride) : Load Values := fun θ μ l => let n := y.summand.dims[1]!.size * l[0]! + l[1]!; match y.onto with
  | .inl t => t.slab.entry θ l[0]! l[1]! l[2]! l[3]! l[4]! l[5]!
  | .inr (.inl (w, onLimb)) => limbed onLimb (θ w.commitment) w.part (y.summand.dims[2]!.size * n + l[2]!)
  | .inr (.inr (.inl numbers)) => if l[0]! < c then numbers[l[1]! / 8]?.elim 0 (·.at μ [l[0]!, l[1]! % 8]) else 0
  | .inr (.inr (.inr U)) => if InBox [n] U.shape then U.at μ 1 [n] else 0
/-- The operands of the riders. -/
def Mind.riding (m : Mind) (l : List Ride) : Mind :=
  { m with get := Function.update m.get "beside" fun n h => l[n.unpair.1]?.elim 0 (·.operand (m.get "table" · h) (m.meanings h)) }
@[den] theorem den_quotient {a : LateSum × Secret} {b} : den ω a b →
    den ω (hint "quotient" a) (V.ghost (·.carries b.1 b.2 (8 / c) (quotientOf b.1))) := fun _ => den_hint
@[den] theorem den_carries {a : LateSum × Secret} {b} : den ω a b →
    den ω (hint "carries" a) (V.ghost (·.carries b.1 b.2 (80 / c) (carryOf b.1))) := fun _ => den_hint
@[den] theorem den_advice {a : List Page} {b} : den ω a b → den ω (hint "advice" a) (V.ghost (·.advice b)) := fun _ => den_hint
@[den] theorem den_pages {a : List Page} {b} : den ω a b → den ω (hint "pages" a) (V.operands (pageOperands b)) :=
  fun _ => den_hint
@[den] theorem den_hurry {a : Folded × Placed × LeftOnU} {b} : den ω a b →
    den ω (hint "hurry" a) (V.ghost fun m => m.operands fun _ _ h => hurried b.1 b.2.1 b.2.2 (m.of b.1.u h)) := fun _ => den_hint
@[den] theorem den_riders {a : List Readable.Rider} {b} : den ω a b → den ω (hint "riders" a) (V.ghost (·.riding b)) :=
  fun _ => den_hint
end Readable.Direct
