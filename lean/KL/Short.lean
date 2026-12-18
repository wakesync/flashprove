-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Short.lean: tests of whole numbers that read short runs of a toss's bits. -/
import KL.Math
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
open scoped NNRat

/-- A stride with its variable, and in a window the digit that is added to it. -/
abbrev Slide := ℕ × Var × Option Var
/-- A bit of the leaf pool. -/
structure Tap where
  (pool off : ℕ) (slides : List Slide)
deriving DecidableEq, Repr, Inhabited
def strided (ss : List Slide) : List (ℕ × Var) := ss.flatMap fun s => (s.1, s.2.1) :: s.2.2.toList.map (s.1, ·)
def Tap.aff (t : Tap) : Aff := ⟨t.off, strided t.slides⟩
def Tap.factor (t : Tap) : Factor := (.leaf t.pool, [t.aff])
/-- Each stride passes all that follow. -/
def descends : List Slide → Bool | [] => true | s :: ss => Aff.most ⟨0, strided ss⟩ < s.1 && descends ss
def Tap.label (made : List (ℕ × ℕ × Made)) (t : Tap) : ℕ := (made.lookup t.pool).elim 0 (·.1)
def Tap.fits (made : List (ℕ × ℕ × Made)) (t : Tap) : Bool := descends t.slides ∧ (made.lookup t.pool).any fun q => match q.2 with | .bits [n] => t.aff.most ≤ n | _ => false
def Tap.apart (made : List (ℕ × ℕ × Made)) (a b : Tap) : Bool := a.label made ≠ b.label made ∨ a.aff.most < b.off ∨ b.aff.most < a.off
def Tap.covers (ts : List Tap) (vs : List Var) : Bool := ∀ v ∈ vs, v.top = 0 ∨ ∃ t ∈ ts, v ∈ t.aff.vars
def Tap.windows (t : Tap) (ks js : List Var) : Bool := ∀ x ∈ t.slides, ∀ j ∈ x.2.2, x.2.1 ∈ ks ∧ j ∈ js ∧ x.2.1.top ≤ 1 ∧ j.top ≤ 1

/-- A level of a chain: its lanes, what it adds up, and its bits. -/
structure Tier where
  (ks vs : List Var) (tap : Tap)
deriving DecidableEq, Repr, Inhabited
/-- A tensor, each axis in digits, with its levels. In a ring a level is a polynomial, with the lanes as its coefficients. -/
structure Strand where
  (y : ℕ) (axes : List (List Var)) (tiers : List Tier)
deriving DecidableEq, Repr
namespace Strand
variable (made : List (ℕ × ℕ × Made)) (s : Strand)
def tier (t : ℕ) : Tier := s.tiers.getD t default
def shape : List ℕ := s.axes.map fun g => volume (tops g) - 1
def bound : ℕ → List Var | 0 => [] | t + 1 => (s.tier t).vs ++ bound t
def factors : ℕ → List Factor | 0 => [(.leaf s.y, s.axes.map radix)] | t + 1 => (s.tier t).tap.factor :: factors t
def chained : Term := ⟨1, s.bound s.tiers.length, s.factors s.tiers.length⟩
def power (t : ℕ) : Aff := radix (s.tier t).ks
def coiled (m : Aff) : Term := ⟨1, s.bound 3, (.tie 0, [m, (s.power 0).add ((s.power 1).add (s.power 2))]) :: s.factors 3⟩
/-- The levels' bits lie apart, and no other tensor reads those of the last. -/
def laid (all : List Strand) : Bool := s.axes.flatten.Nodup ∧ (∀ t < s.tiers.length, (s.tier t).tap.fits made ∧ ∀ u < t, (s.tier u).tap.apart made (s.tier t).tap) ∧
  ∀ o ∈ all.erase s, ∀ r ∈ o.tiers, r.tap.apart made (s.tier (s.tiers.length - 1)).tap
def chains (gs : List Var) : Bool := s.tiers ≠ [] ∧ ∀ t < s.tiers.length, let r := s.tier t
  (gs ++ r.ks ++ r.vs).Nodup ∧ Tap.covers [r.tap] (gs ++ r.ks ++ r.vs) ∧ (∀ v ∈ gs ++ r.ks, v ∉ s.axes.flatten) ∧
  (∀ u < t, (∀ v ∈ r.ks, v ∉ (s.tier u).tap.aff.vars) ∧ ∀ v ∈ (s.tier u).vs, v ∉ r.tap.aff.vars) ∧
  r.tap.windows (gs ++ r.ks) s.axes.flatten
def coils (ms : List Var) : Bool := s.tiers.length = 3 ∧ (ms ++ s.bound 3).Nodup ∧ (ms ++ s.tiers.flatMap (·.ks) ++ s.axes.flatten).Nodup ∧ Tap.covers (s.tiers.map (·.tap)) (s.bound 3) ∧
  (s.power 0).most + ((s.power 1).most + (s.power 2).most) < volume (tops ms) ∧ ∀ t < 3, let r := s.tier t
    Tap.covers [r.tap] r.ks ∧ r.tap.aff.vars ⊆ r.ks ++ s.axes.flatten ∧ ∀ x ∈ r.tap.slides, x.2.2 = none
def lanes (t : ℕ) : ℕ := volume (tops (s.tier t).ks)
def errChain (gs : List Var) : ℚ≥0 := (∑ t ∈ range s.tiers.length, 1 / 2 ^ s.lanes t) ^ volume (tops gs)
def errRing : ℚ≥0 := 1 / 2 ^ s.lanes 0 + (1 / 2 ^ (s.lanes 2 / 4) + 2 ^ (s.lanes 2 / 4) / 2 ^ (s.lanes 1 + 1))
end Strand

/-- Chained subset sums in groups vs, or a product of three polynomials with coefficient number vs. -/
structure Sieve where
  (ring : Bool) (vs : List Var) (all : List Strand) (lo hi : ℤ)
deriving DecidableEq, Repr
namespace Sieve
variable (c : Sieve)
def terms : List Term := c.all.map fun s => if c.ring then s.coiled (radix c.vs) else s.chained
def old : List ℕ := c.all.map (·.y)
def new : List ℕ := ((ids c.terms).filter (· ∉ c.old)).dedup
def fits (made : List (ℕ × ℕ × Made)) : Bool := ∀ s ∈ c.all, s.laid made c.all ∧ if c.ring then s.coils c.vs else s.chains c.vs
def err : ℚ≥0 := (c.all.map fun s => if c.ring then s.errRing else s.errChain c.vs).foldr max 0
def reach (s : Strand) : ℤ := 2 ^ (s.tiers.length - 1) * (c.hi - c.lo)
/-- If the sums are in range, the tensors are small. -/
def Says {F : Type} [Field F] (σ : Leaves F) : Prop :=
  (∀ e, Ok e → ∃ n : ℤ, c.lo ≤ n ∧ n ≤ c.hi ∧ sumT σ e c.terms 0 = n) → ∀ s ∈ c.all, withinF (σ s.y) s.shape (-c.reach s) (c.reach s)
end Sieve

/-- The draw by the n bytes of D, mod m, compares a and b, whose first index is (side, number). -/
structure Lots where
  (a b D : ℕ) (rows : List ℕ) (e n m S g j Q : ℕ) (parts : List Lot) (packed : Bool)
deriving DecidableEq, Repr
namespace Lots
variable (c : Lots)
def ok : Bool := c.g ∣ digitTop c.packed ∧ c.g ∣ c.m ∧ 0 < c.m ∧ c.j * c.Q * c.S ≤ c.n ∧ ∀ d ∈ c.parts, d.ok ∧ [d.S, d.g, d.Q] = [c.S, c.g, c.Q] ∧ d.j = c.j ∧ d.packed = c.packed
def fits (made : List (ℕ × ℕ × Made)) : Bool := (made.lookup c.D).any (·.2 = .bytes c.n c.m c.packed) ∧ c.ok ∧ Lot.tile c.Q 0 c.parts
def err : ℚ≥0 := (((c.g - 1 : ℕ) : ℚ≥0) / c.g) ^ (c.j * (c.e + 1))
def Says {F : Type} [Field F] (σ : Leaves F) : Prop := let same (x : ℕ) := ∀ l, In l c.rows → σ c.a (x :: l) = σ c.b (x :: l)
  (∀ d ∈ c.parts, ∀ s < c.S, ∀ h < d.J1 * d.J2, (∀ k < c.j, ∀ i, c.g * i < d.A → ∃ v, σ c.D [d.byte s h k i, v] = 1 ∧ same (d.column s h (d.drawn i v))) ∧
    ∀ t < c.g * d.w, d.A ≤ t → same (d.column s h t)) → closeF (σ c.a) (σ c.b) (c.S * c.Q * c.g) c.rows c.e
end Lots
/-- A table's picks M, with variables for its row, its place, and the numbers without a place. -/
structure Lotted where
  (d : Lot) (M : ℕ) (r s j1 a j2 h : Var)
deriving DecidableEq
def Lotted.claims (x : Lotted) (a b : ℕ) (rows : List Var) : List Claim := let d := x.d; let ps := [x.s, x.j1, x.a, x.j2]
  let at' (y off : ℕ) (t : Var) : Factor := (.leaf y, ⟨d.q0 * d.g + off, [(d.Q * d.g, x.s), (d.J2 * d.w * d.g, x.j1), (d.w * d.g, x.j2), (1, t)]⟩ :: rows.map var)
  (if d.A = 0 then [] else [⟨[], [⟨1, ps, [(.leaf x.M, [var x.r, radix ps]), at' a 0 x.a]⟩, ⟨-1, ps, [(.leaf x.M, [var x.r, radix ps]), at' b 0 x.a]⟩]⟩]) ++
    if d.A = d.g * d.w then [] else [equal (at' a d.A x.h) [one (at' b d.A x.h)]]
def Lotted.ok (x : Lotted) (rows : List Var) : Bool := let d := x.d
  ([x.r, x.h, x.s, x.j1, x.a, x.j2] ++ rows).Nodup ∧ [x.s.top + 1, x.j1.top + 1, x.j2.top + 1, x.r.top, x.a.top] = [d.S, d.J1, d.J2, d.rows - 1, d.A - 1] ∧ d.g * d.w ≤ d.A + x.h.top + 1
/-- The picks in group i, by the byte's value (h, w), with w = o mod the group's size. -/
def Lot.picks (d : Lot) (M D : ℕ) (s j1 j2 k s' j1' a j2' h w t o : Var) (i : Aff) : Claim :=
  equal (.leaf M, [((radix [s, j1, j2, k]).scale d.groups).add i, radix [s', j1', a, j2']]) [⟨1, [h, w, t, o], [(.tie 0, [var s, var s']), (.tie 0, [var j1, var j1']), (.tie 0, [var j2, var j2']),
    (.tie 0, [var a, (i.scale d.g).add (var o)]), (.tie 0, [var w, radix [t, o]]),
    (.leaf D, [Aff.add ⟨d.q0 * d.S, [(d.Q * d.S, k), (d.J2 * d.w * d.S, j1), (d.w * d.S, j2), (1, s)]⟩ (i.scale d.S), radix [h, w]])]⟩]
def Lot.sized (d : Lot) (n m : ℕ) (s j1 j2 k s' j1' a j2' h w t o : Var) (i : Aff) : Bool := d.ok ∧ d.j * d.Q * d.S ≤ n ∧
  [s, j1, j2, k, j1', a, j2', w].map (·.top + 1) = [d.S, d.J1, d.J2, d.j, d.J1, d.A, d.J2, d.g] ∧ (h.top + 1) * d.g = m ∧ d.g ≤ (t.top + 1) * (o.top + 1) ∧ [h, w, t, o].Nodup ∧
  (∀ v ∈ [s, j1, j2, k, s', j1', a, j2'] ++ i.vars, v ∉ [h, w, t, o]) ∧ min d.g (d.A - d.g * i.c) = o.top + 1 ∧ min d.g (d.A - d.g * i.most) = o.top + 1
end KL
