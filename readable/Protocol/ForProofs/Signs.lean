-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A test that sums of products of forms can't cancel between entries. -/
import KL.Scene
namespace Readable
open List KL.Even

abbrev FormPairs := List (Form × Form)
def coefAt (j : ℕ) (f : Form) : ℤ := ((f.2.filter (·.1 = j)).map (·.2)).sum
/-- Values at all settings of these planes, as digits of 32 bits: those of 1, of a form, and of a sum of products. -/
def twice (l : List ℕ) (low more : ℤ) : ℤ := low + (low + more) <<< (32 * 2 ^ l.length : ℕ)
def onesAt : List ℕ → ℤ | [] => 1 | _ :: l => twice l (onesAt l) 0
def formAt (f : Form) : List ℕ → ℤ | [] => f.1 | j :: l => twice l (formAt f l) (coefAt j f * onesAt l)
def sumAt (s : FormPairs) : List ℕ → ℤ
  | [] => (s.map fun q => q.1.1 * q.2.1).sum
  | j :: l => twice l (sumAt s l) (s.map fun (f, g) =>
      coefAt j f * formAt g l + coefAt j g * (formAt f l + coefAt j f * onesAt l)).sum
/-- A small sum on few planes is tried at all their settings at once: raised by 2 ^ 31, every digit has its top bit. -/
def triedOut (s : FormPairs) : Bool :=
  let planes := (s.flatMap fun q => (q.1.2 ++ q.2.2).map (·.1)).dedup
  (planes.length ≤ 18 ∧ (s.map fun q => q.1.size * q.2.size).sum < 2 ^ 31) &&
    let tops := 2 ^ 31 * onesAt planes; (sumAt s planes + tops).toNat &&& tops.toNat = tops.toNat
/-- If f isn't 0, its cofactors among the known products are, which fixes the planes of those that can't be less. -/
def givenNotZero (f : Form) (known : FormPairs) (g : Form) : Form :=
  let fixed := (known.filter fun k => k.1 = f ∧ k.2.lo = 0).flatMap (·.2.2.filter (·.2 ≠ 0))
  (g.1 + (g.2.map fun p => if (fixed.lookup p.1).any (· < 0) then p.2 else 0).sum, g.2.filter fun p => (fixed.lookup p.1).isNone)
/-- f can't be negative, or it is 1 less a part of a known sum that is 0 or 1. -/
def underOne (known : FormPairs) (f : Form) : Bool := 0 ≤ f.lo || f.1 = 1 && known.any fun k =>
  k.1.1 = 0 ∧ k.2 = (-1, k.1.2) ∧ k.1.2.all (0 ≤ ·.2) ∧ (f.2.map fun p => (p.1, -p.2)).isSublist k.1.2
/-- On bits no sum is negative once those before it are 0. The first sum of several products goes behind the products that are
never negative, if it can; then come all single products, then the other sums.
Each is tried by its factors, by the values of its first plane, or with the known products that share a plane with it. -/
def rising (all : List FormPairs) : Bool :=
  let (single, sums) := all.partition (·.length = 1)
  let near (l known : FormPairs) := known.filter fun k => (k.1.2 ++ k.2.2).any fun p => l.any fun q => q.1.has p.1 || q.2.has p.1
  let first := (sums.take 1).filter fun l => triedOut l || nonnegs 300 (near l (single.filter (nonnegs 1 [])).flatten) l
  let by' (q : Form × Form) (known : FormPairs) := let put := givenNotZero q.1 known
    (q.1.2.take 1).any (fun p => ([0, 1] : List ℤ).all fun x => nonneg 1 [] (q.1.set p.1 x) (q.2.set p.1 x)) ||
    nonnegBy 300 (known.map (Prod.map put put)) (first.flatten.map (Prod.map put put)) (put q.1) (put q.2)
  single.flatten.reverse.tails.all (fun
    | q :: before => underOne before q.1 && underOne before q.2 || by' q (near [q] before) | [] => true) &&
  (sums.drop first.length).all fun l => nonnegs 300 (near l single.flatten) l
end Readable
