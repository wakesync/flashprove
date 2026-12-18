-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bin.lean: how the field E reads the leaves, claims over it, binary roots, and what ghosts and coins make true there. -/
import KL.Short
import KL.FoldMath
import KL.FoldCode
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
open scoped NNRat

abbrev Span := ℤ × ℤ
abbrev Bounds := List (ℕ × List ℕ × Span)
def inShape (args : List Aff) (shape : List ℕ) : Prop := In (args.map Aff.most) shape
instance (args shape) : Decidable (inShape args shape) := by unfold inShape; infer_instance
def Span.mul (a b : Span) : Span :=
  (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)), max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)))
/-- Leaf 8 id + 2 at l ++ [n, g] is the number of n limbs at l, over 2 ^ g. -/
def longAt (id : ℕ) (args : List Aff) (n g : ℕ) : Factor := (.leaf (8 * id + 2), args ++ [num n, num g])
/-- Exact and late claims read leaf 8 id as the integer of leaf id, 8 id + 1 as the modulus that it holds, 5 as 2 and 6 as a half. A factor is whole after so many doublings, and then lies in a span. -/
def halvings : Factor → ℕ | (.power 6, a :: _) => a.most | (.leaf i, args) => if i % 8 = 2 then (args.getLastD (num 0)).c else 0 | _ => 0
/-- Sizes bound long leaves; the last number of a shape counts the limbs. -/
def reach (bounds sizes : Bounds) : Factor → Option Span
  | (.leaf i, args) => if i % 8 = 1 then some (1, 2 ^ 126 - 1)
      else if i % 8 = 0 then some (((bounds.lookup (i / 8)).filter fun b => inShape args b.1 ∧ -2 ^ 126 ≤ b.2.1 ∧ b.2.2 ≤ 2 ^ 126).elim (-2 ^ 127, 2 ^ 127) (·.2))
      else let as := args.dropLast.dropLast; let n := (args.dropLast.getLastD (num 0)).c
        if (.leaf i, args) = longAt (i / 8) as n (halvings (.leaf i, args))
        then some (((sizes.lookup (i / 8)).filter fun b => inShape as b.1.dropLast ∧ b.1.getLastD 0 = n).elim (-2 ^ (127 + 64 * n), 2 ^ (127 + 64 * n)) (·.2)) else none
  | (.tie _, _) => some (0, 1)
  | (.power 5, a :: _) => some (1, 2 ^ a.most)
  | (.power 6, a :: _) => some (1, 2 ^ (a.most - a.c))
  | _ => none
/-- The bound variables, but for the last if the first factor fixes it. -/
def Term.roaming (t : Term) : List Var := match t.fs, t.bound.getLast? with
  | (.tie 0, [a, b]) :: _, some v => if v ∉ a.vars ∧ 0 < b.weight v then t.bound.dropLast else t.bound
  | _, _ => t.bound
def Term.halves (t : Term) : ℕ := (t.fs.map halvings).sum
def Term.reach (bounds sizes : Bounds) (shift : ℕ) (t : Term) : Option Span := (t.fs.mapM (KL.reach bounds sizes)).bind fun ss =>
  let c : ℤ := t.coef * 2 ^ (shift - t.halves) * volume (tops t.roaming); if t.halves ≤ shift then some (Span.mul (c, c) (ss.foldr Span.mul (1, 1))) else none
/-- The terms' sum times 2 ^ shift is an integer in this span. -/
def spanOf (bounds sizes : Bounds) (shift : ℕ) (ts : List Term) : Option Span :=
  if names ts = [] then (ts.mapM (Term.reach bounds sizes shift)).map fun ss => ((ss.map (·.1)).sum, (ss.map (·.2)).sum) else none
/-- From lo on and under hi. -/
def spanned (bounds sizes : Bounds) (shift : ℕ) (ts : List Term) (lo hi : ℤ) : Bool := (spanOf bounds sizes shift ts).any fun s => lo ≤ s.1 ∧ s.2 < hi
/-- The definition of a long leaf. -/
structure Let where
  (id : ℕ) (params : List Var) (n g : ℕ) (body : List Term)
deriving DecidableEq, Repr
def Let.claim (d : Let) : Claim := equal (longAt d.id (d.params.map var) d.n d.g) d.body
def sizesOf (bounds : Bounds) (defs : List Let) (first : Bounds := []) : Bounds := defs.foldl (fun sizes d =>
  if d.params.Nodup then ((spanOf bounds sizes d.g d.body).toList.map (d.id, tops d.params ++ [d.n], ·)) ++ sizes else sizes) first
def digitOff (width : ℕ) (signed : Bool) : ℤ := if signed then 2 ^ (width - 1) else 0
def digitBase (width count : ℕ) (signed : Bool) : ℤ := ∑ j ∈ range count, digitOff width signed * 2 ^ (width * j)
def digitOf (n : ℤ) (width count : ℕ) (signed : Bool) (j : ℕ) : ℤ := (n + digitBase width count signed) / 2 ^ (width * j) % 2 ^ width - digitOff width signed
/-- A claim over a second field, under bounds on leaves. Its leaf 8 id + v is view v of the leaf id; the coin (round, j) is its leaf j once the round is below now. -/
structure Over where
  (given : Bounds) (now : ℕ) (c : Claim)
deriving DecidableEq, Repr
/-- A binary root of 2 ^ bits rows: words f [position, row], answers [point and row, word], points z [point, word], so many beyond one; early, laid as the answers, is what the skipped columns add to them. -/
structure Root where
  (f ans z bits : ℕ) (code : Code) (more : ℕ) (early : ℕ := 0)
deriving DecidableEq, Repr
/-- A folded tree: words f [leaf, 16], answers and points [point, word]. -/
structure Folded where
  (f ans z : ℕ) (code : FoldCode)
deriving DecidableEq, Repr
/-- Trees (f, ans, z) that M opens together; g [tree, coefficient div 2, coefficient mod 2] holds words. -/
structure Shelf where
  (trees : List (ℕ × ℕ × ℕ)) (code : FoldCode) (g M t cell : ℕ)
deriving DecidableEq, Repr
/-- Terms modulo p (none), in G (false) or modulo l (true), with the variable of their places. -/
abbrev Netted := Option Bool × Var × List Term
/-- An exact sum lies from lo on, and under hi or (shut) up to it. -/
structure Extent where
  (terms : List Term) (lo hi : ℤ) (shut : Bool)
deriving DecidableEq, Repr
/-- Rules modulo p, and exact ones. -/
structure Ruled where
  (plain : List (List Term)) (exact : List Extent)
deriving DecidableEq, Repr
/-- A prescribed table with exact rules: its own, and beside them loose ones, or more that make a setting strict. Either fix the sums outs. T stands for the table, inner for leaves that only its rules and its copies have;
other leaves are numbered by their place in a list. -/
structure Chart where
  (T : ℕ) (ps rows : List Var) (inner : List ℕ) (own loose more : Ruled) (outs : List (List Term))
deriving DecidableEq, Repr
def Chart.rules (t : Chart) (strict : Bool) : Ruled := let r := if strict then t.more else t.loose; ⟨t.own.plain ++ r.plain, t.own.exact ++ r.exact⟩
/-- Leaves that others fix: a sum over E, a root's value [column, row, word], the 64 bits of words (first index); a sum modulo the prime q, the digits (last index) of an exact sum times 2 ^ shift; a leaf that meets some claims in the place of self, if there is one;
x ^ (q - 2) modulo q, or the bit that says that this is x's inverse; the 126 bits (first index) of a residue, the last weighing q - 2 ^ 125. -/
inductive Ghost
  | sum (params : List Var) (body : List Term) | value (O : Root) | bits (a : ℕ) (shape : List ℕ)
  | residue (q : ℕ) (params : List Var) (body : List Term) | digits (params : List Var) (body : List Term) (shift width count : ℕ) (signed : Bool)
  | chart (t : Chart) (outer : List ℕ) | tally (pre : List ℕ) (parts : Parts) (V top limbs : ℕ) | quotient (q : ℕ) (body : List Term) (n : ℕ) | carries (a top : ℕ)
  | such (self : ℕ) (shape : List ℕ) (claims : List Claim)
  | sumG (params : List Var) (body : List Term) | exp (params : List Var) (body : List Term) | hot (a : ℕ) (shape : List ℕ) (top : ℕ) | folded (O : Folded)
  | inverse (q x : ℕ) (flag : Bool) | below (q x : ℕ) (shape : List ℕ)
deriving DecidableEq, Repr
/-- What a draw makes true. ks, k and g are leaves of E. -/
inductive Luck
  | settle (now : ℕ) (c : Claim) | outside (O : Root) | fold (O : Root) (ks : List ℕ) (k : ℕ)
  | ready (O : Root) (plan : Halvings) | halve (O : Root) (ks : List ℕ) (e : ℕ) (js : List ℕ) (t : List Halving × ℕ) (rest : Halvings)
  | cells (O : Root) (ks : List ℕ) (g M t cell : ℕ) | point (D x ny nx : ℕ) | late (q now : ℕ) (c : Claim) | prime (q : ℕ) (given : Bounds) (defs : List Let) (all : List Claim) (L : ℕ)
  | third (log : Bool) (now : ℕ) (c : Claim) | round (C B t : ℕ) (c x : Var) (lam : List Term) | net (M P rows : ℕ) (tr b i : Var) (all : List Netted) | foldOutside (O : Folded) | foldCells (all : List Shelf)
  | sieve (c : Sieve) | lots (c : Lots) | along (D x : ℕ) (pre : List ℕ) (n : ℕ)
deriving DecidableEq, Repr

def under (is : List ℕ) : List ℕ := (is.filter (· % 8 ∉ [5, 6])).map (· / 8)
def Claim.reads (now : ℕ) (c : Claim) : List ℕ := under (ids c.terms ++ ((names c.terms).filter (·.1 < now)).map (·.2))
def Over.ids (o : Over) : List ℕ := o.c.reads o.now ++ o.given.map (·.1)
def Over.reid (r : ℕ → ℕ) (o : Over) : Over := ⟨o.given.map (Prod.map r id), o.now, o.c.reid fun i => 8 * r (i / 8) + i % 8⟩
def Root.ids (O : Root) : List ℕ := [O.f, O.ans, O.z]
def Ghost.ids : Ghost → List ℕ
  | .sum _ body => under (KL.ids body ++ (names body).map (·.2)) | .value O => O.ids | .bits a _ => [a]
  | .residue q _ body => q :: under (KL.ids body ++ (names body).map (·.2)) | .digits _ body .. => under (KL.ids body ++ (names body).map (·.2))
  | .chart _ outer => outer | .tally _ parts V .. => V :: parts.map (·.1) | .quotient q body _ => q :: under (KL.ids body) | .carries a _ => [a]
  | .such self _ claims => (claims.flatMap (KL.ids ·.terms)).filter (· ≠ self)
  | .sumG _ body | .exp _ body => under (KL.ids body ++ (names body).map (·.2)) | .hot a .. => [a] | .folded O => [O.f, O.ans, O.z]
  | .inverse q x _ | .below q x _ => [q, x]
def Ghost.shape : Ghost → List ℕ
  | .chart t _ => (volume (tops t.ps) - 1) :: tops t.rows | .tally pre _ _ top _ => pre ++ [top] | .quotient _ _ n => [n - 1] | .carries _ top => [top] | .such _ shape _ => shape
  | .sum params _ => tops params ++ [extTop] | .value O => [O.code.len - 1, 2 ^ O.bits - 1, extTop] | .bits _ shape => 63 :: shape
  | .residue _ params _ => tops params | .digits params _ _ _ count _ => tops params ++ [count - 1]
  | .sumG params _ | .exp params _ => tops params ++ [1] | .hot _ shape top => shape ++ [top] | .folded O => [O.code.len / 2 - 1, 1]
  | .inverse .. => [] | .below _ _ shape => 125 :: shape
/-- The verifier computes it from shown leaves. -/
def Ghost.plain : Ghost → Bool
  | .value _ | .chart .. | .tally .. | .quotient .. | .carries .. | .such .. | .hot .. | .folded _ | .below .. => false | .residue _ params _ | .digits params .. | .sumG params _ => params.Nodup
  | .exp params body => params.Nodup ∧ ∀ i ∈ KL.ids body ++ (names body).map (·.2), i % 8 ≠ 3 | _ => true
/-- What was fixed before the draw. -/
def Luck.old : Luck → List ℕ
  | .settle now c => c.reads now | .outside O | .ready O _ => [O.f] | .fold O ks _ => O.ids ++ ks.map (· / 8) | .halve O ks .. => (if O.code.skip = 0 then O.f else O.early) :: O.ids ++ ks.map (· / 8) | .cells O ks g .. => O.f :: (g :: ks).map (· / 8) | .point D .. => [D]
  | .late q now c => q :: c.reads now | .prime _ given defs all _ => given.map (·.1) ++ (defs.map Let.claim ++ all).flatMap (·.reads 0)
  | .third _ now c => c.reads now | .round C B _ _ _ lam => C :: B :: under (KL.ids lam) | .net _ _ _ _ _ _ all => all.flatMap fun x => if x.1 = none then KL.ids x.2.2 else under (KL.ids x.2.2)
  | .foldOutside O => [O.f] | .foldCells all => all.flatMap fun s => s.g :: s.trees.map (·.1)
  | .sieve c => c.old | .lots c => [c.a, c.b] | .along D .. => [D]
/-- What the draw makes. -/
def Luck.new : Luck → List ℕ
  | .settle now c | .late _ now c | .third _ now c => (((names c.terms).filter (·.1 = now)).map (·.2)).dedup.map (· / 8) | .outside O | .ready O _ => [O.z] | .fold _ _ k => [k / 8] | .halve _ _ _ js .. => js.map (· / 8) | .cells _ _ _ M .. => [M] | .point _ x .. => [x]
  | .prime q .. => [q] | .round _ _ t .. => [t] | .net M P .. => [M, P] | .foldOutside O => [O.z] | .foldCells all => (all.map (·.M)).dedup
  | .sieve c => c.new | .lots c => [c.D] | .along _ x .. => [x]
/-- How many coins the leaf j of E holds, and their bits. -/
def coinRoom (made : List (ℕ × ℕ × Made)) (j : ℕ) : ℕ × ℕ := match made.lookup (j / 8) with
  | some (_, .ext n) => if j % 8 = 2 then (n, coinBits) else (0, 0)
  | some (_, .lanes n) => if j % 8 = 3 then (n, 128) else (0, 0)
  | _ => (0, 0)
def lateRoom (made : List (ℕ × ℕ × Made)) (j : ℕ) : ℕ := match made.lookup (j / 8) with | some (_, .late n) => if j % 8 = 0 then n else 0 | _ => 0
def thirdRoom (made : List (ℕ × ℕ × Made)) (log : Bool) (j : ℕ) : ℕ := match made.lookup (j / 8) with
  | some (_, .third n) => if log = false ∧ j % 8 = 2 then n else 0 | some (_, .expo n) => if log = true ∧ j % 8 = 1 then n else 0 | _ => 0
/-- The sums under a net: place x of trial tr is row lines tr + x of M, which picks its bucket b; P has a bit for each bucket, trial and item. -/
def Netted.sums (M P lines : ℕ) (tr b i : Var) (x : Netted) : Claim := let r := if x.1 = none then 1 else 8
  ⟨[], x.2.2.map (Term.inside ⟨1, [x.2.1, b], [(.leaf (r * M), [⟨0, [(lines, tr), (1, x.2.1)]⟩, var b]), leaf (r * P) [b, tr, i]]⟩)⟩
def Luck.fits (made : List (ℕ × ℕ × Made)) (bits : ℕ) : Luck → Bool
  | .settle now c => ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now →
      (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < (coinRoom made k.2).1 ∧ bits = (coinRoom made k.2).2
  | .outside O => (O.code.johnson ∧ O.code.n ≤ 2 ^ 32) ∧ coinRoom made (8 * O.z + 2) = (1, bits)
  | .fold O ks k => (O.code.johnson ∧ O.code.n ≤ 2 ^ 32) ∧ ks.length < O.bits ∧ coinRoom made k = (1, bits) ∧ O.more = 0 ∧ O.code.skip = 0
  | .ready O plan => (O.code.johnson ∧ O.code.n ≤ 2 ^ 32) ∧ plan.fit O.code O.code.e ∧ coinRoom made (8 * O.z + 2) = (O.more + 1, coinBits)
  | .halve _ _ _ js t _ => js.length = t.1.length ∧ ∀ k ∈ js, coinRoom made k = (1, coinBits)
  | .cells O _ _ M t cell => (made.lookup M).any (·.2 = .cells O.code.n t cell)
  | .point _ x ny nx => (made.lookup x).any (·.2 = .points) ∧ ny + nx < 2 ^ 127
  | .late _ now c => ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now → (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < lateRoom made k.2
  | .prime q given defs all L => let sizes := sizesOf given defs
      (made.lookup q).any (·.2 = .prime) ∧ ∀ c ∈ all, c.pending = [] ∧ spanned given sizes ((c.terms.map Term.halves).foldr max 0) c.terms (1 - 2 ^ L) (2 ^ L)
  | .third log now c => ∀ t ∈ c.terms, ∀ f ∈ t.fs, ∀ k ∈ f.1.names, k.1 = now → (if f.1 = .vec k then (f.2.getD 0 (num 0)).most else 0) < thirdRoom made log k.2
  | .round _ _ t c x lam => min c.top 1 < thirdRoom made true (8 * t + 1) ∧ c.top + x.top < 2 ^ 126 ∧ names lam = []
  | .net M P rows tr b i all => (made.lookup M).any (·.2 = .wires ((tr.top + 1) * rows) (b.top + 1)) ∧ (made.lookup P).any (·.2 = .bits [b.top, tr.top, i.top]) ∧ (b.top + 1).Prime ∧
      ∀ x ∈ all, x.2.1.top < rows * b.top ∧ [x.2.1, tr, b, i].Nodup ∧ ∀ t ∈ x.2.2, x.2.1 ∉ t.bound ∧ ∀ v ∈ [tr, b, i], v ∉ t.bound ∧ v ∉ t.vars
  | .foldOutside O => O.code.ok ∧ coinRoom made (8 * O.z + 2) = (foldTop + 1, coinBits)
  | .foldCells all => ∀ s ∈ all, (made.lookup s.M).any (·.2 = .cells s.code.n s.t s.cell) ∧ s.code.agree ≤ s.code.n
  | .sieve c => c.fits made | .lots c => c.fits made | .along _ x _ n => (made.lookup x).any (·.2 = .points) ∧ n < 2 ^ 127
def Luck.err (p bits : ℕ) : Luck → ℚ≥0
  | .settle now c => c.deg now / 2 ^ bits
  | .outside O => (O.code.list ^ 2 * O.code.len : ℕ) / 2 ^ bits
  | .fold O .. => (O.code.line + O.code.list + 1 : ℕ) / 2 ^ bits
  | .ready O plan => (O.code.list ^ 2 + plan.need O.code O.code.e) * O.code.len ^ (O.more + 1) / (2 ^ coinBits) ^ (O.more + 1)
  | .halve O _ _ _ t _ => linesMiss O.code t.1 / 2 ^ coinBits + 1 / 2 ^ t.2
  | .cells O _ _ _ t _ => errSpots O.code.n O.code.e t
  | .point _ _ ny nx => slack * (ny + nx : ℕ) / p
  | .late _ now c => c.deg now / 2 ^ 125
  | .prime _ _ _ _ L => errPrime L
  | .third _ now c => slack * c.deg now / (2 ^ 127 - 2 : ℕ)
  | .round _ _ _ c x _ => slack * (c.top + x.top + 1 : ℕ) / (2 ^ 127 - 2 : ℕ)
  | .net _ _ _ tr b i _ => slack * (1 / (b.top + 1 : ℕ) + 1 / 2 ^ (i.top + 1)) ^ (tr.top + 1)
  | .foldOutside O => (O.code.list ^ 2 * O.code.len ^ (foldTop + 1) : ℕ) / (2 ^ coinBits) ^ (foldTop + 1)
  | .foldCells all => (all.map fun s => errSpots s.code.n (s.code.n - s.code.agree) s.t).foldr max 0
  | .sieve c => c.err | .lots c => c.err | .along _ _ _ n => slack * n / p
/-- The new leaves come from labels of their own, and all coins are elements or all are columns. -/
def Luck.watch (p : ℕ) (made : List (ℕ × ℕ × Made)) (l : Luck) : Option ℚ≥0 := (l.new.mapM (made.lookup ·)).bind fun qs =>
  if (qs.map (·.1)).Nodup then ([coinBits, 128].find? (l.fits made ·)).map (l.err p ·) else none
/-- The tosses of a plan, with the coins js after ks. -/
def Root.tosses (O : Root) (ks : List ℕ) (e : ℕ) (js : List ℕ) : Halvings → List Luck
  | [] => [] | t :: rest => let now := js.take t.1.length; .halve O ks e now t rest :: tosses O (ks ++ now) (leftBy e t.1) (js.drop t.1.length) rest

/-! ## Meaning -/

noncomputable section
abbrev E := Ef
namespace Bin
def x : E := .ofB ⟨2⟩
def y : E := Ef.Y
def word (n : ℕ) : E := .ofB (.ofNat n)
def point (i : ℕ) : E := ∑ l ∈ range 32, if i.testBit l then .ofB (HashCore.HashPts.be l) else 0
def level (v : E) : ℕ → E | 0 => v | l + 1 => level v l ^ 2 + level v l
def basis (j : ℕ) (v : E) : E := ∏ l ∈ range 32, if j.testBit l then level v l else 1
def enc (w : ℕ → E) (len : ℕ) (v : E) : E := ∑ c ∈ range len, w c * basis c v
export Lines (line fold)
/-- The element with these bits. -/
def ofBits (n : ℕ → Bool) : E := ∑ h ∈ range (extTop + 1), ∑ i ∈ range 64, y ^ h * x ^ i * if n (64 * h + i) then 1 else 0
def coinE (w : ℕ) (v : Fin w → Bool) : E := ofBits fun k => if h : k < w then v ⟨k, h⟩ else w = coinBits
def near (w f : ℕ → ℕ → E) (rows : ℕ) (C : Code) : Prop := ∃ B : Finset ℕ, #B ≤ C.e ∧ ∀ i < C.n, i ∉ B → ∀ r < rows, f i r = enc (w · r) C.len (point i)
/-- The rows of w fit the answers and agree with f on one set. -/
def member (w f : ℕ → ℕ → E) (ans : ℕ → E) (z : E) (rows : ℕ) (C : Code) : Prop := (∀ r < rows, ans r = enc (w · r) C.len z) ∧ near w f rows C
variable {p : ℕ} [Big p]
def ext (a : List ℕ → ZMod p) (l : List ℕ) : E := ∑ h ∈ range (extTop + 1), y ^ h * word (a (l ++ [h])).val
def store (shape : List ℕ) (a : List ℕ → E) : List ℕ → ZMod p := clip shape fun l => (((a l.dropLast).co (l.getLastD 0)).toNat : ℕ)
/-- The views: an integer's parity, a word, an element's words, a column of 128 bits, the basis at an element; x, y, the basis at the points. -/
def view (σ : Leaves (ZMod p)) : Leaves E := fun i l => let a := σ (i / 8); match i % 8 with
  | 0 => (a l).valMinAbs | 1 => word (a l).val | 2 => ext a l | 3 => ∑ k ∈ range 128, (a (k :: l)).valMinAbs * (y ^ (k / 64) * x ^ (k % 64))
  | 4 => basis (l.headD 0) (ext a l.tail) | 5 => x | 6 => y | _ => basis (l.headD 0) (point (l.getD 1 0))
def leafWords (f : List ℕ → ZMod p) (a j : ℕ) : HashCore.Bf := .ofNat (f [a, j]).val
end Bin
open Bin
section
variable {p : ℕ} [Big p]
def pairOf (a : List ℕ → ZMod p) (l : List ℕ) : Gf := .ofWords (a (l ++ [0])).val (a (l ++ [1])).val
def storeG (shape : List ℕ) (a : List ℕ → Gf) : List ℕ → ZMod p := clip shape fun l => ((a l.dropLast).toNat / 2 ^ (64 * l.getLastD 0) % 2 ^ 64 : ℕ)
/-- G's views: an integer's parity, the element of two words (last index), a bit (first index) of an entry; T. -/
def viewG (σ : Leaves (ZMod p)) : Leaves Gf := fun i l => let a := σ (i / 8); match i % 8 with
  | 0 => (a l).valMinAbs | 2 => pairOf a l | 3 => if (a l.tail).val.testBit (l.headD 0) then 1 else 0 | 5 => Gf.T | _ => 0
/-- The views modulo l: an integer, one of two halves (last index), the logarithm of an element of G; two, the index. -/
def viewL (σ : Leaves (ZMod p)) : Leaves (ZMod ell) := fun i l => let a := σ (i / 8); match i % 8 with
  | 0 => (a l).valMinAbs | 1 => (a (l ++ [0])).valMinAbs + 2 ^ 64 * (a (l ++ [1])).valMinAbs | 3 => (pairOf a l).log | 5 => 2 | 7 => l.headD 0 | _ => 0
end
def coinsAt {F : Type} (τ : Leaves F) : Coins F := fun k i => τ k.2 [i]
def Claim.On {F : Type} [CommRing F] (τ : Leaves F) (now : ℕ) (c : Claim) : Prop := c.Holds τ (coinsAt τ) now
variable {p : ℕ} [Big p] (σ : Leaves (ZMod p))
def Bounds.Hold (given : Bounds) : Prop := ∀ b ∈ given, withinF (σ b.1) b.2.1 b.2.2.1 b.2.2.2
def Over.Holds (o : Over) : Prop := o.given.Hold σ → o.c.On (view σ) o.now
def Claim.Third (log : Bool) (now : ℕ) (c : Claim) : Prop := if log then c.On (viewL σ) now else c.On (viewG σ) now
def Over.Third (log : Bool) (o : Over) : Prop := o.given.Hold σ → o.c.Third σ log o.now
def Claim.Ring (ring : Option Bool) (c : Claim) : Prop := ring.elim (c.Holds σ 0 0) fun log => c.Third σ log 0
/-- A member of the tree's list that fits the answers. -/
def Folded.Has (O : Folded) : (ℕ → HashCore.Bf) → Prop := Fold.member O.code (leafWords (σ O.f)) (ext (σ O.z) [·]) (ext (σ O.ans) [·])
def Shelf.row (s : Shelf) (k n : ℕ) : HashCore.Bf := if n < s.code.len then .ofNat (σ s.g [k, n / 2, n % 2]).val else 0
/-- An odd number under 2 ^ 126; a drawn prime is its own. -/
def oddPart (a : ZMod p) : ℕ := 2 * (a.val % 2 ^ 126 / 2) + 1
def limbed (a : List ℕ → ZMod p) (l : List ℕ) (n : ℕ) : ℤ := ∑ j ∈ range n, (a (l ++ [j])).valMinAbs * 2 ^ (64 * j)
def ints {F : Type} [CommRing F] (half : F) : Leaves F := fun i l => match i % 8 with
  | 1 => oddPart (σ (i / 8) l) | 2 => limbed (σ (i / 8)) l.dropLast.dropLast (l.dropLast.getLastD 0) * half ^ l.getLastD 0 | 5 => 2 | 6 => half | _ => (σ (i / 8) l).valMinAbs
def residues (n : ℕ) : Leaves (ZMod n) := ints σ (n / 2 + 1 : ℕ)
def largePrime (n : ℕ) : Prop := n.Prime ∧ 2 ^ 125 + 2 ≤ n
/-- In the rationals, or modulo the number in leaf q, prime or not. -/
def Claim.Late (q : Option ℕ) (now : ℕ) (c : Claim) : Prop := q.elim (c.On (ints σ (2⁻¹ : ℚ)) now) fun q => c.On (residues σ (oddPart (σ q [0]))) now
def Over.Late (q : Option ℕ) (o : Over) : Prop := o.given.Hold σ → o.c.Late σ q o.now
def Extent.Met (r : Extent) (e : Env) : Prop := let v := sumT (ints σ (2⁻¹ : ℚ)) e r.terms 0; r.lo ≤ v ∧ (v < r.hi ∨ r.shut ∧ v = r.hi)
def listed (outer : List ℕ) : Leaves (ZMod p) := fun i => outer[i]?.elim 0 σ
/-- The rows x meet the rules at place i, beside some inner leaves. -/
def Chart.meets (t : Chart) (strict : Bool) (i : ℕ) (x : List ℕ → ZMod p) : Prop := ∃ τ : Leaves (ZMod p), τ t.T = (x ·.tail) ∧ (∀ j ∉ t.T :: t.inner, τ j = σ j) ∧
  ∀ e, Ok e → (radix t.ps).val e = i → (∀ r ∈ (t.rules strict).plain, sumT τ e r 0 = 0) ∧ ∀ r ∈ (t.rules strict).exact, r.Met τ e
/-- A place has one strict setting, and all settings have the same outs. -/
def Chart.Single (t : Chart) : Prop := ∀ i < volume (tops t.ps), ∀ x x', (t.meets σ true i x → t.meets σ true i x' → ∀ l, In l (tops t.rows) → x l = x' l) ∧
  ∀ s s', (t.meets σ s i x → t.meets σ s' i x' → ∀ o ∈ t.outs, ∀ e, Ok e → (radix t.ps).val e = i →
    sumT (ints (update σ t.T (x ·.tail)) (2⁻¹ : ℚ)) e o 0 = sumT (ints (update σ t.T (x' ·.tail)) 2⁻¹) e o 0)
open Classical in
/-- A strict setting, or else a loose one, or 0. -/
def Chart.best (t : Chart) (i : ℕ) : List ℕ → ZMod p := if h : ∃ x, t.meets σ true i x then h.choose else if h : ∃ x, t.meets σ false i x then h.choose else 0
def Root.words (O : Root) (ks : List ℕ) (i : ℕ) : ℕ → E := fold (ks.map (view σ · [0])) fun r => word (σ O.f [i, r]).val
def Root.spots (O : Root) (j : Fin (O.more + 1)) : E := ext (σ O.z) [j]
def Root.said (O : Root) (ks : List ℕ) (j : Fin (O.more + 1)) : ℕ → E := fold (ks.map (view σ · [0])) fun r => ext (σ O.ans) [2 ^ O.bits * j + r]
/-- The answers, and (true) what the skipped columns add to them. -/
def Root.pair (O : Root) (ks : List ℕ) (j : Fin (O.more + 1) × Bool) : ℕ → E := fold (ks.map (view σ · [0])) fun r =>
  bif j.2 then if O.code.skip = 0 then 0 else ext (σ O.early) [2 ^ O.bits * j.1 + r] else ext (σ O.ans) [2 ^ O.bits * j.1 + r]
def Root.Ready (O : Root) (ks : List ℕ) (e : ℕ) : Halvings → Prop := Lines.ready basis point O.code (O.spots σ) (univ.image (coinE coinBits)) e (O.words σ ks)
def Root.Unfolds (O : Root) (ks : List ℕ) (e e' rows : ℕ) (js : List ℕ) : Prop := Lines.unfolds basis point O.code (O.spots σ) e e' rows (O.words σ ks) (O.pair σ ks) (js.map (view σ · [0]))
/-- A member of the list of the root folded by these coins. -/
def Root.Has (O : Root) (ks : List ℕ) (w : ℕ → ℕ → E) : Prop :=
  Lines.member basis point O.code (O.spots σ) O.code.e (2 ^ (O.bits - ks.length)) (O.words σ ks) (O.said σ ks) w
def binaryF (a : List ℕ → ZMod p) (shape : List ℕ) (w : ℕ) : List ℕ → ZMod p :=
  clip ((w - 1) :: shape) fun l => if (a l.tail).val.testBit (l.headD 0) then 1 else 0
open Classical in
def Ghost.val (g : Ghost) : List ℕ → ZMod p := match g with
  | .sum params body => store g.shape (bodyVal (view σ) (coinsAt (view σ)) params [] body)
  | .value O => store g.shape fun l => if h : ∃ w, O.Has σ [] w then h.choose (l.headD 0) (l.getD 1 0) else 0
  | .bits a shape => binaryF (σ a) shape 64
  | .inverse q x flag => let k := oddPart (σ q [0]); let a := residues σ k (8 * x) []; clip g.shape fun _ => if flag then if a ^ (k - 2) * a = 1 then 1 else 0 else (a ^ (k - 2)).val
  | .below q x shape => binaryF (fun l => if (σ x l).val < 2 ^ 125 then σ x l else σ x l - σ q [0] + 2 ^ 126) shape 126
  | .sumG params body => storeG g.shape (bodyVal (viewG σ) (coinsAt (viewG σ)) params [] body)
  | .exp params body => storeG g.shape fun l => .exp (bodyVal (viewL σ) (coinsAt (viewL σ)) params [] body l)
  | .hot a _ _ => clip g.shape fun l => if σ a l.dropLast = (l.getLastD 0 : ℕ) then 1 else 0
  | .folded O => clip g.shape fun l => if h : ∃ w, O.Has σ w then ((h.choose (2 * l.headD 0 + l.getD 1 0)).toNat : ℕ) else 0
  | .chart t outer => clip g.shape fun l => t.best (listed σ outer) (l.headD 0) l.tail
  | .quotient q body n => clip g.shape fun l => digitOf (⌊sumT (ints σ (2⁻¹ : ℚ)) (fun _ => 0) body 0⌋ / oddPart (σ q [0])) 64 n true (l.headD 0)
  | .carries a _ => clip g.shape fun l => ((∑ i ∈ range (l.headD 0 + 1), (σ a [i]).valMinAbs * 256 ^ i) / 256 ^ (l.headD 0 + 1) : ℤ)
  | .such self shape claims => clip shape (Classical.epsilon fun x => ∀ c ∈ claims, c.Holds (update σ self (clip shape x)) 0 0)
  | .tally _ parts V _ w => clip g.shape fun l => countRows (rowBag σ w l.dropLast parts) (limbRow w (σ V)) (l.getLastD 0)
  | .residue q params body => let τ := residues σ (oddPart (σ q [0])); clip g.shape fun l => (bodyVal τ (coinsAt τ) params [] body l).val
  | .digits params body shift width count signed =>
      clip g.shape fun l => digitOf ⌊bodyVal (ints σ (2⁻¹ : ℚ)) (coinsAt (ints σ 2⁻¹)) params [] body l.dropLast * 2 ^ shift⌋ width count signed (l.getLastD 0)
def Luck.Says : Luck → Prop
  | .settle now c => c.On (view σ) (now + 1) → c.On (view σ) now
  | .outside O => ∀ w w', near w (O.words σ []) (2 ^ O.bits) O.code → near w' (O.words σ []) (2 ^ O.bits) O.code →
      (∀ r < 2 ^ O.bits, enc (w · r) O.code.len (ext (σ O.z) [0]) = enc (w' · r) O.code.len (ext (σ O.z) [0])) → ∀ c < O.code.len, ∀ r < 2 ^ O.bits, w c r = w' c r
  | .fold O ks k => ∀ w', O.Has σ (ks ++ [k]) w' → ∃ w, O.Has σ ks w ∧ ∀ c < O.code.len, ∀ r < 2 ^ (O.bits - (ks.length + 1)), w' c r = line (view σ k [0]) (w c) r
  | .ready O plan => let has := Lines.member basis Bin.point O.code (O.spots σ) O.code.e (2 ^ O.bits) (O.words σ [])
      (∀ ans w w', has ans w → has ans w' → ∀ c < O.code.len, O.code.skip ≤ c → ∀ r < 2 ^ O.bits, w c r = w' c r) ∧ O.Ready σ [] O.code.e plan
  | .halve O ks e js t rest => O.Ready σ ks e (t :: rest) → O.Unfolds σ ks e (leftBy e t.1) (2 ^ rest.bits) js ∧ O.Ready σ (ks ++ js) (leftBy e t.1) rest
  | .cells O ks g M t _ => (∀ q < t, ∀ i < O.code.n, σ M [q, i] = 1 → O.words σ ks i 0 = enc (view σ g [·]) O.code.len (Bin.point i)) →
      near (fun c _ => view σ g [c]) (O.words σ ks) 1 O.code
  | .point D x ny nx => ∑ h ∈ range (ny + 1), ∑ i ∈ range (nx + 1), σ D [h, i] * (σ x [0] ^ h * σ x [1] ^ i) = 0 → ∀ h ≤ ny, ∀ i ≤ nx, σ D [h, i] = 0
  | .late q now c => largePrime (oddPart (σ q [0])) → c.Late σ (some q) (now + 1) → c.Late σ (some q) now
  | .prime q given defs all _ => largePrime (oddPart (σ q [0])) ∧ (given.Hold σ → (∀ d ∈ defs, d.claim.Late σ none 0) → (∀ c ∈ all, c.Late σ (some q) 0) → ∀ c ∈ all, c.Late σ none 0)
  | .third log now c => c.Third σ log (now + 1) → c.Third σ log now
  | .round C B t c x lam => pairOf (σ C) [] + ∑ j ∈ range (c.top + 1), ∑ i ∈ range (x.top + 1), pairOf (σ B) [j, i] *
      Gf.exp (viewL σ (8 * t + 1) [0] * (i + 1) + viewL σ (8 * t + 1) [1] * j + bodyVal (viewL σ) 0 [c, x] [] lam [j, i]) = 0 → pairOf (σ C) [] = 0 ∧ ∀ j ≤ c.top, ∀ i ≤ x.top, pairOf (σ B) [j, i] = 0
  | .net M P rows tr b i all => (∀ x ∈ all, (x.sums M P (rows * b.top) tr b i).Ring σ x.1) → ∀ x ∈ all, Claim.Ring σ x.1 ⟨[], x.2.2⟩
  | .foldOutside O => ∀ w ∈ Fold.lst O.code (leafWords (σ O.f)), ∀ w' ∈ Fold.lst O.code (leafWords (σ O.f)),
      (∀ i < foldTop + 1, Fold.evK O.code.len (Fold.past O.code.skip w) (ext (σ O.z) [i]) = Fold.evK O.code.len (Fold.past O.code.skip w') (ext (σ O.z) [i])) → Fold.past O.code.skip w = Fold.past O.code.skip w'
  | .foldCells all => (∀ s ∈ all, ∀ k, ∀ u ∈ s.trees[k]?, ∀ q < s.t, ∀ a < s.code.n, σ s.M [q, a] = 1 → Fold.Agree s.code.len (leafWords (σ u.1)) (s.row σ k) a) →
      ∀ s ∈ all, ∀ k, ∀ u ∈ s.trees[k]?, s.row σ k ∈ Fold.lst s.code (leafWords (σ u.1))
  | .sieve c => c.Says σ
  | .lots c => c.Says σ
  | .along D x pre n => (∀ l, In l pre → ∑ h ∈ range (n + 1), σ D (h :: l) * σ x [0] ^ h = 0) → ∀ h < n + 1, ∀ l, In l pre → σ D (h :: l) = 0
end
end KL
