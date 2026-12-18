-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Expressions: sums of products of array entries and coins, over ranges of indices. -/
import Protocol.ForProofs.Lists
namespace Readable
open KL

/-- An index: a number plus multiples of summation variables. -/
abbrev Ix := Aff
instance (n : ℕ) : OfNat Ix n := ⟨num n⟩
instance : Coe ℕ Ix := ⟨num⟩
instance : Add Ix := ⟨Aff.add⟩
instance : HMul ℕ Ix Ix := ⟨Aff.scale⟩
instance : Inhabited Ix := ⟨0⟩
/-- The number whose digits are these indices, each with its base, the last lowest. -/
def digits (ds : List (Ix × ℕ)) : Ix := ds.foldl (fun high d => d.2 * high + d.1) 0
/-- Rounded up. -/
def log2 (n : ℕ) : ℕ := Nat.clog 2 n
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b
def roundUp (a b : ℕ) : ℕ := ceilDiv a b * b
/-- 2 ^ 128 - 9 x 2 ^ 32 + 1 -/
def prime : ℕ := 340282366920938463463374607393113505793

/-- A sum of terms. The state numbers the summation variables, so that no two clash. -/
def Ex := StateM ℕ (List KL.Term)
namespace Ex
def factor (h : Head) (args : List Ix) : Ex := pure [one (h, args)]
def number (c : ℤ) : Ex := pure (if c = 0 then [] else [⟨c, [], []⟩])
instance (n : ℕ) : OfNat Ex n := ⟨number n⟩
instance : Coe ℤ Ex := ⟨number⟩
instance : Inhabited Ex := ⟨0⟩
instance : Add Ex := ⟨fun a b => show StateM .. from do pure ((← a) ++ (← b))⟩
instance : Mul Ex := ⟨fun a b => show StateM .. from do let x ← a; let y ← b; pure (x.flatMap fun s => y.map s.inside)⟩
instance : Neg Ex := ⟨fun a => show StateM .. from do pure ((← a).map Term.neg)⟩
instance : Sub Ex := ⟨fun a b => a + -b⟩
/-- The sum over i < n. -/
def upTo (n : ℕ) (f : Ix → Ex) : Ex := if n = 0 then 0 else if n = 1 then f 0 else show StateM .. from do
  let v : Var := ⟨n - 1, ← modifyGet fun k => (k, k + 1)⟩
  pure ((← f (var v)).map fun t => { t with bound := v :: t.bound })
/-- The sum over all indices of a shape. -/
def overAll : List ℕ → (List Ix → Ex) → Ex
  | [], f => f []
  | n :: ns, f => upTo n fun i => overAll ns fun is => f (i :: is)
end Ex
def total (xs : List Ex) : Ex := show StateM .. from do pure (← xs.mapM id).flatten
def product (xs : List Ex) : Ex := xs.foldr (· * ·) 1
/-- 1 if a = b, else 0. -/
def same (a b : Ix) : Ex := .factor (.tie 0) [a, b]
def sameAll (as bs : List Ix) : Ex := if as.length = bs.length then product (as.zipWith same bs) else 0

/-- An array: its sizes and its entries. -/
structure Arr where
  shape : List ℕ
  entry : List Ix → Ex
deriving Inhabited
instance : CoeFun Arr fun _ => List Ix → Ex := ⟨Arr.entry⟩
def Arr.size (a : Arr) : ℕ := a.shape.prod

/-- sum i < n, j < m; e -/
syntax "sum " sepBy1(ident " < " term:65, ", ") "; " term : term
macro_rules
  | `(sum $i:ident < $n; $e) => `(Ex.upTo $n fun $i => $e)
  | `(sum $i:ident < $n, $[$is:ident < $ns],*; $e) => `(Ex.upTo $n fun $i => sum $[$is:ident < $ns],*; $e)
def onFirst {ι α : Type} [OfNat α 0] (f : ι → List ι → α) : List ι → α | i :: l => f i l | [] => 0
def onNone {ι α : Type} [OfNat α 0] (e : α) : List ι → α | [] => e | _ => 0
/-- arr i < n, j < m; e is the array with the entry e at (i, j). Another number of indices gives 0. -/
syntax "arr " sepBy(ident " < " term:65, ", ") "; " term : term
macro_rules
  | `(arr $[$is:ident < $ns],*; $e) => do
    `(Arr.mk [$ns,*] $(← is.foldrM (fun i x => `(onFirst fun ($i : Ix) => $x)) (← `(onNone ($e : Ex)))))

/-- The array with its last axis filled up with zeros to the length n. -/
def Arr.padded (a : Arr) (n : ℕ) : Arr := if a.shape.getLast? = some n then a else
  ⟨a.shape.dropLast ++ [n], fun is => sum i < a.shape.getLast!; same is.getLast! i * a (is.dropLast ++ [i])⟩

/-- An array that the verifier holds under a number. -/
structure Leaf where
  id : ℕ
  shape : List ℕ
deriving Inhabited
instance : Coe Leaf Arr := ⟨fun x => ⟨x.shape, .factor (.leaf x.id)⟩⟩
instance : CoeFun Leaf fun _ => List Ix → Ex := ⟨fun x => .factor (.leaf x.id)⟩
/-- An entry to the power e. -/
def Leaf.power (x : Leaf) (e : Ix) (args : List Ix) : Ex := .factor (.power x.id) (e :: args)
/-- A stand-in for 2 ^ -e, which definitions over the prime replace (overPrime). -/
def halfPower (e : Ix) : Ex := (Leaf.mk (2 ^ 40 + 6) []).power e []
/-- a / b modulo the prime. -/
def fraction (a b : ℤ) : ℤ := let q : ℚ := a / b; q.num * (Nat.gcdA (q.den % prime) prime % prime)
/-- A dyadic number has a meaning modulo any odd prime. -/
def Ex.rational (c : ℚ) : Ex :=
  if c.den = 1 then number c.num else if c.den.isPowerOfTwo then number c.num * halfPower c.den.log2
  else number (fraction c.num c.den)
/-- Lean's default coin, which no toss draws. It counts as a half, so that proofs have a value for it. -/
def noCoin : KL.Name := (0, 2 ^ 64 + 6)
/-- e, if the factor stands for 2 ^ -e. -/
def halves : Factor → Option ℕ
  | (.power i, e :: _) => if i = 2 ^ 40 + 6 then e.c else none
  | (.pow k e, _) => if k = noCoin then e else none
  | (.vec k, _) | (.bit k _, _) => if k = noCoin then some 1 else none
  | _ => none
def overPrime (t : KL.Term) : KL.Term := let all := t.fs.filterMap halves
  if all.isEmpty then t else { t with fs := t.fs.filter (halves · = none), coef := fraction t.coef (2 ^ all.sum) }
/-- The number of a model's words (Protocol/Hiding). Masks read them in the reading 7, which is 0 without a class. -/
def wordsNumber : ℕ := 2 ^ 24 + 8
def unmasked (inClass : Bool) (ts : List KL.Term) : List KL.Term := let mask (i : ℕ) := decide (2 ^ 40 ≤ i ∧ i % 8 = 7)
  if inClass then ts.map (·.reid fun i => if mask i then wordsNumber else i) else ts.filter fun t => !(ids [t]).any mask

/-- A vector of coins. -/
structure Coin where
  name : KL.Name
  size : ℕ := 1
instance : Inhabited Coin := ⟨noCoin, 0⟩
/-- The first coin, to the power e. -/
def Coin.pow (k : Coin) (e : ℕ := 1) : Ex := .factor (.pow k.name e) []
instance : Coe Coin Ex := ⟨(·.pow)⟩
def Coin.entry (k : Coin) (i : Ix) : Ex := if k.size = 1 ∨ i = 0 then k.pow else .factor (.vec k.name) [i]
instance : CoeFun Coin fun _ => Ix → Ex := ⟨Coin.entry⟩
/-- The coins as an array, the last index lowest. -/
def Coin.shaped (k : Coin) (shape : List ℕ) : Arr := ⟨shape, fun is => k (digits (is.zip shape))⟩
/-- eq(r, i): the product over b of r_b or 1 - r_b, as bit b of i is 1 or 0. -/
def eqAt (r : List Coin) (i : Ix) : Ex := product (r.mapIdx fun b k => .factor (.bit k.name b) [i])
def productOf (r : List Coin) : Ex := product (r.map (·.pow))
end Readable
