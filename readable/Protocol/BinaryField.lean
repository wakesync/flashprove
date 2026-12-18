-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The field E = GF(2 ^ 128) = GF(2 ^ 64)[y]: expressions, arrays and coins as over the prime, with sums in E. -/
import Protocol.Transcript
namespace Readable
open KL

def ExE := Ex
instance : OfNat ExE 0 := ⟨(0 : Ex)⟩
instance : Add ExE := inferInstanceAs (Add Ex)
instance : Mul ExE := inferInstanceAs (Mul Ex)
instance : Neg ExE := inferInstanceAs (Neg Ex)
instance : Sub ExE := inferInstanceAs (Sub Ex)
def ExE.upTo (n : ℕ) (f : Ix → ExE) : ExE := Ex.upTo n f
def totalE (xs : List ExE) : ExE := total xs
def productE (xs : List ExE) : ExE := product xs
def sameE (a b : Ix) : ExE := same a b
structure ArrE where
  shape : List ℕ
  entry : List Ix → ExE
syntax "sumE " sepBy1(ident " < " term:65, ", ") "; " term : term
macro_rules
  | `(sumE $i:ident < $n; $e) => `(ExE.upTo $n fun $i => $e)
  | `(sumE $i:ident < $n, $[$is:ident < $ns],*; $e) => `(ExE.upTo $n fun $i => sumE $[$is:ident < $ns],*; $e)
syntax "arrE " sepBy(ident " < " term:65, ", ") "; " term : term
macro_rules
  | `(arrE $[$is:ident < $ns],*; $e) => do `(ArrE.mk [$ns,*] $(← is.foldrM (fun i x => `(onFirst fun $i => $x)) (← `(onNone $e))))

/-- An array of the verifier, read in E. Reading k of array i has the number 8 i + k; 5 to 7 read no array (KL.Bin.view). -/
structure LeafE where
  id : ℕ
def LeafE.entry (x : LeafE) (is : List Ix) : ExE := Ex.factor (.leaf x.id) is
instance : CoeFun LeafE fun _ => List Ix → ExE := ⟨LeafE.entry⟩
def LeafE.power (x : LeafE) (e : Ix) : ExE := Ex.factor (.power x.id) [e]
def Leaf.asParities (x : Leaf) : LeafE := ⟨8 * x.id⟩
def Leaf.asWords (x : Leaf) : LeafE := ⟨8 * x.id + 1⟩
/-- Two words (last index) are an element, and so are 128 bits (first index). -/
def Leaf.asElements (x : Leaf) : LeafE := ⟨8 * x.id + 2⟩
def Leaf.asColumns (x : Leaf) : LeafE := ⟨8 * x.id + 3⟩
/-- Basis polynomial number j of the code at the element s of x, and at a position. -/
def Leaf.basisAt (x : Leaf) (j s : Ix) : ExE := LeafE.mk (8 * x.id + 4) [j, s]
def basisAt (j position : Ix) : ExE := LeafE.mk 7 [j, position]
def yPower (h : Ix) : ExE := (LeafE.mk 6).power h

/-- A definition over E. The result is the array of the elements' words. -/
def defineWords (name : String) (a : ArrE) : W Leaf :=
  return ⟨← remember 1 name ⟨a.shape, a.entry⟩ fun id vs ts => .ghost id (.sum vs ts), a.shape ++ [2]⟩
def defineE (name : String) (a : ArrE) : W LeafE := return (← defineWords name a).asElements
def sendE (name : String) (n : ℕ) (cover := Cover.masked) : P LeafE := return (← send name [n, 2] true cover).asElements
/-- The 128 bits (last index) of each element, as numbers mod p. -/
def bitsE (words : Leaf) : W Leaf := do
  let bits ← bitsOf "bits" words
  define "bits" ⟨words.shape.dropLast ++ [128], fun is =>
    sum h < 2, i < 64; same is.getLast! (64 * h + i) * bits (i :: is.dropLast ++ [h])⟩

structure CoinE where
  name : KL.Name
def CoinE.pow (k : CoinE) (e : ℕ := 1) : ExE := Coin.pow ⟨k.name, 1⟩ e
instance : Coe CoinE ExE := ⟨(·.pow)⟩
def eqAtE (r : List CoinE) (i : Ix) : ExE := eqAt (r.map (⟨·.name, 1⟩)) i
def productOfE (r : List CoinE) : ExE := productE (r.map (·.pow))
def eqE (r : List CoinE) : W LeafE := defineE "eq" (arrE i < 2 ^ r.length; eqAtE r i)
/-- The elements x that were made of the strings k, as coins: the first, and all. -/
def Coin.firstE (k : Coin) (x : Leaf) : CoinE := ⟨k.name.1, x.asElements.id⟩
def Coin.entryE (k : Coin) (x : Leaf) (i : Ix) : ExE := Coin.entry ⟨(k.firstE x).name, 0⟩ i
/-- A coin has 127 random bits under a 1, so it isn't 0 and lies outside GF(2 ^ 64). -/
def riskE (degree := 1) : ℚ≥0 := degree / 2 ^ 127
def drawE (name : String) (n : ℕ) (risk : ℚ≥0) (use := Use.own) : P Leaf := do made name (← strings n use risk) (.ext n)
/-- Coins off the last toss. -/
def coinE (risk : ℚ≥0) : P CoinE := do let k ← strings 1 .own risk; return k.firstE (← made "coin" k (.ext 1))
def coinsE (name : String) (n : ℕ) : P (Ix → ExE) := do let k ← strings n .own riskE; return k.entryE (← made name k (.ext n))
end Readable
