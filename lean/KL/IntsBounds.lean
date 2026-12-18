-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IntsBounds.lean: the one-time rules on a frame's bounds (frame.py, state_norm, state_curve and reach). -/
import KL.IntsRules
import KL.SpecPass
namespace KL.Ints
open Spec
open Nemotron (each)
@[simps] def sideAxis : Var := ⟨1, 60⟩
@[simps] def cellAxis : Var := ⟨18, 61⟩
@[simps] def endAxis : Var := ⟨1, 62⟩
@[simps] def pB : Var := ⟨1, 63⟩
@[simps] def cB : Var := ⟨63, 64⟩
@[simps] def pI : Var := ⟨1, 65⟩
@[simps] def cI : Var := ⟨63, 66⟩
@[simps] def anyCard : Var := ⟨7, 0⟩
def boundData : Data := [(⟨.data, 0, "curve/ends"⟩, [1, 18, 1, 42], fun l => if l.getD 3 0 = 0 then 1 else cellEnd (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0 - 1)),
  (⟨.data, 0, "head/eye"⟩, [1, 63, 1, 63], fun l => if l.getD 0 0 = l.getD 2 0 ∧ l.getD 1 0 = l.getD 3 0 then 1 else 0)]
/-- a is at most b, by no more than so many bits. A single number's limbs lie on every card, unless the cards can share them. -/
def atMost (key : String) (axes : List Var) (a b : Ex) (bits : ℕ) : Room := let n := (bits + 6) / 7; ⟨key, if axes = [] ∧ n % 8 ≠ 0 then [anyCard] else axes, n, b - a⟩
variable (i : ℕ)
def Norm.rooms (N : Norm) (length : Ex) : List Room := let eps := wordOf i ("words/" ++ N.name ++ "_eps"); let L := wordOf i "words/longest"
  atMost (N.name ++ "/least") [] (.num ((N.target / 2 ^ N.m) ^ 2)) eps 93 :: if N.name = "outer" then
    [atMost "outer/root" [] L (.num (2 ^ N.root - 1)) N.root, atMost "outer/spill" [] (wordOf i "words/gain" * L + 1) (.num ((2 ^ N.spill - 1) * 2 ^ 32)) (N.spill + 32),
     atMost "outer/longest" [] (length * length + eps + 1) (L * L) (2 * N.root)]
  else [atMost (N.name ++ "/longest") [] (length * length + eps + 1) (.num ((2 ^ N.root - 1) ^ 2)) (2 * N.root)]
section
variable (half : String) (g : Var)
def onGroup (key : String) : Ex := weight i ("words/" ++ half ++ key) (each [g])
def coefAt (f : ℕ) : Ex := weight i ("words/" ++ half ++ "silu") [.on [g], .num f, .on [planeAxis]]
def lowCoef (f : ℕ) : Ex := .upTo 27 (fun k => is planeAxis (k + 1)) * coefAt i half g f
def curveEnds : Ex := let form f := Ex.sum planeAxis (datum "curve/ends" [sideAxis, cellAxis, endAxis, planeAxis] * coefAt i half g f)
  form 0 * form 1 + form 2 + (is sideAxis 0 - is sideAxis 1) * is cellAxis 18 * is endAxis 1 * (form 1 + onGroup i half g "half_silu") * onGroup i half g "farthest"
def curveZeros : List Ex := [lowCoef i half g 1, lowCoef i half g 2 - onGroup i half g "half_silu" * lowCoef i half g 0, onGroup i half g "gates" * (1 + onGroup i half g "times") - 96]
def curveRooms : List Room := let w := onGroup i half g; let ends := [g, sideAxis, cellAxis, endAxis]
  [atMost (half ++ "curve/up") [g, planeAxis] 0 (lowCoef i half g 0) 24, atMost (half ++ "curve/grain") [g, planeAxis] (lowCoef i half g 0 * w "grain") (.upTo 27 fun k => pow2 k * is planeAxis (k + 1)) 27,
   atMost (half ++ "curve/far") [g] (w "gates" * 7900000 - 2785280 + 1) ((w "farthest" + 1) * w "grain") 28, atMost (half ++ "curve/over") ends (curveEnds i half g) (w "curve") 25,
   atMost (half ++ "curve/under") ends (0 - curveEnds i half g) (w "curve") 25, atMost (half ++ "curve/size") [g] (w "curve" * 7900000 + 1) (pow2 45) 45]
def curveRanges : List Range := [("gates", 7), ("grain", 22), ("farthest", 27), ("curve", 24)].map (fun q => ⟨"words/" ++ half ++ q.1, [g], 0, 2 ^ q.2 - 1, if q.2 ≤ 16 then 0 else 4⟩) ++
  [⟨"words/" ++ half ++ "half_silu", [g], -2 ^ 21, 2 ^ 21 - 1, 4⟩]
end
/-- Heads hs, whose rows are (p, c). -/
structure Heads where
  key : String
  hs : List Var
  (p c channel : Var)
  first : Bool
  often : ℕ
  /-- A number on the head's squares. -/
  times : Ex := 1
namespace Heads
variable (Q : Heads)
def reach : Ex := weight i ("words/" ++ Q.key ++ "_reach") (each Q.hs)
def root (p c p' c' : Var) : Ex := .upTo 6 (fun k => .num (128 ^ k) * held i (Q.key ++ "/root") (.num k :: each (Q.hs ++ [p, c, p', c']))) - pow2 40
def rest : Ex := let y p c := held i (Q.key ++ "/ints_gauge") (each (Q.hs ++ [p, c, gaugeAxis 3, Q.channel])); let s c := weight i ("words/" ++ Q.key) (each (Q.hs ++ [c]))
  let f p c := weight i ("first_" ++ Q.key) (each (Q.hs ++ [p, c])); let r := Q.reach i
  (r * r - 2048 * r) * datum "head/eye" [Q.p, Q.c, pB, cB] - s Q.c * s cB * Q.times * (.num Q.often * (y Q.p Q.c * y pB cB).sums [gaugeAxis 3, Q.channel] + if Q.first then f Q.p Q.c * f pB cB else 0) -
    (Q.root i Q.p Q.c pI cI * Q.root i pB cB pI cI).sums [pI, cI]
def rooms : List Room := let on := Q.hs ++ [Q.p, Q.c, pB, cB]; [atMost (Q.key ++ "/over") on (Q.rest i) (16 * Q.reach i) 45, atMost (Q.key ++ "/under") on (0 - Q.rest i) (16 * Q.reach i) 45]
def limbs : Nm × List Ix × ℤ × ℤ := (⟨.cell, i, Q.key ++ "/root"⟩, each (Nemotron.Axis.limb 6 :: (Q.hs ++ [Q.p, Q.c, pB, cB])), 0, 127)
end Heads
end KL.Ints
