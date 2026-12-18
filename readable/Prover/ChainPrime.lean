-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 1 and 2 of the run. -/
import Chain.MoveLate
import Chain.Cells
import Chain.CarryTwins
import Modular.Exact
noncomputable section
namespace Readable.Chain
open Direct Finset Model
structure Folds.V [Setting] where (all : List (Dy.Tensor.V × Fold.V)) (lows : Tabs Direct.F → Values)
instance [Setting] : Sem Folds Folds.V := ⟨fun ω a b => den ω a.all b.all, Sem.mono⟩
variable [M : Far]
def weightBy (low : Pair → ℕ → ℕ) (x : Pair) (k : ℕ) : ℕ :=
  ∑ j ∈ range (curves[k]!).length, (curves[k]!)[j]! * low x ((curves.take k).flatten.length + j)
end Chain
namespace Direct.Mod
open Readable.Chain Finset Model
variable [Setting] {ω : World}
local notation "c" => Setting.parameters.cards
instance : Sem Folds Folds.V := .of _
section
variable [M : Far] (y : Folds.V) (θ : Tabs F)
def weightIn (card seat layer row key k : ℕ) : F := weightBy (lowOf (y.lows (onlyBits θ))) ⟨layer, c * seat + card, row, key⟩ k
/-- W. -/
def keyed (z : Dy.Tensor.V × Fold.V) (card seat key : ℕ) : F := LeafV.of z.2.c0 [0] + keysAt (z.1.toM.val θ) key (c * seat + card)
/-- What curve k weighs. -/
def weighed (k card seat layer key : ℕ) : F :=
  y.all[layer]?.elim 0 fun z => if k = 0 then keyed θ z card seat key else LeafV.of z.2.c0 [1]
def onRowsOf (layer : ℕ) : Operands :=
  fun _ θ l => y.all[layer]?.elim 0 fun z => ∑ card ∈ range c, ∑ seat ∈ range seats, ∑ band ∈ range bands,
  LeafV.of z.2.a [bands * (c * seat + card) + band] * ∑ k ∈ range curves.length, ∑ key ∈ range (volume tokens),
    weightIn y θ card seat layer (g * band + l[0]!) key k * weighed y θ k card seat layer key
def foldByKey (onBand : Values) (onM : ℕ → F) (k card seat layer key : ℕ) : F :=
  ∑ band ∈ range bands, onBand [card, seat, layer, band] * ∑ m ∈ range g, onM m * weightIn y θ card seat layer (g * band + m) key k
def byKeysOf (onBand : Values) (onM : ℕ → F) (k : ℕ) : Operands :=
  fun i θ l => if i = 0 then foldByKey y θ onBand onM k l[0]! l[1]! l[2]! l[3]!
  else if k = 0 then weighed y θ 0 l[0]! l[1]! l[2]! l[3]! else weighed y θ 1 0 0 l[0]! 0
@[denM] theorem den_byRows {a : Folds} {b} : den ω a b → den ω (hint "by rows" a) (V.operands (onRowsOf b)) := fun _ => den_hint
@[denM] theorem den_byKeys {a : Folds × Leaf × Reduced} {b} : den ω a b →
    den ω (hint "by keys" a) (V.operands (byKeysOf b.1 b.2.1 (Reduced.eq.V b.2.2 0))) := fun _ => den_hint
end
variable [M : Far] (T : Chain.Tiling) (lows : Tabs Direct.F → Direct.Values) (limbs : Direct.Values) (onKey : Values)
/-- From bands to cells. -/
def byBands (onBlock : Values) (_ : ℕ) : Operands := fun _ θ l => ∑ b ∈ range bands, ∑ j ∈ range g,
  onBlock [b] * onKey [j] * byPieces (lowOf (lows (onlyBits θ))) limbs l[0]! l[1]! l[2]! (g * b + j)
def byCells (onUnit : ℕ → F) (n : ℕ) : Operands :=
  fun _ θ l => ∑ unit ∈ range units, ∑ j ∈ range g, ∑ k ∈ range 3, onUnit unit * onKey [j] *
  2 ^ (42 * k) * uOfCell T (lowOf (lows (onlyBits θ))) limbs l[0]! unit k (T.lots[n]!.first + l[1]!) (g * l[2]! + j)
@[denM] theorem den_byBands {a : Unseen × Leaf × Arr × Arr} {b} : den ω a b →
    den ω (hint "by bands" a) (V.operands (byBands b.1 b.2.1.raw b.2.2.1 b.2.2.2)) := fun _ => den_hint
@[denM] theorem den_byCells {a : Chain.Tiling × Unseen × Leaf × Arr × Reduced} {b} : den ω a b → den ω (hint "by tiles" a)
    (V.operands (byCells b.1 b.2.1 b.2.2.1.raw b.2.2.2.1 (Reduced.eq.V b.2.2.2.2 1))) := fun _ => den_hint
@[denM] theorem den_cells {a : Chain.Tiling × Unseen × Leaf} {b} : den ω a b →
    den ω (unseen "cells" a) (uOfLots b.1 b.2.2.raw b.2.1) := fun _ => trivial
end Readable.Direct.Mod
