-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms that a power constraint leaves. -/
import Third.Deck
import Chain.NetTwins
import Chain.Pieces
noncomputable section
namespace Readable.Direct
open KL hiding Lot
open Finset Readable.Chain
instance [Setting] : Sem Chain.Valued (Tabs F → Chain.Spot → Gf) := ⟨fun _ _ _ => True, fun _ => id⟩
namespace Thd
instance [Setting] : Sem Chain.Valued (Load (Readable.Chain.Spot → Gf)) := .of _
inherit_typeT Chain.Sums
inheritT Chain.Sums.table Chain.Sums.ks Chain.Sums.bits
twin_structureT OnBits
twinT OnPages.entry
open Thd.Chain
variable [Setting] [M : Far]
@[denT] theorem den_row {ω} : den ω Chain.Sums.row Chain.Sums.row.V := Chain.Sums.row.den
abbrev OnValues.V := List ArrV × LeafV
/-- The sum over a lot's (card, unit, page), under weights. -/
def onPages (w : List ArrV) (pages : ℕ) (f : (card unit page : ℕ) → F) : F :=
  ∑ card ∈ range M.cards, ∑ unit ∈ range units, ∑ page ∈ range pages, OnPages.entry.V w [card, unit, page] * f card unit page
def Chain.OnBits.V.byBit (x : OnBits.V) (θ : Tabs Direct.F) (k b : ℕ) : F := onPages x.onPage x.lot.pages fun card unit page =>
  ∑ item ∈ range 160, eqAtV x.point item * bitInG (x.sums.sieve.bit θ x.lot card unit k page item b)
def Chain.OnBits.V.worth (x : OnBits.V) : Load := fun θ => ∑ k ∈ range x.sums.ks, ∑ b ∈ range 128, x.onBit [k, b] * x.byBit θ k b
def OnValues.V.worth (y : OnValues.V) (lot : Lot) (W : Readable.Chain.Spot → Gf) : F := ∑ p ∈ range page, y.2 [p] * onPages y.1 lot.pages (lot.of W · · · p)
def Ruled (S : Chain.Sums.V) (lot : Lot) (y : OnBits.V × OnValues.V) : Prop :=
  y.1.sums = S ∧ y.1.lot = lot ∧ y.1.onBit.shape = [S.ks, 128] ∧ y.2.1.map Arr.size.V = [M.cards, units, lot.pages]
def onBits (l : List OnBits.V) : Load := fun θ => (l.map (·.worth θ)).sum
def onValues (l : List (OnBits.V × OnValues.V)) (W : Readable.Chain.Spot → Gf) : F := (l.map fun y => y.2.worth y.1.lot W).sum
def logsOf (bases : Option LeafV) (k : ℕ) : ZMod ell := bases.elim (2 ^ (64 * k)) (halvesOf ·.raw [k])
end Readable.Direct.Thd
