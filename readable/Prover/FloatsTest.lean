-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover in the test of advice sends the coefficients of S. -/
import Floats.CloseTwins
import Floats.TestMath
import Modular.HonestLogic
import Modular.Twins.Table
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset
abbrev Entry4 := ℕ × ℕ × ℕ × ℕ
variable [Setting] in
def _root_.Readable.Page.V.entries (x : Page.V) : Finset Entry4 := range cardCount ×ˢ range x.table.J1 ×ˢ range 1024 ×ˢ range 32
variable [Setting] in
/-- S for the weights w and the first forms a. -/
def _root_.Readable.Page.V.poly (x : Page.V) (w : List LeafV) (a : Entry4 → ℕ) : Polynomial ℕ :=
  testSum x.entries (fun e => (w[0]! [e.1, e.2.1]).val) (fun e => (w[1]! [e.2.2.1]).val) (fun e => (w[2]! [e.2.2.2]).val) a
variable [Setting] in
def _root_.Readable.Page.V.first (x : Page.V) (e : Entry4) : ℕ := let y := x.res e.1 e.2.1 e.2.2.1 e.2.2.2; y.1 + y.2
namespace Mod
inherit_typeM Run Section Page
variable [Setting] {ω : World}
@[denM] theorem den_testHint {a : Page × List Leaf} {b} : den ω a b → den ω (hint "advice test" a)
    (V.think (·.say fun _ l => (b.1.poly (b.2.map (·.held)) b.1.first).coeff l[0]!)) := fun _ => den_think
end Readable.Direct.Mod
