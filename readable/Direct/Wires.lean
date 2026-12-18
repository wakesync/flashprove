-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Wires, gates, and what a circuit's file must do. -/
import Protocol.Transcript
import KL.Bridge
namespace Readable
open Finset
open KL in
def datumOf (files : ℕ → ByteArray) (layout : Bool → Array ℕ) : Main.Given → Bridge.Datum
  | .dense l => .dense l | .pick l => .pick l | .first _ => .pick (layout false) | .depth _ => .pick (layout true)
  | .digit file low width => .digit (files file) low width
variable {R : Type} [CommRing R]
namespace Circuit
variable (x : Circuit) (address : ℕ → ℕ) (input wire : ℕ → R)
def gates : ℕ := 16 * x.sixteens + 2 * x.twos + x.ones
def wires : ℕ := x.sixteens + x.twos + x.ones + x.fed
def addressIn (file : ByteArray) (i : ℕ) : ℕ := KL.Sorting.nat file i % (x.cells * x.cards)
/-- The wire that gate i of a card reads on side s. -/
def read (card s i : ℕ) : R := wire (address (2 * x.gates * card + (x.gates * s + i)))
def gate (card i : ℕ) : R := x.read address wire card 0 i * x.read address wire card 1 i
/-- What wire j of a card should be. -/
def rule (card j : ℕ) : R :=
  if j < x.sixteens then ∑ f ∈ range 16, x.gate address wire card (16 * j + f)
  else if j < x.sixteens + x.twos then ∑ f ∈ range 2, x.gate address wire card (16 * x.sixteens + 2 * (j - x.sixteens) + f)
  else if j < x.sixteens + x.twos + x.ones then
    x.gate address wire card (16 * x.sixteens + 2 * x.twos + (j - (x.sixteens + x.twos)))
  else input (x.cards * (j - (x.sixteens + x.twos + x.ones)) + card)
def Meets : Prop := ∀ card < x.cards, ∀ j < x.wires, wire (x.cells * card + j) = x.rule address input wire card j
/-- The wires by address, from the committed ones on (card, j). -/
def byAddress (W : List ℕ → R) (a : ℕ) : R := if a % x.cells < x.wires then W [a / x.cells, a % x.cells] else 0
/-- **What the circuit's file must do**: every solution has the outputs, and there is one with 0 where no wire is. -/
structure Law (outputs : List ℕ → R) : Prop where
  computes : ∀ wire, x.Meets address input wire → ∀ card < x.cards, ∀ i < x.handed, wire (x.cells * card + i) = outputs [card, i]
  solved : ∃ W, x.Meets address input (x.byAddress W)
end Circuit
end Readable
