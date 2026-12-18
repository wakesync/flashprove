-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BlockApart.lean: the test that all private values of the constraints have places of their own. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.ReadConstraints
namespace KL.Blocks
open KL.Klv KL.Bridge KL.Ends Spec HashCore.F128 _root_.KL.Even
/-- The committed rows hold any raw rows. -/
def rowFaults (T : Papers) (L : Setup) : List String := let n := rawSizes (L.only .guard)
  let laid := [Model.kept "safeguard/word_rows", Model.kept "safeguard/step_rows"].filterMap fun n => (((Says.Further.widened L).safeguard 0).laid.getD 0 []).find? (·.n = n)
  need (∀ B ∈ pairAt T L oneSlot, B.ends.cards = 8 ∧ withinAxes laid (B.ends.rawRules n.1 0 n.2 ++ {}) []) (fun _ => "the rows' axes") ++ ontoBy T.part.door p128 T.pair.bare laid [] 0 []
end KL.Blocks
namespace KL.Eval
open Dsl
/-- Where an item's private values lie, and whose they are. -/
def Shelf.cell (K : Shelf) (place : String → ℕ) (text : Constraints) (name : String) : Constraint → Option ((ℕ × ℕ) × (String ⊕ ℕ))
  | .probe _ => some ((0, place name), .inl name) | .question .. => some ((1, 0), .inl name) | .classifier .. => some ((2, 0), .inl name)
  | .automaton id .. => (K.slot place text id).map fun p => ((3, p), .inr id) | _ => none
/-- No place has two owners, and no private pattern lies in a public table. -/
def apart (spec : Spec) (shown : List ℕ) : Bool := let K := spec.shelf; let place := spec.guards.place spec.vocab
  let all := spec.blocks.zipIdx.flatMap fun (text, i) => text.items.filterMap fun y => (K.cell place text y.1 (K.item ⟨0, 0⟩ (place y.1) y.2)).map (·, i)
  ∀ a ∈ all, (a.1.1.1 = 3 → a.1.1.2 ∉ shown) ∧ ∀ b ∈ all, a.1.1 = b.1.1 → a = b
/-- **The test** for a key. -/
def roomFaults (T : Klv.Papers) (L : Bridge.Setup) (text : String) (spec : Spec) : List String :=
  Even.need (apart spec (Says.Further.ofText T L text "").steps.shown) (fun _ => "two items share private values") ++ Blocks.rowFaults T L
end KL.Eval
