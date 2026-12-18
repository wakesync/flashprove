-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridSite.lean: the rows that a block reads and writes, and the kinds of weights (functions/menu: hybrid.py, ranges.py). After SuperSite. -/
import KL.HybridF
import KL.SuperSite
namespace KL.Super.Hybrid
open Spec Super.Axis Finset
open Nemotron (Layer prescribed each tok weights)
export Spec (triangle inRow later foreign tileData tileAt tileRow tileColumn)
export Nemotron.Axis (tile)
/-- Further bits of a position in long slots. -/
def more (B : Batch) : ℕ := if B.spans ≤ 32 then 0 else if B.spans ≤ 128 then 2 else 3
theorem more_is {B : Batch} : more B = 0 ∧ B.spans ≤ 32 ∨ more B = 2 ∧ 32 < B.spans ∧ B.spans ≤ 128 ∨ more B = 3 ∧ 128 < B.spans := by unfold more; split_ifs <;> omega
/-- A cut's own tables, its grain times the number of entries, and the code and x that it pins. -/
structure Site where
  (layer : ℕ) (scope : String) (C : Cut) (X : Box) (axis : Var) (grain : Ex) (code out : Nm)
namespace Site
variable (S : Site) (B : Batch)
def name (key : String) : Nm := ⟨.cell, S.layer, S.scope ++ key⟩
def words (key : String) : Cell := ⟨S.name key, tok B []⟩
def value : Cell := ⟨S.code, tok B [S.axis]⟩
def left : Cell := ⟨S.name "rest", tok B [S.axis]⟩
def x : Ex := .leaf S.out (tok B [S.axis])
def sums : Ex := .leaf (S.name "sums") (tok B [S.axis])
def marker : Ex := (S.words B "root").plane S.C.cap
def step : Ex := (S.words B "root").number 0 (S.C.cap + 1)
def rest : Tab := let t := S.left B; let f := S.C.shift
  prescribed t (f + S.X.held + S.X.excess) 0 [boxRule t f S.X.held S.X.excess, t.number f S.X.held - (S.value B).number S.X.low S.X.held,
    .num (2 ^ f) * S.x B + (t.number 0 f + .num (2 ^ f * 2 ^ S.X.low) * taken t f S.X.held S.X.excess) - (S.sums B * (S.words B "factor").number 0 (S.C.top + 1) + .num (2 ^ f / 2))]
def root (squares : Ex) : Rules := let C := S.C; let t := S.words B "root"; let f := C.cap + 1 + C.top
  padded t (f + C.room + C.room) [S.grain * (C.full t * C.full t) - 1 - t.number f C.room - squares,
    t.number f C.room + t.number (f + C.room) C.room + 1 - S.grain * (2 * C.full t - 1), Nemotron.ones t (C.cap + 1) C.top * (.num (C.cap + 1) - Nemotron.ones t 0 (C.cap + 1))]
def others (a ε : Ex) : Rules := .all [S.root B (.sum S.axis (S.sums B * S.sums B) + ε), S.C.factor (S.words B "factor") (S.words B "root"), { zero := [S.sums B - a] }]
/-- The cut of the row a. -/
def rules (a ε : Ex) : Rules := .all [(S.rest B).own, S.others B a ε]
end Site
/-- The features of a code, along v. -/
def forms (K : Code) (t : Cell) (v : Var) : Ex := .upTo K.forms.length fun i => .tie (var v) (num i) * (.num (K.form i).1 + t.form K.first (K.form i).2)
variable [Shape]
/-- A row of the stream, as a block reads it. -/
structure Source where
  (layer : ℕ) (scope : String) (step : Ex)
def Source.name (S : Source) (key : String) : Nm := ⟨.cell, S.layer, S.scope ++ key⟩
def Source.x (S : Source) (B : Batch) : Ex := .leaf (S.name "x") (tok B [d])
def Source.features (S : Source) (B : Batch) : Ex := .leaf (S.name "features") (tok B [byte 3, d])
def added (B : Batch) (i : ℕ) (key : String) (old : Source) (update : Ex) : Ex := weights i (key ++ "_keep") [.num 0] * (old.step * old.x B) + update
def least (C : Cut) (i : ℕ) (key : String) : Ex := .num (2 ^ C.point) * .sum eighth (weights i (key ++ "_least") (each [eighth]))

/-- A line's length is at most so much on n inputs, and less on more; or the total of its sizes. -/
inductive Bound | none | length (most n : ℤ) (inputs : List Var) | total (most : ℤ)
structure Weight where
  (key : String) (lines line : List Var) (least most : ℤ) (bound : Bound)
def along (line : List Var) (f : List ℕ → ℤ) : List ℕ → ℤ := line.foldr (fun v g l => ∑ j ∈ range (v.top + 1), g (l ++ [j])) f
def Weight.Holds (q : Weight) (w : Layer) : Prop := (∀ l, List.Forall₂ (· ≤ ·) l (tops (q.lines ++ q.line)) → q.least ≤ w q.key l ∧ w q.key l ≤ q.most) ∧ ∀ l, List.Forall₂ (· ≤ ·) l (tops q.lines) →
  match q.bound with | .none => True | .length most n inputs => volume (tops inputs) * along q.line (w q.key · ^ 2) l ≤ most ^ 2 * n | .total most => along q.line (|w q.key ·|) l ≤ most
def Kept (L : List Weight) (w : Layer) : Prop := ∀ q ∈ L, q.Holds w
abbrev one (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := ⟨key, lines, line, -128, 127, bound⟩
abbrev two' (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := ⟨key, lines, line, -32896, 32639, bound⟩
abbrev three (key : String) (lines : List Var) (line : List Var := []) (bound : Bound := .none) : Weight := ⟨key, lines, line, -8421504, 8355711, bound⟩
abbrev upTo' (key : String) (axes : List Var) (most : ℤ) : Weight := ⟨key, axes, [], -most, most, .none⟩
def cutWords (key : String) (most : ℤ) : List Weight := [upTo' (key ++ "_keep") [eighth] most, ⟨key ++ "_least", [eighth], [], 0, 2 ^ 22, .none⟩]
abbrev meets (key : String) (lines : List Var) : Weight := one key lines [byte 3, d] (.length 3680 4096 [d])
abbrev onRow (key : String) (lines : List Var) (most : ℤ) : Weight := two' key lines [d] (.length most 4096 [d])
end KL.Super.Hybrid
