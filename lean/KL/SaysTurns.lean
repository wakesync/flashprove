-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysTurns.lean: the words for a bf16 layer's turns, scale and mask. -/
import KL.Bf16Once
import Language.Statement
namespace KL.Says
open Bf16 Says.Fix
open StatementLanguage hiding Model Layer
/-- By default the tables are free. -/
structure Words where
  position : Position := .table true 1 .position
  scale : Fix.Factor := .scalar
  factor : Option QueryFactor := none
  span : Span := .all
  deriving DecidableEq
namespace Words
def of (A : Attention) : Words := ⟨A.position, A.scale.getD .one, A.queryFactor, A.mask.span⟩
def free (x : Words) : Bool := x.position matches .table ..
/-- On so many rows all keys are seen, and each row has its place in the tables. A layer with a chunk turns, at the scale of its heads. -/
def near (x : Words) (rows : ℕ) : Bool := (x.span = .all ∨ x.span = .chunk rows ∧ (x.free ∨ x.position ≠ .none ∧ x.scale = .inverseRoot 128)) ∧ (x.free → x.position ∈ [.table true 1 .position, .table true 1 (.modulo rows)] ∧ x.scale = .scalar ∧ x.factor = none)
/-- A layer without turns that sees all keys. -/
def far (factor : Option QueryFactor) : Words := ⟨.none, .inverseRoot 128, factor, .all⟩
def loose (Z : Frame) : Words := if Z.bound then { position := .table true 1 (.modulo Z.turns), span := .chunk Z.turns } else {}
/-- A row that the tables hold, among the marked ones if there is one. -/
def rowIn (Z : Frame) (mask : ℕ) (w : Layer) : Option Row := (((List.range Z.rows.length).find? fun r => mask.testBit r ∧ Z.LaidBy Z.rows (.mk fun _ => Z.made) w r).bind (Z.rows[·]?)).or (Z.rowOf w)
theorem rowIn_zero (Z w) : rowIn Z 0 w = Z.rowOf w := by rw [rowIn, List.find?_eq_none.2 (by simp)]; rfl
theorem rowIn_mem {Z mask w r} (e : rowIn Z mask w = some r) : r ∈ Z.rows := by
  obtain e | ⟨-, e⟩ := Option.or_eq_some_iff.1 e; swap; unfold Frame.rowOf at e; split at e; swap; cases e
  all_goals obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e; exact List.mem_of_getElem? e
/-- **The words of layer i**: those of the row that its tables hold; a far layer of a bound frame has no turns. -/
def «at» (Z : Frame) (w : Layer) (i offset : ℕ) : Words := if Z.bound ∧ Z.isFar i then far (Z.late offset) else
  (rowIn Z (Z.pinAt i 1) w).elim (loose Z) fun r => ⟨r.position, r.scale, r.factor, (loose Z).span⟩
/-- The menu's words are well formed, and its numbers are decided. -/
def formed (Z : Frame) : Bool := (((∀ P ∈ Z.positions, Rule.AllHold (P.rules 128)) ∧ heated (Z.late 1)) ∧ ∀ q ∈ Z.factors, q.all (0 < ·.step)) ∧ 0 < Z.turns ∧ Z.turnsOk
theorem at_far {Z : Frame} (w) (b : Z.bound) (plain : Z.factors = [none]) (i) : let x := Words.at Z w i 1
    Z.isFar i ∧ x = far (Z.late 1) ∨ ¬Z.isFar i ∧ x.span = .chunk Z.turns ∧ x.factor = none := by
  refine (em (Z.isFar i)).imp (fun h => ⟨h, if_pos ⟨b, h⟩⟩) fun h => ⟨h, ?_⟩
  rw [Words.at, if_neg (h ·.2)]; rcases e : rowIn Z _ w with _ | r; · simp [loose, b]
  exact ⟨by simp [loose, b], List.mem_singleton.1 (plain ▸ (Frame.row_words (rowIn_mem e)).2.2)⟩
end Words
/-- **The tables follow the words** on so many rows, in the layers that read tables. -/
def Turned (N : ℕ → Layer) (a : Architecture) (rows : ℕ) (reads : Span → Prop) : Prop := ∀ i < a.layers.length, ∀ b ∈ a.layers.getD i [], ∀ q ∈ b.parts, ∀ A, q.operation = .attention A →
  let x := Words.of A; reads x.span → ¬x.free → Turns x.position x.scale x.factor (N i) rows
end KL.Says
