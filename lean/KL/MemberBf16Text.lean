-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Text.lean: what it takes for a network to have room in the frame of a text. -/
import KL.MemberBf16Lay
import KL.ReadBf16Kit
import KL.DslWalkFloatsOk
namespace KL.Eval.Bf16
open KL.Bf16 (Frame)
open KL.Bf16.Mix (Sizes)
open Says
/-- The words of layer i, if it holds row r of the menu. -/
def wordsAt (Z : Frame) (i r : ℕ) : Words := if Z.bound ∧ Z.isFar i then .far (Z.late 1) else Z.rows[r]?.elim (.loose Z) fun x => ⟨x.position, x.scale, x.factor, (Words.loose Z).span⟩
def Seat.Worded (Z : Frame) (c i : ℕ) (s : Seat) : Prop := let x := wordsAt Z i s.row; 0 < s.A.heads → s.A.mask = chunkOf x.span ∧
  if Z.fixes = [] then ∃ q k, s.A.pos = .secret q k ∧ ∀ T ∈ [q, k], ∀ t < c, ∀ p < 64, IsSum 2 (|·| ≤ 7) (T t p).1 ∧ IsSum 2 (|·| ≤ 7) (T t p).2 else ∀ c w, s.A.pos = .read c Z.bound x w
/-- Sizes for blanks, where a frame has no further kinds. -/
def sizesOf (F : Dsl.Floats) : Sizes := F.mix.getD ⟨1, 1, 1, 1, 32, 1, 1⟩
structure Placed (F : Dsl.Floats) (E : Ends) (l : List (List Block)) (K : ℕ) (s : ℕ → Seat) : Prop where
  fits : Fits F.Z (sizesOf F) E K s
  seated : ∀ context softmax, Seated { E with context, softmax } l (s · |>.block)
  ends : (E.vocab = F.vocab ∧ E.context = F.context) ∧ E.softmax = (if F.long then .rounded_scores else .exact_scores)
  deep : l.length ≤ F.Z.layers ∧ [] ∉ l ∧ ∀ i, (l.getD i []).length ≤ 2
  layers : ∀ i < F.Z.layers, (s i).Worded F.Z F.context i ∧ (if (s i).attends then F.has i 1 else F.has i 0) ∧ (if (s i).gated then F.has i 2 ∨ ¬F.has i 3 ∧ (l.getD i []).length ≤ 1 else F.has i 3) ∧
    (F.mix.isNone → (s i).attends ∧ (s i).gated) ∧ (F.mix.isSome → F.Z.pinAt i 2 ≤ (s i).L.top_k ∧ (0 < F.Z.pinAt i 3 → (s i).L.top_k ≤ F.Z.pinAt i 3))
end KL.Eval.Bf16
