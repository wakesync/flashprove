-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperRules.lean: Super's attention on dealt requests, and its rules (functions/menu/far_super.py). After HybridRules and ReachJoin. -/
import KL.ReachSuperKit
import KL.HybridRules
namespace KL.Super.Hybrid.Far
export Reach (room)
open Finset Spec Super.Axis Reach
open Nemotron (Layer near line laid prescribed roundRule rounded divide each tok earlier cell)
open Nemotron.Axis (key keyspan c)
open Super.Attention (steps falling)
open Super.AttentionRules (gateRule fallen)
open Ints (pow2)

/-! ## The function -/
def dropping : Ten.Join := ⟨22, 5, [4194304, 1877004, 839983, 375903, 168221, 75281, 33689, 15076, 6747, 3019, 1351, 605, 271, 121, 54, 24, 11, 5, 2, 1]⟩
def fall : Fall := ⟨falling, 2 ^ 17, dropping⟩
/-- **A head's output** at row t: the segments of all keys are joined, and past the first chunk the factor is finer. -/
def joined (S V : ℕ → ℤ) (t : ℕ) : ℤ := let x : ℤ := if t < 8192 then 32 else 1
  near (x * (2 ^ 68 / (x * fall.joined true t S 1)) * fall.joined true t S V) 68
variable [Shape]
namespace Attention
variable (w : Layer) (r : ℕ → Row)
def out (t g h c : ℕ) : ℤ := joined (Hybrid.Attention.score w r t g h) (Hybrid.Attention.value w r · g c) t
def update (t k : ℕ) : ℤ := ∑ h ∈ range (query.top + 1), ∑ g ∈ range (keyHead.top + 1), line 128 (out w r t g h) (w "o") [k, h, g]
end Attention

/-! ## The rules -/
namespace AttentionRules
export Hybrid.AttentionRules (heads queries keys words mixed scores weight)
variable [Reach] [Fold] [Deal] (i l : ℕ) (s : Source)
abbrev laced : List Var := [query, keyHead]
def ties : ℕ := (8192 * Deal.n - 1).size
def atLevel (t : Cell) : Ex := Super.AttentionRules.atTop t
/-- A key at the level counts 2^14, and one in the first two pieces 1. -/
def marks (t : Cell) : Ex := pow2 14 * atLevel t + (atLevel t + t.plane 31)
def scoring (t : Cell) (gap : Ex) : Tab := prescribed t 64 0 ((gap - steps.value t 0) :: steps.entry t 0 ++ (List.range 17).map (gateRule t))
def segment (t : Cell) (marks top level : Ex) (more : List Ex) : Rules := ⟨topsZero dropping (2 ^ 17) 14 t marks top level ++ more, [(t, 62)], []⟩
def rowTop : Ex := stored room i "attention/row_top" laced
def top : Ex := .sum room.span (inRow room * stored room i "attention/near/top" laced)
def gap : Ex := top i - later room * top i + .num (2 ^ 31 + 15 * 2 ^ 17 + 1 - 2 ^ 30) * later room -
  .sums [room.span, keyspan room, c] (triangle room * stored room i "attention/project/q" heads * .leaf (cell i "attention/project/k") (earlier room [keyHead, c]))
def nearTops : Cell := entry room i "attention/near/tops" laced
def nearRules : Rules := let seen := [tile room, keyspan room, key]
  segment (nearTops i) (.sums [tile room, key] (inRow room * marks (scores room i))) (rowTop i) (stored room i "attention/near/top" laced) [weight room i - fallen (scores room i),
    stored room i "attention/near/total" laced - .sums seen (triangle room * weight room i),
    stored room i "attention/near/mix" heads - .sums seen (triangle room * weight room i * .leaf (cell i "attention/project/v") (earlier room [keyHead, c]))]
/-- In a far piece the slot counts the segment. -/
def square : List Ix := each [room.card, room.slot, room.span, fold, keyHead, pos, query, key]
def copy (k : String) : Ex := .leaf (cell (farLayer i l) ("attention/far/" ++ k)) (each [room.card, room.slot, fold, key, keyHead, c])
def farCell : Cell := ⟨cell (farLayer i l) "attention/far/scores/table", square⟩
def farWeight : Ex := .leaf (cell (farLayer i l) "attention/far/scores/weights") square
def farGap : Ex := stored room (farLayer i l) "attention/far/top" laced - .sum c (asked l (stored room i "attention/project/q" heads) * copy i l "k")
def farTops : Cell := entry room (farLayer i l) "attention/far/tops" laced
def farRules : Rules := let j := farLayer i l
  segment (farTops i l) (.sums [fold, key] (marks (farCell i l))) (asked l (rowTop i)) (stored room j "attention/far/top" laced) ([farWeight i l - fallen (farCell i l),
    stored room j "attention/far/total" laced - .sums [fold, key] (farWeight i l), stored room j "attention/far/mix" heads - .sums [fold, key] (farWeight i l * copy i l "v")] ++
    ["k", "v"].map fun k => copy i l k - fetched l (cell i ("attention/project/" ++ k)) [keyHead, c])
def factor : Ex := coarser
def joinedOf (k : String) (fs : List Var) : Ex :=
  Reach.gathered 1 (weighed dropping (nearTops i) * stored room i ("attention/near/" ++ k) fs) fun l => weighed dropping (farTops i l) * stored room (farLayer i l) ("attention/far/" ++ k) fs
def queryTab : Tab := prescribed (queries room i) 25 0 (clampRules (queries room i) 0 9 11 4 (timesCoded i (s.features room) "q" (each heads) d))
def keyTab : Tab := prescribed (keys room i) 82 2 (clampRules (keys room i) 0 18 12 10 (times i (s.x room) "k" (each [keyHead, c]) d) ++ clampRules (keys room i) 41 18 14 8 (times i (s.x room) "v" (each [keyHead, c]) d))
def scaled : Ex := factor * (words room i).number (31 + ties) 25 * stored room i "attention/attend/mix" heads
def tabs : List Tab := [queryTab i s, keyTab i s, prescribed (mixed room i) 83 1 [roundRule (mixed room i) 0 82 68 (scaled i)], scoring (scores room i) (gap i)] ++
  (List.range Deal.pieces).map fun l => scoring (farCell i l) (farGap i l)
def rowRules : Rules := padded (words room i) (31 + ties + 25 + 62 + 62) (
  [stored room i "attention/project/q" heads - clamped (queries room i) 0 9 11, stored room i "attention/project/k" [keyHead, c] - clamped (keys room i) 0 18 12,
   stored room i "attention/project/v" [keyHead, c] - clamped (keys room i) 41 18 14, rowTop i - ((words room i).number 0 31 - .num (2 ^ 30 - 1)),
   (words room i).number 31 ties - (Reach.gathered 1 (atTop dropping 14 (nearTops i)) (fun l => atTop dropping 14 (farTops i l)) - 1),
   stored room i "attention/attend/mix" heads - joinedOf i "mix" heads, stored room i "attention/average/o" heads - rounded (mixed room i) 0 82 68] ++
  divide (words room i) (31 + ties) 25 62 (.num (2 ^ 68)) (factor * joinedOf i "total" laced))
def others : Rules := .all (rowRules i :: nearRules i :: (List.range Deal.pieces).map (farRules i))
def rules : Rules := .all (others i :: (tabs i s).map (·.own))
end AttentionRules
end KL.Super.Hybrid.Far
