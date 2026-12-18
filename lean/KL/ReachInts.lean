-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachInts.lean: the integer family on dealt requests: its function, rules and further one-time rules (functions/menu: far.py, ranges.py; after MenuInts and MenuIntsBody). -/
import KL.ReachJoin
import KL.MenuIntsTotal
namespace KL.Reach.Int
open Finset Spec KL.Ints Nemotron Sized
open Llama (Dial pA cA angle)
open Menu (Family layers wide)
attribute [local instance] Reach.far
@[reducible] def dial (c : Cells) : Dial := ⟨some c⟩
variable (c : Cells)

/-! ## The function. Angles count from the chunk's start, and queries of a layer that doesn't turn are scaled by the chunk's warmth, in units of 2^-11. -/
section
variable [Z : Shape] (m w : Ints.Layer) (X : ℕ → Ints.Row)
def warmed (t : ℕ) (y : ℕ → ℤ) (p d : ℕ) : ℤ := let u := word w "words/turns"
  (2 ^ 11 * u * m "words/cos" [t % 8192, d] + (1 - u) * m "words/warm" [(t + 1) / 8192 % 32]) * y p + 2 ^ 11 * u * m "words/sin" [t % 8192, d] * if p = 0 then -y 1 else y 0
def query (t g h p d : ℕ) : ℤ := round (w "words/q" [g, h, d] * warmed m w t (fun p => Sized.sums w X "q" t [g, h, p, d]) p d) 35
def key (t h p d : ℕ) : ℤ := round (w "words/k" [h, d] * rotated m w (t % 8192) (fun p => opened w X "k" t [h, p, d]) p d) 24
def score (t g h r : ℕ) : ℤ := word w "words/boost" * ∑ p ∈ range 2, ∑ d ∈ range 64, query m w X t g h p d * key m w X r h p d
def isFar : Bool := w "mask/ints/far" [0] = 1
def middle (t d : ℕ) : ℤ := (X t).carry * sixteenths ((X t).code d) + word w "words/weight" *
  ∑ g ∈ range (Z.g + 1), ∑ h ∈ range (Z.h + 1), ∑ p ∈ range 2, ∑ k ∈ range 64, attended c (isFar w) (w "words/o" [g, h]) (score m w X t g h) (value w X · h p k) t * w "o" [d, g, h, p, k]
end
variable [Menu.Depth] in
def rows (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Ints.Row
  | 0, t => start (Z := shape 0 w) (w 0) (u t)
  | i + 1, t => let _ := shape (i + 1) w; (outer 1).row (w (i + 1)) (ending (w 0) (w (i + 1)) (middle c (w 0) (w (i + 1)) (rows w u i) t))

/-! ## The rules at a model's sizes -/
section
variable [Shape] (i : ℕ)
def openedOf (key : String) : Ex := (1 - opening) * sumsOf room i key [hA, pA, cA] + opening * weight i ("first_" ++ key) (each [hA, pA, cA])
def turnedBy (key : String) (H : List Var) (cos sin : Ex) : Ex := let y p := held i (key ++ "/sum") (tok room H ++ [p, .on [cA]])
  weight i ("words/" ++ key) (each (H ++ [cA])) * (cos * y (.on [pA]) + sin * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def turnedQ : Ex := let u := wordOf i "words/turns"
  turnedBy i "q" [gA, hA] (pow2 11 * u * angle room 0 "words/cos" [cA] + (1 - u) * byNext (weight 0 "words/warm" (each [heat]))) (pow2 11 * u * angle room 0 "words/sin" [cA])
def turnedK : Ex := let u := wordOf i "words/turns"; turnedBy i "k" [hA] (u * angle room 0 "words/cos" [cA] + (1 - u)) (u * angle room 0 "words/sin" [cA])
def queryTable : Tab := let t := Ints.cell i "queries" (laced [pA, cA]); tab t 35 ["q"] [Ints.rounded i t "q" 35 (turnedQ i)] [honest ⟨.cell, i, "q"⟩ t.ixs 88]
def keyTable : Tab := keys room i [hA, pA, cA] 24 (turnedK i) (openedOf i "v")
def project : Rules := {zero := [held i "q/sum" (laced [pA, cA]) - sumsOf room i "q" [gA, hA, pA, cA], held i "k/sum" (tok room [hA, pA, cA]) - openedOf i "k",
  held i "v" (tok room [hA, pA, cA]) - ((keyTable i).cell.number 32 15 - pow2 14)]}
variable [Deal]
def tables : List Tab := (outer i).rest room i (source i) :: if i = 0 then [] else [queryTable i, keyTable i, nearTable c i, outputTable i, plainTable room i]
def layer : Rules := .all (closing room i :: if i = 0 then [] else [(queryTable i).own, (keyTable i).own, project i, attends c i, inner.words room i "middle" 0, (plainTable room i).own, block room i])
def farTables : List Tab := (List.range Deal.pieces).map (farTable c i)
omit [Deal]
/-- The bounds on q once more, for the warmest queries. -/
def heatRooms : List Room := let warm := weight 0 "words/warm" (each [heat]); let hot := 2764 * (1 - wordOf i "words/turns"); let at' key us := weight i ("words/" ++ key) (each us)
  if i = 0 then [atMost "warm/least" [heat] 2048 warm 11, atMost "warm/most" [heat] warm 2764 11, atMost "warm/heats" [] (Menu.word 0 "model/ints/heats") 1 1] else
  [atMost "q/hot" [gA, hA, cA] (at' "q" [gA, hA, cA] * hot * 7900001 + 1) (.num (32638 * 2 ^ 35)) 50, atMost "q/hotter" [gA, hA] (at' "q_reach" [gA, hA] * hot + 1) ((at' "q_length" [gA, hA] - 11 + 1) * pow2 35) 57]
end

/-! ## On the rooms -/
def joinStores : List String := ["row_top", "near/top", "near/total", "near/mix", "far/k", "far/v", "far/coarse", "far/fine", "far/P", "far/top", "far/total", "far/mix"]
def beneath (ms : List Menu.Mask) (g : Ex) : Masks := { Sized.under ms g with stored n := n.kind = .cell ∧ n.key ∈ stores ++ joinStores }
def farMasks : List Menu.Mask := [queryMask, headMask]
variable [Menu.Depth] (i : ℕ)
section
attribute [local instance] rooms
omit [Menu.Depth] in
/-- Llama 4's, 2^11 (1 + ln (1 + j) / 10). -/
def warmth : List ℤ := [2048, 2190, 2273, 2332, 2378, 2415, 2447, 2474, 2498, 2520, 2539, 2557, 2573, 2588, 2603, 2616, 2628, 2640, 2651, 2662, 2672, 2681, 2690, 2699, 2707, 2715, 2723, 2730, 2738, 2745, 2751, 2758]
def heatOnce : Rules := .all [if i = 0 then {
    zero := [awake 0 * (weight 0 "words/warm" [.num 0] - 2048), awake 0 * (weight 0 "words/warm" (each [heat]) - 2048 - Menu.word 0 "model/ints/heats" * .upTo 32 fun j => is heat j * .num (warmth.getD j 0 - 2048))]
    within := [(⟨.weight, 0, "words/warm"⟩, each [heat], 0, 4095), (⟨.weight, 0, "model/ints/heats"⟩, [.on [Menu.unit]], 0, 1)] } else { zero := [switch i "far" * wordOf i "words/turns"] },
  (Sized.under (Sized.whole i) 1).rules (switched i (awake i) (heatRooms i))]
/-- A whole group of four layers has a far one. -/
def floorRoom : Room := atMost "far/floor" [] (switch i "block") (.upTo 4 fun j => switch (i - j) "far") 3
def once : Rules := .all (@Sized.once _ (dial c) _ :: ((List.range (layers + 1)).map heatOnce ++ (List.range (layers / 4)).map fun g => (floorRoom (4 * g + 4)).rules (4 * g + 4)))
def onceKeys : List String := @Sized.onceKeys _ (dial c) ++ ["far/floor", "warm/heats", "warm/least", "warm/most", "q/hot", "q/hotter"]
variable [Deal]
def kinds : List (Masks × List Tab × Rules) := (beneath (Sized.whole i) (awake i), tables c i, layer c i) :: if i = 0 then [] else
  (beneath farMasks (switch i "far"), farTables c i, farAll c i) :: (@Sized.kinds _ (dial c) room i).tail
def promised : Rules := .all ((if i = 0 then {} else .all [promisedWhole room i, promisedPart room i]) :: (kinds c i).map fun q => {zero := (hashed q.2.2).flatMap q.1.zeros})
end
def rowKeys := ["scores", "near/tops", "heads", "o/rest", "o", "row_top", "mix", "o/value", "coarse", "fine", "P", "near/top", "near/total", "near/mix"]
def farKeys := ["far/scores", "far/tops", "far/k", "far/v", "far/coarse", "far/fine", "far/P", "far/top", "far/total", "far/mix"]
def projectKeys := ["queries", "keys", "q/sum", "k/sum", "q", "k", "v"]
def layerKeys : List String := closingKeys ++ (projectKeys ++ (rowKeys ++ (innerKeys ++ (halfKeys "" ++ (halfKeys "routed_" ++ farKeys)))))
/-- Untrusted. -/
def naming : Naming := let N := Sized.naming; {
  name n := if n.key = "words/warm" then some ("model/ints/warm", 0) else if n.key = "model/ints/heats" then some (n.key, 0) else if 1024 ≤ n.layer ∧ n.kind = .cell then some (s!"layer{n.layer % 1024 - 1}/far{n.layer / 1024 - 1}/" ++ n.key.drop 4, 0) else N.name n
  axes := N.axes ++ [(heat, "heat"), (fold, "far_fold"), (seg, "seg"), (other, "holder"), (otherSlot, "held"), (room.span, "row"), (room.span, "tile_row")] }
variable [Deal]
def family : Family := { @Sized.family _ (dial c) _ with
  parts := [("block", ["plain", "experts"]), ("block", ["near", "far"])]
  data _ := numbers ++ Deal.data
  tabs _ i := (kinds c i).flatMap fun q => q.2.1.map q.1.tab
  rules _ i := .all ((kinds c i).map fun q => .all [q.1.rules q.2.2, {zero := q.2.1.flatMap q.1.zeros}])
  once := once c
  Format := (once c).Passes boundData
  code w u i t := (rows c w u i t).code
  later w u i t := (rows c w u i t).capped
  now := 0
  nowEx _ _ := 0
  keys := layerKeys
  onceKeys := onceKeys c
  promised _ i := promised c i
  naming _ := naming }
/-- The masks fit the rules, and the further rooms don't wrap. -/
def fits : Bool := let _ := rooms; @Sized.fits _ (dial c) _ room ∧ @tame _ (dial c) _ ∧ (List.range (layers + 1)).all fun i =>
  ((kinds c i).all fun q => q.1.takes q.2.2 ∧ q.2.1.all fun t => q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell) ∧ (Sized.under (Sized.whole i) 1).takes (switched i (awake i) (heatRooms i)) ∧ (i ≠ 0 → (heatRooms i).all ((Sized.under (Sized.whole i) 0).tame (loose i)))
end KL.Reach.Int
