-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MenuIntsBody.lean: the integer family on the class's rooms, with its one-time rules (functions/menu/ranges.py). -/
import KL.MenuInts
import KL.Menu
namespace KL.Sized
open Finset Spec KL.Ints Nemotron
open Llama (Dial turnBits pA cA member position)
open Menu (Mask Family wide layers most)
variable [Reach] [Dial] [Menu.Depth] (B : Batch) (i : ℕ)
open Reach (more)

/-! ## One-time rules at a model's sizes -/
def raw (key : String) : Ex := Menu.word i ("ints/" ++ key)
def model (key : String) : Ex := Menu.word 0 ("model/" ++ key)
/-- A single word stands first among eight. One of more than 48 bits has two limbs. -/
def told (q : String × ℕ) : Rules := let at' (key : String) (bits : ℕ) : Nm × List Ix × ℤ × ℤ := (⟨.weight, i, "ints/" ++ key⟩, [.on [⟨0, 90⟩]], 0, 2 ^ bits - 1); let x := weight i ("words/" ++ q.1) (each [eight])
  if q.2 ≤ 48 then {zero := [x - is eight 0 * raw i q.1], within := [at' q.1 q.2]}
  else {zero := [x - is eight 0 * (raw i (q.1 ++ "/low") + pow2 48 * raw i (q.1 ++ "/high"))], within := [at' (q.1 ++ "/low") 48, at' (q.1 ++ "/high") (q.2 - 48)]}
def singles : List (String × ℕ) := [("outer_eps", 90), ("gain", 44), ("longest", 56)] ++ if i = 0 then [] else [("turns", 1), ("boost", 22), ("weight", 22), ("keep", 22), ("inner_eps", 90),
  ("root", 14), ("peak", 22), ("middle", 56), ("end", 56), ("cap", 44), ("inner_cap", 44), ("often", 16)]
section
variable [Z : Shape]
def halfRanges (name : String) (under : List Var) (g : Var) : List Range := [
  ⟨name ++ "gate", under ++ [g, member, two, channel], -128, 127, 0⟩, ⟨name ++ "up", under ++ [g, member, two, channel], -128, 127, 0⟩, ⟨name ++ "down", under ++ [channel, g, member], -512, 511, 0⟩,
  ⟨"words/" ++ name ++ "silu", [g, three, planeAxis], -2 ^ 24, 2 ^ 24 - 1, 0⟩, ⟨"words/" ++ name ++ "times", [g], 0, 127, 0⟩, ⟨"words/" ++ name ++ "counts", [g], 0, 2 ^ 22 - 1, 0⟩] ++ (curveRanges name g).map ({ · with limbs := 0 })
def ranges : List Range := if i = 0 then [⟨"words/cos", [position, cA], -8192, 8191, 0⟩, ⟨"words/sin", [position, cA], -8192, 8191, 0⟩] else [
  ⟨"q", [gA, hA, pA, cA, three, channel], -128, 127, 0⟩, ⟨"k", [hA, pA, cA, three, channel], -128, 127, 0⟩, ⟨"v", [hA, pA, cA, three, channel], -128, 127, 0⟩, ⟨"o", [channel, gA, hA, pA, cA], -512, 511, 0⟩,
  ⟨"words/q", [gA, hA, cA], 0, 65535, 0⟩, ⟨"words/k", [hA, cA], 0, 65535, 0⟩, ⟨"words/o", [gA, hA], 0, 2 ^ 44 - 1, 0⟩, ⟨"router", [expert, channel], -32768, 32767, 0⟩,
  ⟨"words/q_reach", [gA, hA], 0, 2 ^ 40 - 1, 0⟩, ⟨"words/k_reach", [hA], 0, 2 ^ 40 - 1, 0⟩, ⟨"words/q_length", [gA, hA], 0, 2 ^ 22 - 1, 0⟩, ⟨"words/k_length", [hA], 0, 2 ^ 22 - 1, 0⟩] ++
  halfRanges "" [] dense ++ halfRanges "routed_" [expert] group
def firsts : List Range := [⟨"first_k", [hA, pA, cA], -2 ^ 22, 2 ^ 22 - 1, 4⟩, ⟨"first_v", [hA, pA, cA], -2 ^ 22, 2 ^ 22 - 1, 4⟩]
/-- Lines are short under a cap that is a word, where g is 1. -/
def capped (g : Ex) (cap : String) (G : List (List ℤ)) (lines : List Var) (key : String) : Rules :=
  let n := G.length; let y := held i (key ++ "/ints_gauge") (each (lines ++ [gaugeAxis n, channel])); let r := room ⟨.cell, i, key ++ "/limbs0"⟩ lines 7 (wordOf i cap - (y * y).sums [gaugeAxis n, channel])
  { r with zero := (y - g * .upTo n fun a => is (gaugeAxis n) a * .upTo n fun j => .num ((G.getD a []).getD j 0) * weight i key (each lines ++ [.num j, .on [channel]])) :: r.zero.map (g * ·) }
def heads : List Heads := [⟨"q", [gA, hA], pA, cA, channel, false, 1, 1⟩, ⟨"k", [hA], pA, cA, channel, true, 1, 1⟩]
/-- Heads.rest, with the word often. -/
def rest (Q : Heads) : Ex := let y p c := held i (Q.key ++ "/ints_gauge") (each (Q.hs ++ [p, c, gaugeAxis 3, channel])); let s c := weight i ("words/" ++ Q.key) (each (Q.hs ++ [c]))
  Q.rest i - s cA * s cB * (wordOf i "words/often" - 1) * (y pA cA * y pB cB).sums [gaugeAxis 3, channel]
def headRooms : List Room := heads.flatMap fun Q => let on' := Q.hs ++ [pA, cA, pB, cB]; [atMost (Q.key ++ "/over") on' (rest i Q) (16 * Q.reach i) 45, atMost (Q.key ++ "/under") on' (0 - rest i Q) (16 * Q.reach i) 45]
def siluRoom (name : String) (g : Var) : Room := let coef := weight i ("words/" ++ name ++ "silu") (each [g, three, planeAxis])
  ⟨name ++ "silu/room", [g, three], 8, is three 0 * pow2 38 + is three 1 * pow2 20 + is three 2 * pow2 52 - 43 * .sum planeAxis (coef * coef)⟩
def halfRooms (name : String) (g : Var) : List Room := atMost (name ++ "gates") [g] (onGroup i name g "gates" * 7900000) 134217472 27 :: curveRooms i name g
/-- A sum over the groups of both halves. -/
def overBoth (f : String → Var → Ex) : Ex := .sum dense (f "" dense) + overGroups (f "routed_" groups)
/-- The weight at gap 0. -/
def crest : ℤ := Llama.Dial.cells.elim (power 0) fun c => (Llama.soft c 0).weight 0
/-- For long requests the divisor stays fine. -/
def floors (key : String) (heads : List Var) (top : ℤ) : List Room := if Reach.long then [atMost "floor" heads (.num (18 * 8192 * top)) (weight i key (each heads)) 49] else []
def bounds : List Room := let w key := wordOf i ("words/" ++ key); let on key us := weight i ("words/" ++ key) (each us)
  if i = 0 then let turn key := on key [position, cA] * on key [position, cA]; atMost "turn" [position, cA] (turn "cos" + turn "sin") (model "turn" * model "turn") 28 :: (outer 0).rooms 0 (.num most * model "wide") else
  let cap (key : String) (length strays : ℤ) := let l := model "half_root" + .num length; atMost key [] (w key * (l * l + .num strays * .sum channel 1)) (.num ((7900000 * 1024) ^ 2)) 66
  let count := Ex.sums [gA, hA] 128
  [siluRoom i "" dense, cap "cap" 13826 9770, cap "inner_cap" 15362 225, atMost "often" [] (.num (7900000 ^ 2)) (w "often" * w "cap") 60,
  atMost "peak/room" [] ((pow2 39 * (w "keep" + 1) + pow2 24 * count * (w "keep" * w "weight" + w "weight")) * pow2 22 + .num (2 ^ 16 * ((2 ^ 29 + 2 ^ 26) * 7900000 + 2 ^ 22)) * overBoth (onGroup i · · "counts")) (pow2 79) 80,
  atMost "root" [] (w "turns" * model "turn" + (1 - w "turns")) (w "root") 14] ++ floors i "words/o" [gA, hA] crest ++ heads.flatMap (fun Q => [
    atMost (Q.key ++ "/scale") (Q.hs ++ [cA]) (on Q.key (Q.hs ++ [cA]) * (w "root" * 11172288 + 1) + 1) (.num (32638 * 2 ^ turnBits)) (15 + turnBits),
    atMost (Q.key ++ "/length") Q.hs (Q.reach i * w "root" + 1) ((on (Q.key ++ "_length") Q.hs - 11 + 1) * pow2 turnBits) (22 + turnBits)]) ++ [
  atMost "score" [gA, hA] (w "boost" * on "q_length" [gA, hA] * on "k_length" [hA]) (.num (2 ^ 34 - 256)) 34, atMost "output" [gA, hA] (on "o" [gA, hA] + .num Llama.spare + 1) (w "peak" * pow2 (26 + more)) (41 + more),
  atMost "peak" [] (w "peak") 32767 15, atMost "middle" [] (pow2 24 * (221184 + 2 * model "wide") + 512 * model "wide" * count * w "weight" * w "peak") (w "middle") 56,
  atMost "end" [] (w "keep" * w "middle" * pow2 22 + pow2 16 * model "wide" * overBoth fun name g => onGroup i name g "counts" * (onGroup i name g "curve" * 7900000 + pow2 22)) (w "end" * pow2 22) 78] ++
  inner.rooms i (w "middle") ++ (outer i).rooms i (w "end") ++ halfRooms i "" dense
def switched (g : Ex) (qs : List Room) : Rules := .all (qs.map fun q => Room.rules i { q with a := g * q.a })
def blockOnce : Rules := .all ({zero := curveZeros i "" dense, within := heads.map (·.limbs i)} :: firsts.map (·.rules i) ++ capped i 1 "words/cap" gaugeFinest [gA, hA, pA, cA] "q" ::
  ["k", "v"].map (capped i 1 "words/cap" gaugeFinest [hA, pA, cA]) ++ ["gate", "up"].map (capped i 1 "words/inner_cap" gaugeFine [dense, member]) ++ (headRooms i).map (·.rules i))
def routedOnce : Rules := .all ({zero := curveZeros i "routed_" group} :: ["routed_gate", "routed_up"].map (capped i live "words/inner_cap" gaugeFine [expert, group, member]))
def routedBounds : Rules := .all [switched i (awake i) [siluRoom i "routed_" group], switched i (switch i "experts") (halfRooms i "routed_" group)]
end

def promisedWhole [Shape] : Rules := ⟨[], [], [honest ⟨.cell, i, "q"⟩ (tok B [gA, hA, pA, cA]) 15, honest ⟨.cell, i, "k"⟩ (tok B [hA, pA, cA]) 15, honest ⟨.cell, i, "h"⟩ (tok B [dense, member]) 23]⟩
def chosenPlanes : Ex := .leaf (choice B i).table (.on [⟨50, 94⟩] :: (choice B i).ixs)
def promisedPart [Shape] : Rules := ⟨[chosenPlanes B i - chosenPlanes B i * live], [], [honest ⟨.cell, i, "routed_h"⟩ (tok B [group, member]) 23]⟩
def closingKeys := ["outer/length", "outer/scale", "stream/rest", "carry"]
def headKeys := ["queries", "keys", "scores", "heads", "o/rest", "o", "q/sum", "k/sum", "q", "k", "v", "coarse", "fine", "at_top", "P", "mix", "o/value"]
def innerKeys := ["inner/length", "inner/scale", "inner", "routed/inner", "share", "choice", "middle", "inner/x", "inner/features", "routed/features", "end"]
def halfKeys (name : String) : List String := ["neurons", "gate_sums", "u", "a", "b", "s", "h"].map (name ++ ·)
def layerKeys : List String := closingKeys ++ (headKeys ++ (innerKeys ++ (halfKeys "" ++ halfKeys "routed_")))

/-! ## On the rooms -/
@[simps] def ofCard : Var := ⟨63, 40⟩
def queryMask : Mask := ⟨0, "mask/query", @gA rooms, 1⟩
def headMask : Mask := ⟨0, "mask/head0", @hA rooms, 4⟩
def denseMask : Mask := ⟨i, "mask/dense", @dense rooms, 1⟩
def groupMask : Mask := ⟨0, "mask/routed0", @group rooms, 1⟩
def expertMask : Mask := ⟨0, "mask/expert0", ofCard, 4⟩
@[reducible] def shape (w : Tensors) : Shape := ⟨wide.live w - 1, queryMask.live w - 1, headMask.live w - 1, (denseMask i).live w - 1, groupMask.live w - 1⟩
def stores : List String := ["carry", "q/sum", "q", "k/sum", "k", "v", "coarse", "fine", "at_top", "P", "mix", "o/value", "middle", "inner/features", "inner/x", "routed/features", "routed_gate_sums", "end"] ++
  ["", "routed_"].flatMap (fun h => ["a", "b", "u", "s", "h"].map (h ++ ·)) ++ ["q", "k", "v", "gate", "up", "routed_gate", "routed_up"].map (· ++ "/ints_gauge")
def under (ms : List Mask) (g : Ex) : Masks := ⟨ms.map fun m => (m.axis, m.name), g, fun n => n.kind = .cell ∧ n.key ∈ stores⟩
def whole : List Mask := wide :: if i = 0 then [] else [queryMask, headMask, denseMask i]
def part : List Mask := [wide, groupMask]
section
attribute [local instance] rooms
/-- Each kind with its tables and rules. -/
def kinds : List (Masks × List Tab × Rules) := (under (whole i) (awake i), tables B i, layer B i) :: if i = 0 then [] else
  [(under [wide] (switch i "plain"), [inner.inner B i none], (inner.inner B i none).own), (under part (switch i "experts"), [routedInner B i, routedTable B i], routing B i)]
/-- The prover's copy of some words. -/
def copy (key : String) (us : List Var) (n : ℕ) (more : Ex) : Rules := Room.rules i ⟨key ++ "/copy", us, n, weight i ("words/" ++ key) (each us) + more⟩
def onceKinds : List (Masks × Rules) := (under (whole i) 1, switched i (awake i) (bounds i)) :: if i = 0 then [] else
  [(under (whole i) (awake i), blockOnce i), (under part (switch i "experts"), routedOnce i), (under part 1, routedBounds i),
    (under (whole i) 1, .all [copy i "q" [gA, hA, cA] 3 0, copy i "k" [hA, cA] 3 0, copy i "silu" [dense, three, planeAxis] 4 (pow2 24)]), (under part 1, copy i "routed_silu" [group, three, planeAxis] 4 (pow2 24))]
def onceAt : Rules := .all ((singles i).map (told i) ++ (ranges i).map (·.rules i) ++ (onceKinds i).map fun q => q.1.rules q.2)
def once : Rules := .all ({zero := [weight 0 "live/experts" [.on [anyCard, ofCard]] - expertMask.on]} :: (List.range (layers + 1)).map onceAt)
def onceKeys : List String := (((onceAt 0).names ++ (onceAt 1).names).filterMap fun n => if n.kind = .cell then some n.key else none).eraseDups
def hashed (R : Rules) : List Tab := R.bits.map fun q => ⟨q.1, q.2, [], {}⟩
def promised : Rules := .all ((if i = 0 then {} else .all [promisedWhole B i, promisedPart B i]) :: (kinds B i).map fun q => {zero := (hashed q.2.2).flatMap q.1.zeros})
def spilled : Ex := awake i * (outer i).capped B i
/-- No probe counts the caps of its own stream. -/
def _root_.KL.Menu.tallied (_ : ℕ) : Bool := false
theorem _root_.KL.Ints.Norm.capped_nonneg (N : Ints.Norm) (x V) : 0 ≤ (N.row x V).capped := by
  simp only [Ints.Norm.row]; refine Finset.sum_nonneg fun k _ => ?_; unfold Spec.bit; omega
theorem _root_.KL.Menu.tally {c : ℕ → ℤ} {d} (pos : ∀ i, 0 ≤ c i) (deep : d ≤ layers) : ((∃ j < d, c j ≠ 0) ∨ (d ≠ 0 ∧ (d < layers ∨ Menu.tallied d)) ∧ c d ≠ 0) ↔
    d ≠ 0 ∧ ∃ i < layers + 1, (if i ≤ d then if Menu.tallied i then c i else 0 else 0) + (if 0 < i ∧ i - 1 ≤ d then c (i - 1) else 0) ≠ 0 := by
  refine ⟨?_, fun ⟨z, j, h, k⟩ => ?_⟩
  · rintro (⟨j, h, k⟩ | ⟨⟨h, lt | y⟩, k⟩)
    · refine ⟨by omega, j + 1, by omega, ?_⟩; have := pos j; have := pos (j + 1); rw [if_pos (show 0 < j + 1 ∧ j + 1 - 1 ≤ d by omega), Nat.add_sub_cancel]; split_ifs <;> omega
    · exact ⟨h, d + 1, by omega, by rwa [if_neg (by omega), if_pos (by omega), zero_add]⟩
    · refine ⟨h, d, by omega, ?_⟩; have := pos d; have := pos (d - 1); rw [if_pos le_rfl, if_pos y]; split_ifs <;> omega
  by_cases y : (j ≤ d ∧ Menu.tallied j) ∧ c j ≠ 0
  · cases y.1.2
  rw [show (if j ≤ d then if Menu.tallied j then c j else 0 else 0) = 0 by split_ifs <;> simp_all, zero_add] at k
  split_ifs at k with u; swap; · omega
  exact u.2.lt_or_eq.imp (⟨_, ·, k⟩) fun e : j - 1 = d => ⟨⟨z, .inl (by omega)⟩, e ▸ k⟩
end
def rows (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Ints.Row
  | 0, t => start (Z := shape 0 w) (w 0) (u t)
  | i + 1, t => step (Z := shape (i + 1) w) (w 0) (w (i + 1)) (rows w u i) t
/-- Untrusted. -/
def naming : Naming where
  name n := let at' := if n.layer = 0 then "start/" else s!"layer{n.layer - 1}/"; let key := n.key.replace "words/" ""; let turns := n.kind = .weight ∧ (key.endsWith "cos" ∨ key.endsWith "sin")
    if n.kind ≠ .weight ∧ ¬ n.key.endsWith "ints_gauge" ∨ n.layer = 0 ∧ ¬ turns ∧ ¬ key.startsWith "ints/" ∨ n.key.startsWith "mask/" ∨ n.key.startsWith "model/" ∨ (singles 1).any (n.key = "words/" ++ ·.1) then none
    else some (if turns then "model/ints/" ++ key else at' ++ "ints/" ++ key.replace "ints/" "" ++ if n.key ∈ ["words/q", "words/k", "words/o"] then "/word" else "", 0)
  axes := let _ := rooms; [(two, "two"), (planeAxis, "plane42"), (gA, "query"), (hA, "head?"), (pA, "pair"), (cA, "c?"), (expert, "share expert?"), (expert, "owner expert?"), (dense, "n0 n1"), (group, "routed0 n1"), (groups, "routed0 n1"),
    (member, "n2 n3"), (gaugeAxis 2, "gauge2"), (gaugeAxis 3, "gauge3"), (position, "span pos"), (position, "all_spans pos"), (sideAxis, "side"), (cellAxis, "cell"), (endAxis, "end"), (pB, "column_pair"), (cB, "column_c?"), (anyCard, "card")] ++
    (List.range 17).map fun n => (Axis.limb (n + 1), s!"limb{n + 1}")
def family : Family where
  name := "ints"
  whole := "block"
  parts := [("block", ["plain", "experts"])]
  masks i := if i = 0 then [queryMask, headMask, groupMask, expertMask] else [denseMask i]
  needs i := (whole i).map ("block", ·) ++ [("experts", expertMask), ("experts", groupMask)]
  x := (-16391, (List.range 14).map fun k => 2 ^ (k + 1))
  features := codeFinest.map fun q => (q.1, [0, 0, 0] ++ q.2)
  head := [(-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·))]
  data _ := numbers
  tabs B i := (kinds B i).flatMap fun q => q.2.1.map q.1.tab
  rules B i := .all ((kinds B i).map fun q => .all [q.1.rules q.2.2, {zero := q.2.1.flatMap q.1.zeros}])
  nowEx B i := if Menu.tallied i then spilled B i else 0
  laterEx := spilled
  onceData := boundData
  once := once
  Format := once.Passes boundData
  code w u i t := (rows w u i t).code
  now w u i t := if Menu.tallied i then (rows w u i t).capped else 0
  later w u i t := (rows w u i t).capped
  squares := let l := model "wide" + 27649; 4096 * l * l
  keys := layerKeys
  onceKeys := onceKeys
  promised := promised
  naming _ := naming
/-- The masks fit the rules. -/
def fits : Bool := (List.range (layers + 1)).all fun i => ((kinds B i).all fun q => q.1.takes q.2.2 ∧ q.2.1.all fun t => q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell) ∧ (onceKinds i).all fun q => q.1.takes q.2
end KL.Sized
