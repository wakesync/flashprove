-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BroadBody.lean: the family wide on the class's rooms, with its one-time rules (functions/menu/ranges.py; after MenuIntsBody). -/
import KL.Broad
import KL.MenuIntsBody
namespace KL.Broad
open Finset Spec KL.Ints Nemotron
open Llama (pA cA member position)
open Sized (channel dense group told model capped halfRooms switched copy hashed)
open Wide (yA partner apart keysApart leader lane)
open Menu (Mask Family wide layers most)
variable [Reach] [Menu.Depth] (B : Batch) (i : ℕ)

/-! ## One-time rules at a model's sizes -/
abbrev normedKinds : List String := ["q", "k", "o", "down"]
def singles : List (String × ℕ) := [("outer_eps", 90), ("gain", 44), ("longest", 56), ("outer_floor", 34)] ++ if i = 0 then [] else [("still", 1), ("keep", 22), ("aside", 22), ("inner_eps", 90), ("inner_floor", 34), ("lift", 46), ("by_sigmoid", 22),
  ("root", 14), ("peak", 22), ("middle", 56), ("end", 56), ("cap", 44), ("inner_cap", 44), ("often", 16), ("head_sum", 24), ("far_most", 38), ("flat", 1), ("h_length", 31), ("loudest", 40), ("heads_root", 8), ("dense_root", 8),
  ("o_line", 16), ("second_o_line", 16), ("down_line", 28), ("routed_down_line", 28)] ++ normedKinds.flatMap fun k => [("plain_" ++ k, 20), (k ++ "_eps", 90), (k ++ "_target", 60), (k ++ "_root", 46), (k ++ "_factor", 20)]
@[simps] def run : Var := ⟨15, 180⟩
@[simps] def piece : Var := ⟨15, 181⟩
def bytes (key : String) (axes : List Var) (bits : ℕ) : Range := ⟨key, axes, -2 ^ (bits - 1), 2 ^ (bits - 1) - 1, 0⟩
def words (key : String) (axes : List Var) (bits : ℕ) : Range := ⟨"words/" ++ key, axes, 0, 2 ^ bits - 1, 0⟩
def single (key : String) : Ex := wordOf i ("words/" ++ key)
def wordAt (key : String) (us : List Var) : Ex := weight i ("words/" ++ key) (each us)
section
variable [Z : Shape]
def halfRanges (name : String) (under : List Var) (g : Var) : List Range := [bytes (name ++ "gate") (under ++ [g, member, two, channel]) 8, bytes (name ++ "up") (under ++ [g, member, two, channel]) 8, bytes (name ++ "down") (under ++ [channel, g, member]) 10,
  bytes ("words/" ++ name ++ "silu") [g, three, planeAxis] 25, words (name ++ "times") [g] 7, words (name ++ "loudness") [g] 11, words (name ++ "peaks") [g] 24] ++ (curveRanges name g).map ({ · with limbs := 0 })
def ranges : List Range := if i = 0 then [bytes "words/cos" [position, angles, yA, cA] 14, bytes "words/sin" [position, angles, yA, cA] 14, words "roots" [angles] 14, words "last" [run] 1] else [
  bytes "q" (Q ++ [three, channel]) 8, bytes "k" (Q ++ [three, channel]) 8, bytes "v" (Q ++ [three, channel]) 8, bytes "o" (channel :: Q) 10, bytes "second_o" (channel :: Q) 10, bytes "second_down" [channel, dense, member] 8,
  bytes "router" [expert, channel] 16, words "pick" [angles] 1, words "far" [apart Reach.spans, keysApart] 38, words "join" [hA, yA, partner] 22, words "o" H 44, words "bias" [expert] 46, words "bonus" [expert] 22,
  words "rule" [eight, rank] 38, words "largest" [rank] 16] ++ ["q", "k"].flatMap (fun k => [words k [hA, yA, cA] 16, words (k ++ "_weights") Q 22, words (k ++ "_together") [hA, yA, hB, yB] 1, words (k ++ "_least") Q 19,
    words (k ++ "_squared") H 1, words (k ++ "_most") H 44, words (k ++ "_reach") H 40, words (k ++ "_length") H 22]) ++ halfRanges "" [] dense ++ halfRanges "routed_" [expert] group
def firsts : List Range := [⟨"first_k", Q, -2 ^ 22, 2 ^ 22 - 1, 4⟩, ⟨"first_v", Q, -2 ^ 22, 2 ^ 22 - 1, 4⟩]
def heads : List Heads := ["q", "k"].map fun k => ⟨k, H, pA, cA, channel, k = "k", 1, 1 - wordAt i (k ++ "_squared") H⟩
/-- Heads.rest, with the word often. -/
def rest (q : Heads) : Ex := let y p c := held i (q.key ++ "/ints_gauge") (each (q.hs ++ [p, c, gaugeAxis 3, channel])); let s c := wordAt i q.key (q.hs ++ [c])
  q.rest i - s cA * s cB * q.times * (single i "often" - 1) * (y pA cA * y pB cB).sums [gaugeAxis 3, channel]
def reachRooms : List Room := (heads i).flatMap fun q => let on := H ++ [pA, cA, pB, cB]; [atMost (q.key ++ "/over") on (rest i q) (16 * q.reach i) 45, atMost (q.key ++ "/under") on (0 - rest i q) (16 * q.reach i) 45]
/-- 1, as the planner spells it. -/
def parities : Ex := .sum lane (.tie (var hA) ((var lane).add (var lane)) + .tie (var hA) ((shift 1 lane).add (var lane))) * (is yA 0 + is yA 1)
def headRooms (key : String) : List Room := let w := single i
  let x := wordAt i key [hA, yA, cA]; let b := wordAt i (key ++ "_squared") H; let most := wordAt i (key ++ "_most") H; let least := wordAt i (key ++ "_least") Q; let reach := wordAt i (key ++ "_reach") H; let T := w (key ++ "_target")
  [atMost (key ++ "/kind") H b (switch i key) 1,
   atMost (key ++ "/least") Q (least * least) (parities * wordAt i (key ++ "_together") [hA, yA, hA, yA] * wordAt i (key ++ "_weights") Q * 65536) 49,
   atMost (key ++ "/factor") [hA, yA, cA] ((1 - b) * x * w (key ++ "_factor")) (x * 256) 49, atMost (key ++ "/plain") [hA, yA, cA] ((1 - b) * x * w "head_sum" * 256) (x * most) 63,
   atMost (key ++ "/most") Q (b * T * 256) (most * least) 112, atMost (key ++ "/normed") Q (b * x * T) (reach * least) 119,
   atMost (key ++ "/scale") [hA, yA, cA] (x * most * w "root" * 1449) (.num (32637 * 2 ^ 41)) 91, atMost (key ++ "/length") H (reach * w "root" + 1) ((wordAt i (key ++ "_length") H - 11 + 1) * pow2 23) 63]
def rowOf (k : ℕ) (v : Var) : Ex := weight i "words/rule" [.num k, .on [v]]
def marked (v : Var) (s p : ℤ) : Ex := rowOf i 0 v + rowOf i 1 v * .num s + rowOf i 2 v * .num p
def corner (s p : ℤ) : Room := let x k := rowOf i k rank
  atMost s!"share{s}/{p}" [rank] (marked i rank s p * pow2 32) (wordAt i "largest" [rank] * (x 3 + (x 4 + x 6 * (is rank 0 + is rank 1)) * .num p + x 5 * marked i rank s p)) 119
def peaks (name : String) (g : Var) (loud longest : Ex) : List Room := Sized.siluRoom i name g :: halfRooms i name g ++
  [atMost (name ++ "peaks") [g] (onGroup i name g "curve" * 7900000) ((onGroup i name g "peaks" - 1) * pow2 22 + 4194303) 49, atMost (name ++ "loud") [] (128 * .sum g (loud * loud)) (longest * longest) 84]
def shareRooms : List Room := let w := single i; let x k := rowOf i k rank; let first k := weight i "words/rule" [.num k, .num 0]
  [atMost "bias" [expert] (wordAt i "bias" [expert]) (pow2 42) 49, atMost "lift" [] (w "lift") (pow2 41) 56, atMost "grade" [expert] (w "by_sigmoid" * 2048 + wordAt i "bonus" [expert]) 16382 42,
   atMost "mark" [rank] (marked i rank 2048 8388608) (.num (2 ^ 24 - 1)) 63, atMost "total" [rank] (x 3 + (x 4 * .sum expert 1 + x 6 * 8) * 8388608 + x 5 * .sum other (marked i other 2048 8388608)) (.num (2 ^ 56 - 1)) 105,
   atMost "some" [rank] 1 (x 3 + x 4 + x 5 * (first 0 + first 2 * w "flat")) 84, corner i 0 0, corner i 0 8388608, corner i 2048 0, corner i 2048 8388608,
   atMost "logit" [] ((.num (16 * Z.aim.near) + 2 * model "wide") * model "wide" * 32768) (.num (2 ^ 40 - 256)) 40, atMost "ranks" [] 8 (.sum expert 1) 9] ++
  peaks i "routed_" group (onGroup i "routed_" group "loudness" * onGroup i "routed_" group "peaks") (w "loudest")
def lineRoom (key : String) (us sum : List Var) (x : Ex) : Room := atMost (key ++ "/line") us ((x * x).sums sum) (single i (key ++ "_line") * single i (key ++ "_line")) 63
/-- What a further norm needs. -/
def normRooms (key : String) : List Room := let w := single i; let root := w (key ++ "_root"); let eps := w (key ++ "_eps")
  let long (most : Ex) (holds : ℤ) (bits : ℕ) := [atMost (key ++ "/digits") [] most (.num holds) bits, atMost (key ++ "/squares") [] (model "wide" * model "wide" * most * most + eps) (.num (4 ^ 51 - 1)) 102]
  [atMost (key ++ "/eps") [] (root * root) eps 98, atMost (key ++ "/ratio") [] (w (key ++ "_target") + 1) ((w (key ++ "_factor") + 1) * (root + 1)) 91] ++
  if key = "o" then long (w "second_o_line" * (w "heads_root" * w "peak")) 547599908735 40 else if key = "down" then long (128 * w "dense_root" * w "h_length") 140185576636287 48 else []
def bounds : List Room := let w := single i; let on := wordAt i
  atMost "outer/floored" [] (w "outer_floor") (w "longest") 63 :: if i = 0 then let us := [position, angles, yA, cA]; let turn key := on key us * on key us
    atMost "turn" us (turn "cos" + turn "sin") (on "roots" [angles] * on "roots" [angles]) 28 :: (outer 0).rooms 0 (.num most * model "wide") else
  let squares (length strays : ℤ) := let l := model "half_root" + .num length; l * l + .num strays * .sum channel 1
  let o := w "heads_root" * w "peak"
  [atMost "cap" [] (w "cap" * squares (Z.aim.far + 2) 9770) (.num ((7900000 * 1024) ^ 2)) 66, atMost "often" [] (squares (Z.aim.far + 2) 9770 + pow2 23) (w "often" * pow2 20) 60,
   atMost "head_sum" [] (w "cap" * (squares (Z.aim.far + 2) 9770 + pow2 23)) (w "head_sum" * w "head_sum" * pow2 20) 80, atMost "inner_cap" [] (w "inner_cap" * (squares (Z.aim.near + 2) 225 + pow2 23)) (.num ((7900000 * 1024) ^ 2)) 66,
   atMost "root" [] (.sum angles (on "pick" [angles] * wordAt 0 "roots" [angles]) + w "still") (w "root") 14, atMost "far" [apart Reach.spans, keysApart] (on "far" [apart Reach.spans, keysApart]) (w "far_most") 42,
   atMost "score" H (.sum partner (on "join" [hA, yA, partner] * (on "q_length" [hA, partner] * on "k_length" [hA, partner])) + w "far_most") (.num (2 ^ 34 - 256)) 70,
   atMost "output" H (on "o" H + .num slack + 1) (w "peak" * pow2 (26 + Reach.more)) 56, atMost "peak" [] (w "peak") 32767 28,
   atMost "heads_root" [] (.sum hA 256) (w "heads_root" * w "heads_root") 16, atMost "dense_root" [] (.sum dense 128) (w "dense_root" * w "dense_root") 16,
   atMost "middle" [] ((.num (16 * Z.aim.far) + model "wide") * pow2 24 + model "wide" * w "o_factor" * w "o_line" * o) (w "middle") 84,
   atMost "end" [] (w "keep" * w "middle" + model "wide" * (switch i "o" * w "aside" * w "second_o_line" * o + w "down_factor" * w "down_line" * w "h_length" +
     switch i "experts" * w "routed_down_line" * .sum rank (on "largest" [rank]) * w "loudest")) (w "end") 98,
   atMost "middle/digits" [] (w "middle") 140185576636287 48, atMost "end/digits" [] (w "end") 35887507618889599 56, atMost "first" [] (pow2 22) (w "head_sum") 24, atMost "excess" [] (w "head_sum") 8257120 24] ++ Sized.floors i "words/o" H (power 0) ++ normedKinds.map (fun k => atMost (k ++ "/number") [] (w ("plain_" ++ k)) (w (k ++ "_factor")) 20) ++
  headRooms i "q" ++ headRooms i "k" ++ inner.rooms i (w "middle") ++ (outer i).rooms i (w "end") ++ peaks i "" dense (onGroup i "" dense "peaks") (w "h_length")
def blockRooms : List Room := lineRoom i "o" [channel] Q (weight i "o" (each (channel :: Q))) :: lineRoom i "down" [channel] [dense, member] (weight i "down" (each [channel, dense, member]) * wordAt i "loudness" [dense]) :: reachRooms i
def blockOnce : Rules := .all ({zero := (.sum angles (wordAt i "pick" [angles]) + single i "still" - 1) :: curveZeros i "" dense, within := (heads i).map (·.limbs i)} :: firsts.map (·.rules i) ++
  ["q", "k", "v"].map (capped i 1 "words/cap" gaugeFinest Q) ++ ["gate", "up"].map (capped i 1 "words/inner_cap" gaugeFine [dense, member]) ++ (blockRooms i).map (·.rules i))
def secondLine : Room := lineRoom i "second_o" [channel] Q (weight i "second_o" (each (channel :: Q)))
def routedLine : Room := lineRoom i "routed_down" [expert, channel] [group, member] (weight i "routed_down" (each [expert, channel, group, member]))
def routedOnce : Rules := .all ({zero := single i "flat" * (single i "by_sigmoid" + .sum expert (wordAt i "bonus" [expert])) :: curveZeros i "routed_" group} :: switched i (awake i) [routedLine i] ::
  ["routed_gate", "routed_up"].map (capped i 1 "words/inner_cap" gaugeFine [expert, group, member]))
def promisedWhole : Rules := ⟨[], [], [honest ⟨.cell, i, "q"⟩ (tok B Q) 15, honest ⟨.cell, i, "k"⟩ (tok B Q) 15, honest ⟨.cell, i, "h"⟩ (tok B [dense, member]) 23]⟩
def promisedPart : Rules := ⟨[], [], [honest ⟨.cell, i, "routed_h"⟩ (tok B [chosen, group, member]) 23]⟩
end
def normKeys : List String := normedKinds.flatMap fun k => [k ++ "/roots", k ++ "/factors"]
def rankKeys : List String := ["lines", "ranks", "shares", "near", "picks", "logits", "powers", "given"]
def layerKeys : List String := Sized.layerKeys ++ (normKeys ++ (rankKeys ++ ["second_o/sums", "second_down/sums"]))

/-! ## On the rooms -/
section
attribute [local instance] rooms
def headMask : Mask := ⟨0, "mask/wide_head0", hA, 2⟩
def denseMask : Mask := ⟨i, "mask/wide/dense", dense, 1⟩
def groupMask : Mask := ⟨0, "mask/wide_group", group, 1⟩
def expertMask : Mask := ⟨0, "mask/wide_expert", expert, 8⟩
def chosenMask : Mask := ⟨i, "mask/wide/chosen", chosen, 1⟩
end
@[reducible] def shape (w : Tensors) : Shape :=
  {c := wide.live w - 1, g := 0, h := 0, n := (denseMask i).live w - 1, r := groupMask.live w - 1, p := headMask.live w - 1, e := expertMask.live w - 1, k := (chosenMask i).live w - 1, aim := .of Menu.Depth.aim}
def stores : List String := Sized.stores ++ ["logits", "powers", "given", "second_o/sums", "second_down/sums"]
/-- The other head has the same mask. -/
def under (ms : List Mask) (g : Ex) : Masks := ⟨ms.flatMap fun m => (m.axis, m.name) :: if m = headMask then [(@hB rooms, m.name)] else [], g, fun n => n.kind = .cell ∧ n.key ∈ stores⟩
def whole : List Mask := wide :: if i = 0 then [] else [headMask, denseMask i]
def part : List Mask := [wide, expertMask, groupMask, chosenMask i]
@[reducible] def aimed : Shape := (Aim.of Menu.Depth.aim).rooms
section
attribute [local instance] aimed
/-- Each kind with its tables and rules. -/
def kinds : List (Masks × List Tab × Rules) := (under (whole i) (awake i), tables B i, layer B i) :: if i = 0 then [] else
  (under [wide] (switch i "plain"), [inner.inner B i none], (inner.inner B i none).own) :: (under (part i) (switch i "experts"), [routedInner B i, lines B i, routedTable B i], routing B i) ::
  normedKinds.map fun k => (under (whole i) (switch i k), [], further B i k)
def onceKinds : List (Masks × Rules) := (under (whole i) 1, switched i (awake i) (bounds i)) :: if i = 0 then [] else
  [(under (whole i) (awake i), blockOnce i), (under (part i) (switch i "experts"), routedOnce i), (under (part i) 1, switched i (switch i "experts") (shareRooms i)), (under (whole i) (switch i "o"), switched i (awake i) [secondLine i]),
    (under (whole i) 1, .all (copy i "silu" [dense, three, planeAxis] 4 (pow2 24) :: ["q", "k"].flatMap fun k => [copy i k [hA, yA, cA] 3 0, copy i (k ++ "_weights") Q 4 0, copy i (k ++ "_least") Q 3 0])),
    (under (part i) 1, copy i "routed_silu" [group, three, planeAxis] 4 (pow2 24))]
end
section
attribute [local instance] rooms
def inBlock (k : String) : Ex := switch i k - switch i k * switch i "block"
/-- One run of 512 live channels ends with the constant ones. A further norm is on only in a block, and then has no plain number. -/
def ties : Rules := if i = 0 then {zero := [weight 0 "live/last" [.on [run, piece, lane]] - wordAt 0 "last" [run] * is piece 15, awake 0 * (.sum run (.leaf wide.name [.on [run, piece, lane]] * wordAt 0 "last" [run]) - 1)]}
  else .all (normedKinds.map fun k => .all [{zero := [inBlock i k, switch i k * single i ("plain_" ++ k)]}, switched i (switch i k) (normRooms i k)])
def onceAt : Rules := .all (ties i :: (singles i).map (told i) ++ (ranges i).map (·.rules i) ++ (onceKinds i).map fun q => q.1.rules q.2)
def once : Rules := .all ((List.range (layers + 1)).map onceAt)
def onceData : Data := boundData
def onceKeys : List String := (((onceAt 0).names ++ (onceAt 1).names).filterMap fun n => if n.kind = .cell then some n.key else none).eraseDups
def promised : Rules := .all ((if i = 0 then {} else .all [promisedWhole B i, promisedPart B i, {zero := normedKinds.flatMap fun k => inBlock i k :: (hashed (@further aimed B i k)).map fun t => let x := Ex.leaf t.cell.table (.on [⟨t.width - 1, 94⟩] :: t.cell.ixs); x - x * switch i "block"}]) :: (kinds B i).map fun q => {zero := (hashed q.2.2).flatMap q.1.zeros})
def spilled : Ex := awake i * (outer i).capped B i
def headForm : Menu.Form := (-2049, 0 :: 1 :: (List.range 12).map (2 ^ ·))
def headOf : Ex := (1 - last) * headForm.on (Menu.stream B layers) + last * 1024
end
def rows (w : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Ints.Row
  | 0, t => start (Z := shape 0 w) (w 0) (u t)
  | i + 1, t => step (Z := shape (i + 1) w) (w 0) (w (i + 1)) (rows w u i) t
/-- Untrusted. Stores share their names with those of ints, which come first. -/
def naming : Naming where
  name n := let at' := if n.layer = 0 then "start/" else s!"layer{n.layer - 1}/"; let key := n.key.replace "words/" ""
    if n.kind = .weight ∨ n.key.endsWith "ints_gauge" then if (singles 1).any (n.key = "words/" ++ ·.1) ∨ n.key = "live/last" then none
      else some (if n.layer = 0 ∧ ¬ key.startsWith "ints/" then "model/wide/" ++ key.replace "roots" "root" else at' ++ "wide/" ++ key.replace "ints/" "" ++ if n.key ∈ ["words/q", "words/k", "words/o"] then "/word" else "", 0)
    else if key ∉ layerKeys then some ("advice/" ++ key, 0) else if key = "given" then some (at' ++ "wide/shares", 0) else if key ∈ ["at_top", "picks", "lines"] ∨ key ∈ stores ∧ key ∉ Sized.stores then some (at' ++ key, 0)
    else if key ∈ stores ∨ key ∈ ["scores", "neurons", "routed_neurons"] then some (at' ++ key, Menu.Depth.ints.toNat) else some (at' ++ "wide/" ++ key, 0)
  axes := let _ := rooms; [(hA, "wide_head0 head1"), (yA, "head2"), (hB, "other_wide_head0 other_head1"), (hB, "wide_head0 head1"), (yB, "other_head2"), (yB, "head2"), (partner, "partner"), (partner, "head2"), (angles, "angles"), (apart Reach.spans, "spans_apart"), (keysApart, "keys_apart"),
    (rank, "wide_rank"), (chosen, "wide_rank"), (other, "other_rank"), (leader, "leader"), (eight, "eight"), (dense, "wide_dense wide_dense_groups"), (group, "wide_group"), (groups, "wide_group"), (run, "d0"), (run, "all")] ++
    [expert, every].flatMap (fun v => [(v, "wide_expert share"), (v, "wide_expert owner")]) ++ if Menu.Depth.ints then [] else Sized.naming.axes
def family : Family where
  name := "wide"
  whole := "block"
  parts := ("block", ["plain", "experts"]) :: normedKinds.map fun k => (k, [k])
  masks i := if i = 0 then [headMask, groupMask, expertMask] else [denseMask i, chosenMask i]
  needs i := (whole i).map ("block", ·) ++ (part i).tail.map ("experts", ·)
  x := (-16391, (List.range 14).map fun k => 2 ^ (k + 1))
  features := codeFinest.map fun q => (q.1, [0, 0, 0] ++ q.2)
  fixed := some ("live/last", [48, 48, 56])
  head := [(0, [])]
  data := data
  tabs B i := (kinds B i).flatMap fun q => q.2.1.map q.1.tab
  rules B i := .all ((kinds B i).map fun q => .all [q.1.rules q.2.2, {zero := q.2.1.flatMap q.1.zeros}])
  nowEx B i := if Menu.tallied i then spilled B i else 0
  laterEx := spilled
  onceData := onceData
  once := once
  Format := once.Passes onceData
  code w u i t := (rows w u i t).code
  now w u i t := if Menu.tallied i then (rows w u i t).capped else 0
  later w u i t := (rows w u i t).capped
  squares := let l := model "wide" + .num (2 * aimed.aim.far + 1); 4096 * (l * l + pow2 25)
  keys := layerKeys
  onceKeys := onceKeys
  promised := promised
  naming _ := naming
  ownHead := some headOf
  headAt w code c := if w 0 "live/last" [c] = 1 then 1024 else headForm.of (code c)
/-- The masks fit the rules. -/
def fits : Bool := (List.range (layers + 1)).all fun i => ((kinds B i).all fun q => q.1.takes q.2.2 ∧ q.2.1.all fun t => q.1.under t ∧ ∀ m ∈ t.cell.table :: t.inner, m.kind = .cell) ∧ (onceKinds i).all fun q => q.1.takes q.2
end KL.Broad
