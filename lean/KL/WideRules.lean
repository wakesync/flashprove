-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WideRules.lean: the rules of the frame others-5376 (functions/ints/wide.py), its one-time program and its format. -/
import KL.Wide
import KL.LlamaRules
namespace KL.Wide
open Finset Spec Ints Nemotron
open Llama (gA pA cA member position single Short atStart pastStart angle shares)

@[simps] def channel : Var := ⟨5375, 6⟩
@[simps] def hA : Var := ⟨3, 12⟩
@[simps] def expert : Var := ⟨255, 15⟩
@[simps] def groups : Var := ⟨143, 16⟩
@[simps] def yA : Var := ⟨1, 20⟩
@[simps] def partner : Var := ⟨1, 21⟩
@[simps] def normed : Var := ⟨81, 22⟩
@[simps] def lane : Var := ⟨31, 23⟩
@[simps] def apart (spans : ℕ) : Var := ⟨spans - 1, 24⟩
@[simps] def keysApart : Var := ⟨63, 25⟩
@[simps] def rank : Var := ⟨11, 27⟩
@[simps] def other : Var := ⟨11, 28⟩
@[simps] def leader : Var := ⟨1, 29⟩
@[simps] def block : Var := ⟨17, 30⟩
@[simps] def group : Var := ⟨7, 31⟩
@[simps] def shelf : Var := ⟨39, 32⟩
@[simps] def spot : Var := ⟨7, 33⟩
def naming (B : Batch) : Naming where
  name := (Llama.naming B).name
  axes := [(channel, "part d?"), (three, "three"), (two, "two"), (eight, "eight"), (planeAxis, "plane42"), (gA, "query"), (hA, "head0 head1"), (yA, "head2"), (partner, "partner"),
    (pA, "pair"), (cA, "c?"), (expert, "share expert*"), (groups, "block group"), (member, "neurons2 neurons3"), (normed, "normed"), (lane, "d4"), (apart B.longest, "spans_apart"),
    (apart 32, "spans_apart"), (keysApart, "keys_apart"), (rank, "rank"), (other, "other_rank"), (leader, "leader"), (block, "block"), (group, "group"), (shelf, "share shelf"),
    (shelf, "owner shelf"), (spot, "spot"), (gaugeAxis 2, "gauge2"), (gaugeAxis 3, "gauge3"), (position, "span pos"), (sideAxis, "side"), (cellAxis, "cell"), (endAxis, "end"), (pB, "column_pair"), (cB, "column_c?"), (anyCard, "card"), (B.listed, "listed_span*"), (B.own, "listed_span*"), (Axis.keyspan B, "keyspan"), (Axis.key, "key"), (Axis.tile B, "tile")] ++
    (List.range' 3 15).map fun n => (Axis.limb n, s!"limb{n}")
abbrev Q : List Var := [gA, hA, yA, pA, cA]
abbrev N : List Var := [block, group, member]
def index (v : Var) : Ex := .upTo (v.top + 1) fun k => .num k * is v k
def last : Ex := .sum lane (.tie (var channel) (shift 5344 lane))

variable (B : Batch) (i : ℕ)
def features (key : String) (code : Code) (f : Var) (table : String) (first : ℕ) : Ex := held i key (tok B [f, channel]) -
  ((1 - last) * code.rule f (cell i table (tok B [channel])) first + last * .upTo code.length fun j => is f j * .num (code.feature 1536 j))
def lineOf (features : Ex) (layer : ℕ) (key : String) (f : Var) (us : List Var) : Ex := (features * weight layer key (each (us ++ [f, channel]))).sums [f, channel]
def sumsOf (key : String) : Ex :=
  let y := lineOf (held (i - 1) "stream/features" (tok B [three, channel])) i key three Q
  if key = "q" then y else pastStart B * y + atStart B * weight i ("first_" ++ key) (each Q)
def norms (n : Ix) : Cell := cell i "norms" (B.token ++ [n])
def squaresOf (key : String) : Ex := let y := held i (key ++ "/sum") (tok B Q)
  (weight i ("words/" ++ key ++ "_together") (each [gA, hA, yA, normed]) * weight i ("words/" ++ key ++ "_weights") (each Q) * y * y).sums Q
def squaredOf (key : String) : Ex := .sum channel (held i key (tok B [channel]) * held i key (tok B [channel]))
def factors : Rules := let t := norms B i (.on [normed]); let root := t.number 0 51
  { bits := [(t, 277)]
    zero := [root * root + t.number 51 52 - (squaresOf B i "q" + squaresOf B i "k" + (is normed 80 * squaredOf B i "second_o/sums" + is normed 81 * squaredOf B i "second_down/sums")) -
        weight i "words/norms" [.num 0, .on [normed]], t.number 51 52 + t.number 103 52 - 2 * root,
      t.number 155 20 * (root + 1) + t.number 175 51 - weight i "words/norms" [.num 1, .on [normed]], t.number 175 51 + t.number 226 51 + 1 - (root + 1)] }
def turnedOf (key : String) (first : ℕ) : Ex :=
  let factor := Ex.sum normed (.tie (var normed) ((num first).add (radix [gA, hA, yA])) * (norms B i (.on [normed])).number 155 20)
  let y p := factor * held i (key ++ "/sum") (tok B [gA, hA, yA] ++ [p, .on [cA]])
  weight i ("words/" ++ key) (each [gA, hA, yA, cA]) * (angle B i "words/cos" [yA, cA] * y (.on [pA]) + angle B i "words/sin" [yA, cA] * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def queryTable : Tab := queries B i Q 31 (turnedOf B i "q" 0)
def keyTable : Tab := keys B i Q 31 (turnedOf B i "k" 40) (sumsOf B i "v")
def project : Rules := .all [(queryTable B i).own, (keyTable B i).own, {zero := [
  held i "q/sum" (tok B Q) - sumsOf B i "q", held i "k/sum" (tok B Q) - sumsOf B i "k", held i "v" (tok B Q) - ((keyTable B i).cell.number 39 15 - pow2 14)]}]
def scoreOf : Ex := let on := [gA, hA, partner, pA, cA]
  .sum partner (weight i "words/join" (each [hA, yA, partner]) * (triangle B * (held i "q" (tok B on) * held i "k" (earlier B on)).sums [pA, cA]).sums [B.span, Axis.keyspan B]) -
  (datum "distance" [Axis.tile B, apart B.longest] * .tie ((var keysApart).add (var Axis.key)) (shift 32 pos) * weight i "words/far" (each [apart B.longest, keysApart])).sums [apart B.longest, keysApart]
def outputOf (key : String) : Ex := ((held i "o/value" (tok B Q) + 128) * weight i key (each (channel :: Q))).sums Q
def onChannels (key : String) : Ex := held i key (tok B [channel])
def outputs : List Ex := [onChannels B i "second_o/sums" - outputOf B i "second_o",
  onChannels B i "middle" - (held (i - 1) "carry" (tok B []) * onChannels B (i - 1) "stream/x" + (norms B i (.num 80)).number 155 20 * outputOf B i "o")]

def sigmoidAt : Placed := ⟨sigmoid, 0, 10, 10⟩
def fineSigmoid : Placed := ⟨sigmoid.finer 8, 0, 12, 12⟩
def fineExp : Placed := ⟨exp.finer 18, 114, 11, 0⟩
def best : Ex := sigmoidAt.argument (shares B i)
def choice : Cell := cell i "choice" (tok B [])
def ranks (r : Ix) : Cell := cell i "ranks" (B.token ++ [r])
def nears (l r : Ix) : Cell := cell i "near" (B.token ++ [l, r])
def hot (key : String) (place v : Var) : Cell := cell i key (tok B [place, v])
def oneHot (key : String) (place v : Var) : Rules := {bits := [(hot B i key place v, 1)], zero := [.sum v ((hot B i key place v).plane 0) - 1]}
def innerTable : Tab := inner.inner B i (some (sigmoidAt.form (shares B i) share))
def lines : Tab := let t := cell i "lines" (tok B [expert]); let argument := fineExp.argument t
  tab t 252 [] ((256 * (best B i - held i "logits" t.ixs) + index expert - (choice B i).number 0 8 - argument) :: t.plane 155 * (pow2 40 - 1 - t.number 114 40) ::
    (256 * (best B i - wordOf i "words/lift") - (argument + fineSigmoid.argument t)) ::
    ((wordOf i "words/by_sigmoid" * fineSigmoid.form t (share.finer 8) + weight i "words/bonus" (each [expert])) * pow2 51 - (ranks B i (.num 11)).number 0 66 -
      (argument + t.number 186 66 - pow2 51 - pow2 65)) :: (fineSigmoid.rules t ++ fineExp.rules t))
def ranking : Rules :=
  let t := (lines B i).cell; let r := ranks B i (.on [rank]); let picked := (hot B i "picks" rank expert).plane 0; let power := held i "powers" t.ixs
  let level := t.number 24 16 + pow2 16 * (t.plane 40 + t.number 42 12 - t.plane 41 - t.number 54 12) - pow2 15 + pow2 30
  let margin := Ex.upTo 11 (fun o => .upTo (o + 1) (is rank ·) * ((ranks B i (.num o)).number 0 66 + 1)) + pow2 65; let past := 12 * pow2 66
  { bits := [(r, 284), (shares B i, 102), (choice B i, 8)]
    zero := (.sum expert (t.plane 155) - 1) :: (.sum rank picked - t.plane 251) ::
      (.sum expert (picked * (t.number 186 66 + past * (fineSigmoid.form t (share.finer 8) + pow2 12 * level))) - margin - past * (r.number 66 12 + pow2 12 * r.number 78 31)) ::
      (power - fineExp.form t (coarse.finer 18) * fineExp.form t (fine.finer 18)) :: (.sum expert (picked * power) - r.number 109 23) ::
      (held i "logits" t.ixs - (.sum channel (inner.innerX B i * weight i "router" (each [expert, channel])) + (weight i "words/bias" (each [expert]) - pow2 41))) :: sigmoidAt.rules (shares B i) }
def sharing : Rules :=
  let r := ranks B i (.on [rank]); let n := nears B i (.on [leader]) (.on [other]); let signed x := (ranks B i x).number 78 31 - pow2 30
  let upper := Ex.sum rank (.tie (var rank) (var leader) * signed (.on [rank])); let lower := signed (.on [other]); let either := 2 * n.plane 80 - n.plane 39 - n.plane 79
  let rule k := weight i "words/rule" [.num k, .on [rank]]; let total := r.number 172 56 + r.number 228 56 + 1
  let address := Ex.sum shelf ((hot B i "shelves" block shelf).plane 0 * (8 * index shelf)) + .sum spot ((hot B i "spots" block spot).plane 0 * index spot)
  { bits := [(n, 81)]
    zero := [pow2 39 + 50 * lower - 49 * upper - n.number 0 40, pow2 39 + 49 * lower - 50 * upper - n.number 40 40, either * (either - 1),
      rule 0 + rule 1 * r.number 66 12 + rule 2 * r.number 109 23 - r.number 132 24,
      rule 3 + rule 4 * .sum expert (held i "powers" (tok B [expert])) + rule 5 * .sum rank (r.number 132 24) +
        rule 6 * (.upTo 2 fun l => is rank l * .upTo (12 - l) fun k => (nears B i (.num l) (.num (l + k))).plane 80 * (ranks B i (.num (l + k))).number 109 23) - total,
      r.number 156 16 * total + (r.number 172 56 - pow2 32 * r.number 132 24),
      held i "block_shares" (tok B [block]) - .sum rank (weight i "words/serves" [.num 0, .on [block], .on [rank]] * r.number 156 16),
      319 - address - .sum rank (.sum expert ((hot B i "picks" rank expert).plane 0 * weight i "words/addresses" (each [block, rank, expert])))] }
/-- At the block's address in the pool. -/
def addressed (x : Ex) : Ex := .sum shelf ((hot B i "shelves" block shelf).plane 0 * .sum spot ((hot B i "spots" block spot).plane 0 * x))
def onNeurons (key : String) : Ex := held i key (B.token ++ [.on [block, group], .on [member]])
def bothOf (key : String) : Ex := lineOf (held i "inner/features" (tok B [two, channel])) i key two N +
  addressed B i (lineOf (held i "routed/features" (tok B [two, channel])) (poolOf i) ("routed_" ++ key) two [shelf, spot, group, member])
def neuronTable : Tab := neurons B i "" (.on [block, group]) (.on [member]) (onNeurons B i "gate_sums")
def endings : List Ex := let counted := weight i "words/loudness" [.on [block, group]] * onNeurons B i "h"
  [features B i "inner/features" codeFine two "inner" 40, features B i "routed/features" codeFine two "inner" 75,
  onNeurons B i "gate_sums" - bothOf B i "gate", onNeurons B i "u" - bothOf B i "up",
  onChannels B i "second_down/sums" - (onNeurons B i "h" * weight i "second_down" (each (channel :: N))).sums N,
  onChannels B i "end" - (wordOf i "words/keep" * onChannels B i "middle" + wordOf i "words/aside" * outputOf B i "second_o" +
    (norms B i (.num 81)).number 155 20 * (counted * weight i "down" (each (channel :: N))).sums N +
    (addressed B i (held i "block_shares" (tok B [block]) * counted * weight (poolOf i) "routed_down" (each [shelf, channel, spot, group, member]))).sums N)]
def router : Rules := .all [(lines B i).own, ranking B i, sharing B i, oneHot B i "picks" rank expert, oneHot B i "shelves" block shelf, oneHot B i "spots" block spot]
def layer : Rules := if i = 0 then (outer 0).outer B 0 "embedded" else .all [{zero := features B (i - 1) "stream/features" codeFinest three "stream" 3 :: outputs B i}, factors B i, project B i,
  attention B i [gA, hA, yA] [pA, cA] Q (scoreOf B i), inner.words B i "middle" 0, (innerTable B i).own, router B i, (neuronTable B i).own, {zero := endings B i}, (outer i).outer B i "end"]
def tables : List Tab := if i = 0 then [(outer 0).rest B 0 "embedded"] else [queryTable B i, keyTable B i, scoreTable B i [gA, hA, yA] (scoreOf B i),
  outputRest B i [gA, hA, yA] [pA, cA], innerTable B i, lines B i, neuronTable B i, (outer i).rest B i "end"]
def headInput : Ex := let t := (outer 48).stream B 48; onChannels B 48 "head/input" - ((1 - last) * (t.number 2 12 + t.plane 1 - 2049 - 1024) + 1024)

def bytes (key : String) (axes : List Var) (bits : ℕ) : Range := ⟨key, axes, -2 ^ (bits - 1), 2 ^ (bits - 1) - 1, if bits ≤ 16 then 0 else (bits + 6) / 7⟩
def words (key : String) (axes : List Var) (bits : ℕ) : Range := ⟨"words/" ++ key, axes, 0, 2 ^ bits - 1, if bits ≤ 16 then 0 else (bits + 6) / 7⟩
/-- The words that only the one-time proof reads. -/
def boundRanges : List Range := [words "roots" [eight, normed] 46, words "factors" [eight, normed] 20, words "largest" [eight, rank] 16, words "address" [eight, block, rank] 14, words "routed" [eight, block] 1,
  words "loudest" [eight, block] 40, words "peaks" [groups] 24, words "root" [eight] 14, single "peak" 22, single "middle" 56, single "end" 56, single "far_most" 38, words "flat" [eight] 1, single "h_length" 31,
  words "o_line" [eight] 16, words "second_o_line" [eight] 16, single "down_line" 28] ++ ["q", "k"].flatMap fun key => [words (key ++ "_least") Q 19, words (key ++ "_normed") [gA, hA, yA] 1,
    words (key ++ "_most") [gA, hA, yA] 44, words (key ++ "_reach") [gA, hA, yA] 40, words (key ++ "_length") [gA, hA, yA] 22]
def ranges : List Range := single "outer_eps" 90 :: single "gain" 44 :: single "outer_floor" 45 :: single "longest" 56 :: if i = 0 then [] else [
  bytes "q" (Q ++ [three, channel]) 8, bytes "k" (Q ++ [three, channel]) 8, bytes "v" (Q ++ [three, channel]) 8, bytes "first_k" Q 23, bytes "first_v" Q 23,
  bytes "o" (channel :: Q) 10, bytes "second_o" (channel :: Q) 10, bytes "gate" (N ++ [two, channel]) 8, bytes "up" (N ++ [two, channel]) 8,
  bytes "down" (channel :: N) 10, bytes "second_down" (channel :: N) 8, bytes "router" [expert, channel] 16,
  bytes "words/cos" [position, yA, cA] 14, bytes "words/sin" [position, yA, cA] 14, bytes "words/silu" [groups, three, planeAxis] 25, ⟨"words/times", [groups], 5, 95, 0⟩,
  words "silu_room" [groups, three] 53, words "norms" [eight, normed] 90, words "q_weights" Q 22, words "k_weights" Q 22, words "q_together" [gA, hA, yA, normed] 1,
  words "k_together" [gA, hA, yA, normed] 1, words "q" [gA, hA, yA, cA] 16, words "k" [gA, hA, yA, cA] 16, words "far" [apart 32, keysApart] 38, words "join" [hA, yA, partner] 22,
  words "o" [gA, hA, yA] 44, words "bias" [expert] 46, words "bonus" [expert] 22, words "rule" [eight, rank] 38, words "addresses" [block, rank, expert] 14,
  words "serves" [eight, block, rank] 1, words "loudness" [groups] 11, single "inner_eps" 90, single "inner_floor" 45, single "lift" 46, single "by_sigmoid" 22, single "keep" 22,
  single "aside" 22] ++ boundRanges ++ curveRanges "" groups ++ if i % 2 = 0 then [] else [single "routed_down_line" 28, bytes "routed_gate" [shelf, spot, group, member, two, channel] 8, bytes "routed_up" [shelf, spot, group, member, two, channel] 8,
    bytes "routed_down" [shelf, channel, spot, group, member] 10]
def caps : List Cap := if i = 0 then [] else (["q", "k", "v"].map fun key => ⟨key, Q, gaugeFinest, channel, 267459588981⟩) ++ ["gate", "up"].flatMap fun key =>
  ⟨key, N, gaugeFine, channel, 265271693962⟩ :: if i % 2 = 0 then [] else [⟨"routed_" ++ key, [shelf, spot, group, member], gaugeFine, channel, 265271693962⟩]
section
/-- The limbs lie on every card, if the cards can't share them. -/
def onCards (key : String) (v : Var) (a b : Ex) (bits : ℕ) : Room := atMost key [anyCard, v] a b bits
def single' (key : String) : Ex := wordOf i ("words/" ++ key)
def wordAt (key : String) (us : List Var) : Ex := weight i ("words/" ++ key) (each us)
def rowOf (key : String) (k : ℕ) (us : List Var) : Ex := weight i ("words/" ++ key) (.num k :: each us)
def heads : List Heads := if i = 0 then [] else ["q", "k"].map fun key => ⟨key, [gA, hA, yA], pA, cA, channel, key = "k", 242, 1 - wordAt i (key ++ "_normed") [gA, hA, yA]⟩
def floors (N : Ints.Norm) : List Room := atMost (N.name ++ "/floor") [] (single' i (N.name ++ "_floor")) (pow2 45) 49 :: if N.name = "outer" then [atMost "outer/floored" [] (single' i "outer_floor") (single' i "longest") 63] else []
def own (first : ℕ) (x : Ex) : Ex := .sum normed (.tie (var normed) ((num first).add (radix [gA, hA, yA])) * x)
def headRooms (key : String) (first : ℕ) : List Room := let H := [gA, hA, yA]
  let x := wordAt i key (H ++ [cA]); let b := wordAt i (key ++ "_normed") H; let most := wordAt i (key ++ "_most") H; let least := wordAt i (key ++ "_least") Q; let reach := wordAt i (key ++ "_reach") H; let T := own first (rowOf i "norms" 1 [normed])
  [atMost (key ++ "/least") Q (least * least) (own first (wordAt i (key ++ "_together") (H ++ [normed])) * wordAt i (key ++ "_weights") Q * 65536) 49, atMost (key ++ "/factor") (H ++ [cA]) ((1 - b) * x * own first (rowOf i "factors" 0 [normed])) (x * 256) 49,
   atMost (key ++ "/plain") (H ++ [cA]) ((1 - b) * x * 2056776192) (x * most) 63, atMost (key ++ "/most") Q (b * T * 256) (most * least) 112, atMost (key ++ "/normed") Q (b * x * T) (reach * least) 119,
   atMost (key ++ "/scale") (H ++ [cA]) (x * most * single' i "root" * 1449) (.num (32637 * 2 ^ 41)) 91, atMost (key ++ "/length") H (reach * single' i "root" + 1) ((wordAt i (key ++ "_length") H - 11 + 1) * pow2 23) 63]
def mark' (v : Var) (s p : ℤ) : Ex := rowOf i "rule" 0 [v] + rowOf i "rule" 1 [v] * .num s + rowOf i "rule" 2 [v] * .num p
def corner (s p : ℤ) : Room := let x k := rowOf i "rule" k [rank]
  onCards s!"share{s}/{p}" rank (mark' i rank s p * pow2 32) (rowOf i "largest" 0 [rank] * (x 3 + (x 4 + x 6 * (is rank 0 + is rank 1)) * .num p + x 5 * mark' i rank s p)) 119
def shareRooms : List Room := let x k := rowOf i "rule" k [rank]; let first k := weight i "words/rule" [.num k, .num 0]
  [onCards "mark" rank (mark' i rank 2048 8388608) (.num (2 ^ 24 - 1)) 63, onCards "total" rank (x 3 + (x 4 * 256 + x 6 * 12) * 8388608 + x 5 * .sum other (mark' i other 2048 8388608)) (.num (2 ^ 56 - 1)) 105,
   atMost "some" [rank] 1 (x 3 + x 4 + x 5 * (first 0 + first 2 * single' i "flat")) 84, corner i 0 0, corner i 0 8388608, corner i 2048 0, corner i 2048 8388608]
def lineRoom (key : String) (us sum : List Var) (x : Ex) : Room := atMost (key ++ "/line") us ((x * x).sums sum) (single' i (key ++ "_line") * single' i (key ++ "_line")) 63
def paired (key : String) : Ex := weight i ("words/" ++ key) [.on [block, group]]
def lineRooms : List Room := [lineRoom i "o" [channel] Q (weight i "o" (each (channel :: Q))), lineRoom i "second_o" [channel] Q (weight i "second_o" (each (channel :: Q))),
  lineRoom i "down" [channel] N (weight i "down" (each (channel :: N)) * paired i "loudness")] ++
  if i % 2 = 0 then [] else [lineRoom i "routed_down" [shelf, channel, spot] [group, member] (weight i "routed_down" (each [shelf, channel, spot, group, member]))]
def plainRooms : List Room := let w := single' i; let turn key := wordAt i key [position, yA, cA] * wordAt i key [position, yA, cA]; let H := [gA, hA, yA]; let root := rowOf i "roots" 0 [normed]
  let pair := paired i; let factor n := weight i "words/factors" [.num 0, .num n]; let o := 72 * w "peak"
  [onCards "roots" normed (root * root) (rowOf i "norms" 0 [normed]) 98, onCards "factors" normed (rowOf i "norms" 1 [normed] + 1) ((rowOf i "factors" 0 [normed] + 1) * (root + 1)) 91,
   atMost "turn" [position, yA, cA] (turn "cos" + turn "sin") (w "root" * w "root") 35, atMost "far" [apart 32, keysApart] (wordAt i "far" [apart 32, keysApart]) (w "far_most") 42,
   atMost "score" H (.sum partner (wordAt i "join" [hA, yA, partner] * (wordAt i "q_length" [gA, hA, partner] * wordAt i "k_length" [gA, hA, partner])) + w "far_most") (.num (2 ^ (topBits i - 1) - 256)) 70,
   atMost "output" H (wordAt i "o" H + 4236247040 + 1) (w "peak" * pow2 26) 56, atMost "peak" [] (w "peak") 32767 28, atMost "bias" [expert] (wordAt i "bias" [expert]) (pow2 42) 49, atMost "lift" [] (w "lift") (pow2 41) 56,
   atMost "grade" [expert] (w "by_sigmoid" * 2048 + wordAt i "bonus" [expert]) 16382 42, atMost "addresses" [block, rank, expert] (wordAt i "addresses" [block, rank, expert]) (rowOf i "address" 0 [block, rank]) 21,
   onCards "address" block (.sum rank (rowOf i "address" 0 [block, rank])) (rowOf i "routed" 0 [block] * 319) 21, atMost "peaks" [groups] (wordAt i "curve" [groups] * 7900000) ((wordAt i "peaks" [groups] - 1) * pow2 22 + 4194303) 49,
   atMost "h" [] (128 * (pair "peaks" * pair "peaks").sums [block, group]) (w "h_length" * w "h_length") 70,
   atMost "loudest" [block] (128 * .sum group (pair "loudness" * pair "loudness" * pair "peaks" * pair "peaks")) (rowOf i "loudest" 0 [block] * rowOf i "loudest" 0 [block]) 84,
   atMost "middle" [] (.num (2 ^ 24 * 221258) + 74 * factor 80 * w "o_line" * o) (w "middle") 84,
   atMost "end" [] (w "keep" * w "middle" + 74 * (w "aside" * w "second_o_line" * o + factor 81 * w "down_line" * w "h_length" +
     single' (poolOf i) "routed_down_line" * (rowOf i "serves" 0 [block, rank] * rowOf i "largest" 0 [rank] * rowOf i "loudest" 0 [block]).sums [block, rank])) (w "end") 98]
/-- Rooms under the words that bound what any text can reach (wide.py, state_bounds). -/
def bounds : List Room := if i = 0 then (outer 0).rooms 0 (.num (74 * 2 ^ 22)) ++ floors 0 (outer 0) else [plainRooms i, headRooms i "q" 0, headRooms i "k" 40, shareRooms i, lineRooms i,
  inner.rooms i (single' i "middle"), floors i inner, (outer i).rooms i (single' i "end"), floors i (outer i), curveRooms i "" groups, (heads i).flatMap (·.rooms i)].flatten
def zeros : List Ex := if i = 0 then [] else [siluRoom i "" groups, timesSet i "" groups, single' i "flat" * (single' i "by_sigmoid" + .sum expert (wordAt i "bonus" [expert]))] ++ curveZeros i "" groups ++ ["gate", "up"].flatMap fun key =>
  (rowOf i "routed" 0 [block] * weight i key (each (N ++ [two, channel]))) :: if i % 2 = 0 then [] else [weight i ("routed_" ++ key) (.num 39 :: .num 7 :: each [group, member, two, channel])]
end
def once : Rules := .all ((List.range 49).map fun i => .all ({zero := zeros i, within := (heads i).map (·.limbs i)} :: ((ranges i).map (·.rules i) ++ (caps i).map (·.rules i) ++ (bounds i).map (·.rules i))))
/-- What soundness needs of the weights. -/
def Format (w : Tensors) : Prop := ∀ i < 49, (∀ r ∈ ranges i, r.Holds (w i)) ∧ (i ≠ 0 → Short (w i) "" 143) ∧ ∀ q ∈ caps i, q.Holds (w i)

def body : Body where
  channel := channel
  probes := 49
  most := 2 ^ 22
  Format := once.Passes boundData
  out w u t c := if c < 5344 then (sixteenths ((stream w u 48 t).code c) + 3) / 8 else 1024
  probed w u i t c := sixteenths ((stream w u i t).code c)
  capped w u i t := if i = 0 then 0 else (stream w u (i - 1) t).capped
  outName := ⟨.cell, 48, "head/input"⟩
  probedName i := ⟨.cell, i, "stream/x"⟩
  cappedEx B i := if i = 0 then 0 else (outer (i - 1)).capped B (i - 1)
  data B := (⟨.data, 0, "distance"⟩, tops [Axis.tile B, apart B.longest], fun l => if l.getD 1 0 = tileRow (l.getD 0 0) - tileColumn (l.getD 0 0) then 1 else 0) :: tileData B
  tabs B := (List.range 49).flatMap (tables B)
  rules B := .all ({zero := [headInput B]} :: (List.range 49).map (layer B))
  onceData := boundData
  once := once
end KL.Wide
