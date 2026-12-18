-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelRules.lean: the rules of the two ends and the safeguard (functions/ends/rules.py, safeguard.py; plan/moves/clients.py), and the branch that a model makes. -/
import KL.Model
namespace KL.Ends.Model
open Spec
variable (S : Model)
abbrev card : Var := ⟨S.cards - 1, 0⟩
abbrev slot : Var := ⟨S.slots - 1, 1⟩
abbrev row (n : ℕ := 40) : Var := ⟨S.rows - 1, n⟩
abbrev few (n : ℕ) : Var := ⟨n - 1, 43⟩
abbrev word : Var := ⟨S.lines - 1, 44⟩
abbrev channel : Var := ⟨S.channels - 1, 45⟩
abbrev input : Var := ⟨S.inputs - 1, 45⟩
abbrev step : Var := ⟨S.question + 1, 46⟩
abbrev stepRule : Var := ⟨S.question - 1, 47⟩
abbrev two : Var := ⟨1, 48⟩
abbrev pattern : Var := ⟨S.patterns - 1, 49⟩
abbrev state : Var := ⟨63, 50⟩
abbrev flag : Var := ⟨S.flags - 1, 51⟩
abbrev line : Var := ⟨(S.body.probes + S.spare + 8) / 8 * 8 - 1, 52⟩
abbrev which : Var := ⟨S.many - 1, 193⟩
abbrev limb (n : ℕ) : Var := ⟨n - 1, 53⟩
variable (K : ℕ × ℕ × ℕ)
abbrev part : Var := ⟨K.1 - 1, 54⟩
abbrev block : Var := ⟨K.2.1 - 1, 55⟩
abbrev entry : Var := ⟨K.2.2 - 1, 56⟩
abbrev lane : Var := ⟨31, 57⟩
abbrev digits : List Var := [part K, block K, entry K, lane]
abbrev cell (key : String) (n : ℕ := 0) : Nm := ⟨.cell, n, key⟩
abbrev datum (key : String) (n : ℕ := 0) : Nm := ⟨.data, n, key⟩
abbrev power (n : ℕ) : Ex := .num (2 ^ n)
abbrev is (v : Var) (n : ℕ) : Ex := .tie (var v) (num n)
/-- A table's entry at row p of the slot. -/
abbrev rowCell (key : String) (p : ℕ) (more : List Ix := []) (n : ℕ := 0) : Cell := ⟨cell key n, .on [S.card] :: .on [S.slot] :: .on [S.row p] :: more⟩
abbrev stored (n : Nm) (more : List Ix) : Ex := .leaf n (.on [S.card] :: .on [S.slot] :: .on [S.row] :: more)
/-- A hashed number. -/
def lay (t : Cell) (width : ℕ) (a : Ex) : Rules := { zero := [t.number 0 width - a], bits := [(t, width)] }

/-! ## Tokens -/
def digitOn (key : String) (v : Var) : Ex := if v.top = 0 then 1 else (S.rowCell key 40 [.on [v]]).plane 0
def digitRules (key : String) (v : Var) : Rules := if v.top = 0 then {} else { zero := [.sum v (S.digitOn key v) - 1], bits := [(S.rowCell key 40 [.on [v]], 1)] }
def counting (v : Var) (a : Ex) : Ex := .sum v (.leaf (datum "ends/range" v.top) [.on [v]] * a)
def hotRules (k0 k1 k2 k3 : String) : Rules := .all [S.digitRules k0 (part K), S.digitRules k1 (block K), S.digitRules k2 (entry K), S.digitRules k3 lane]
def spelled (k0 k1 k2 k3 : String) : Ex := .num (K.2.1 * K.2.2 * 32 : ℕ) * counting (part K) (S.digitOn k0 (part K)) + .num (K.2.2 * 32 : ℕ) * counting (block K) (S.digitOn k1 (block K)) +
  32 * counting (entry K) (S.digitOn k2 (entry K)) + counting lane (S.digitOn k3 lane)
def picking (k0 k1 k2 k3 : String) (a : Ix → Ex) : Ex := .sums (digits K) (S.digitOn k0 (part K) * S.digitOn k1 (block K) * S.digitOn k2 (entry K) * S.digitOn k3 lane * a (.on (digits K)))
abbrev token := S.spelled S.byCard "token0" "token1" "token2" "token3"
abbrev next := S.spelled S.cut "next0" "next1" "next2" "next3"
abbrev atToken := S.picking S.byCard "token0" "token1" "token2" "token3"
abbrev atNext := S.picking S.cut "next0" "next1" "next2" "next3"
abbrev weight (key : String) (v : Ix) : Ex := .leaf ⟨.weight, 0, key⟩ [v, .on [S.channel]]
abbrev headLine (v : Ix) : Ex := .leaf ⟨.weight, 0, "head/lines"⟩ [v, .on [S.input]]
def lost (v : Ix) : Ex := if S.used < S.vocabulary then .leaf (datum "ends/lacking") [v] else if S.framed then power (S.width - 1) * .leaf ⟨.weight, 0, "head/unused"⟩ [v] else 0
def gaining (a : Ex) : Ex := if S.gained then .leaf ⟨.weight, 0, "model/gain"⟩ [.num 0] * a else a
@[simp] theorem val_gaining (a W e) : (S.gaining a).val W e = S.gain W.weights * a.val W e := by unfold gaining gain; split; exacts [rfl, (one_mul _).symm]
@[simp] theorem names_gaining (a k i) : cell k i ∈ (S.gaining a).names ↔ cell k i ∈ a.names := by unfold gaining; split; exacts [List.mem_cons.trans (or_iff_right nofun), .rfl]
def ones (t : Cell) (f n : ℕ) : Ex := t.form f (.replicate n 1)
/-- A table of the curve (functions/gained/capped.py), with its stored slope and lever. -/
structure Bend where
  (t : Cell) (slope lever : String)
namespace Bend
open Bent
variable (b : Bend)
abbrev kept (key : String) : Ex := .leaf (cell key b.t.table.layer) b.t.ixs
abbrev pick (l : List ℤ) : Ex := .num (l.headD 0) + b.t.form 36 (laid l)
def own (a : Ex) : Rules := let t := b.t
  { zero := (t.form 36 markers * (t.form 36 markers - 1) :: runs.map fun q => (1 - t.plane (36 + q.1)) * ones t (36 + q.1 + 1) q.2) ++
      ([23, 24, 25, 26].map (fun w => t.form 36 (ofWidth w) * ones t w (36 - w)) ++ [power 14 * b.pick starts + t.number 0 36 - a]), bits := [(t, 51)] }
def rules (a : Ex) : Rules := .all [b.own a, { zero := [b.kept b.slope - b.pick slopes, b.kept b.lever - (b.t.form 36 inner + b.t.number 14 12)] }]
def value : Ex := b.kept b.slope * b.kept b.lever + b.pick lifts
end Bend
abbrev capWord : Ex := .leaf ⟨.weight, 0, "model/capped"⟩ [.num 0]
def flat (a : Ex) : Ex := if S.bent then (1 - capWord) * a else a
def bowed (b : Bend) (a : Ex) : Ex := if S.bent then a + capWord * S.gaining b.value else a
abbrev raw (line : Ex) : Ex := .sum S.input (S.stored S.body.outName [.on [S.input]] * line)
abbrev ownLine : Ex := S.stored (cell "own_line") [.on [S.input]]
abbrev ownBend : Bend := ⟨S.rowCell "head/chosen/table" 40, "head/chosen/slope", "head/chosen/lever"⟩
abbrev clearBend : Bend := ⟨S.rowCell "head/clear/table" 40, "head/clear/slope", "head/clear/lever"⟩
def rowBend (b : Bend) (line : Ex) : Rules := .all [b.rules (capWord * S.raw line), { zero := [b.t.plane 51], bits := [(b.t, 52)] }]
def logit (v : Ix) : Ex := S.flat (S.gaining (S.raw (S.headLine v))) - S.lost v
def chosen : Ex := S.bowed S.ownBend (S.flat (S.gaining (S.raw S.ownLine))) - S.atNext S.lost
def tokenRules : Rules := .all [S.hotRules S.byCard "token0" "token1" "token2" "token3", S.hotRules S.cut "next0" "next1" "next2" "next3",
  { zero := [S.stored embedded [.on [S.channel]] - S.atToken (S.weight "embedding/lines"), S.stored (cell "own_line") [.on [S.input]] - S.atNext S.headLine] }]

/-! ## The safeguard. A tensor on rows takes the name of the row's axis. -/
abbrev words (l c : Ix) : Ex := .leaf ⟨.guard, 0, "safeguard/words"⟩ [l, c]
def figureEx (j : ℕ) : Ex := .total ((List.range 5).map fun i => power (16 * i) * words (.num (S.body.probes + S.spare)) (.num (5 * j + i)))
def numberEx (j : ℕ) : Ex := S.figureEx (S.shelf j)
/-- One for each probe. -/
def figures (first : ℕ) : Ex := if S.many = 1 then S.figureEx first else
  .sum (limb 5) (.total ((List.range 5).map fun i => is (limb 5) i * power (16 * i)) * .sum S.channel (words (.num (S.body.probes + S.spare)) (.on [S.channel]) * .leaf (datum "ends/figures" first) [.on [S.which, limb 5], .on [S.channel]]))
/-- 1 on these probes. -/
def among (P : ℕ → Bool) (listed := false) : Ex := if (∀ j < S.many, P j) ∧ ¬(listed ∧ 1 < S.many ∧ S.many < 4) then 1 else .total (((List.range S.many).filter P).map (is S.which))
def byKind {α} [DecidableEq α] (kind : ℕ → α) (f : α → Ex) (listed := false) : Ex := .total (((List.range S.many).map kind).dedup.map fun k => S.among (kind · = k) listed * f k)
abbrev spanAt (n : ℕ) : Var := ⟨S.spans - 1, n⟩
abbrev placeAt (n : ℕ) : Var := ⟨31, n⟩
/-- A tensor on the span of row p and the place in it. -/
def atRow (p n : ℕ) (a : Var → Var → Ex) : Ex := .sums [S.spanAt n, placeAt (n + 1)] (.tie (var (S.row p)) (radix [S.spanAt n, placeAt (n + 1)]) * a (S.spanAt n) (placeAt (n + 1)))
/-- A tensor on positions, at the row's position in its request. -/
def byPosition (p : ℕ) (a : List Var → Ex) : Ex := if S.packed then S.atRow p 60 fun u v => .sum (S.spanAt 64) (S.reads "layout/depth" u (S.spanAt 64) * a [S.spanAt 64, v]) else a [S.row p]
abbrev ownerAt (n : ℕ) : Var := ⟨S.owners - 1, n⟩
abbrev heldAt (n : ℕ) : Var := ⟨S.spans / S.owners - 1, n⟩
/-- A tensor on the card that holds row p of a spread request, the span there and the place in it. -/
def onCard (p n : ℕ) (a : Var → Var → Var → Ex) : Ex := let vs := [S.ownerAt n, S.heldAt (n + 1), placeAt (n + 2)]
  .sums vs (.tie (var (S.row p)) (radix vs) * a (S.ownerAt n) (S.heldAt (n + 1)) (placeAt (n + 2)))
/-- Row 41 lies so far back on the same card, or at the end of the card before. -/
def behind (lag p : ℕ) : Ex := S.onCard p 70 fun c u i => S.onCard 41 73 fun c' u' i' =>
  .tie (var c) (var c') * .leaf (datum "ends/back" lag) [.on [u, i], .on [u', i']] * .leaf (datum "ends/inside" lag) [.on [u, i]] +
    .leaf (datum "ends/before") [.on [c], .on [c']] * is u 0 * is u' u'.top * .leaf (datum "ends/across" lag) [.on [i], .on [i']]
def back (lag : ℕ) (a : ℕ → Ex) (p : ℕ := 40) : Ex := .sum (S.row 41)
  ((if S.spread then S.behind lag p else .leaf (datum "ends/back" lag) [.on [S.row p], .on [S.row 41]] * S.byPosition p (.leaf (datum "ends/inside" lag) [.on ·])) * a 41)
def together : Ex := S.atRow 40 60 fun u _ => S.atRow 42 62 fun v _ => .sum (S.spanAt 64) (S.reads "layout/first" u (S.spanAt 64) * S.reads "layout/first" v (S.spanAt 64))
/-- The sum over the rows of the request. -/
def overRows (a : ℕ → Ex) : Ex := .sum (S.row 42) (if S.packed then S.together * a 42 else a 42)
abbrev mark (k : ℕ) (p : ℕ := 40) : Ex := (S.rowCell "safeguard/marks" p [.num k]).plane 0
def closing (p : ℕ := 40) : Ex := if S.question = 0 then 0 else S.mark S.question p
def asked : Ex := .total ((List.range S.question).map fun k => S.numberEx (2 + k) * S.mark (k + 1))
def byRule (f : ℕ → Ex) : Ex := .total ((List.range S.question).map fun k => is S.stepRule k * f k)
abbrev judged (p : ℕ := 40) : Ex := (S.rowCell "safeguard/judged" p [.num 1]).plane 0
/-- The shut row has neither the question's last mark nor a judged token. -/
def shutting : List Ex := if S.shut = 0 then [] else [S.byPosition 40 (fun l => .tie (radix l) (num S.shut)) * (S.closing + S.judged)]
def markRules : Rules := .all [lay ⟨cell "safeguard/words", [.on [S.line], .on [S.which, S.channel]]⟩ 16 (words (.on [S.line]) (.on [S.which, S.channel]) + 32896),
  { zero := [S.byRule (fun k => S.mark (k + 1)) + is S.stepRule 0 * S.mark 0 - S.back 1 (fun p => S.byRule (S.mark · p)) - S.byPosition 40 (fun l => .tie (radix l) (num 0)) * is S.stepRule 0]
    bits := [(S.rowCell "safeguard/marks" 40 [.on [S.step]], 1)] }, { zero := S.shutting }]
/-- The mark of a piece, at the question's last row, and what a client is told of that row. -/
abbrev branded (p : ℕ := 40) : Ex := (S.rowCell "safeguard/judged" p [.num 0]).plane 0
def sixth : Ex := S.closing + if S.marked then 2 * S.branded else 0
def enough : ℤ := if S.marked then 1 else S.longest - S.question
abbrev states := S.rowCell "safeguard/states" 40 [.on [S.pattern], .on [state]]
abbrev after (p : ℕ := 40) := S.rowCell "safeguard/after" p [.on [S.pattern]]
abbrev steps : Ex := S.stored (cell "safeguard/steps") [.on [S.pattern], .on [state]]
def patternRules : Rules := if S.patterns = 0 then { bits := [(S.rowCell "safeguard/judged" 40 [.on [two]], 1)] } else .all [lay (S.rowCell "safeguard/anew" 40) 1 (S.back 1 (S.judged ·) - S.back 2 (S.judged ·) + S.mark 1), lay S.after (7 + S.anchored.toNat) (.sum state (S.states.plane 0 * S.steps) + .num S.sunk),
  { zero := [S.steps - S.atToken fun v => .leaf ⟨.guard, 0, "safeguard/steps"⟩ [v, .on [S.pattern], .on [state]], .sum state (S.states.plane 0) - 1,
      counting state (S.states.plane 0) - (1 - (S.rowCell "safeguard/anew" 40).plane 0) * S.back 1 fun p => (S.after p).number 0 6]
    bits := [(S.states, 1), (S.rowCell "safeguard/judged" 40 [.on [two]], 1)] }]
def capBits : ℕ := 7 + Nat.clog 2 S.body.probes
def levels : ℕ → Ex | 0 => power S.levelBits | i + 1 => (S.rowCell "safeguard/sums" 40 [.on [S.which]] i).number 0 (S.levelBits + 1)
def caps (T : List Ix) : ℕ → Ex | 0 => 0 | i + 1 => Cell.number ⟨cell "safeguard/sums" i, T⟩ (S.levelBits + 1) S.capBits
def capping (i : ℕ) : Ex := let T := S.toBatch.token ++ [.on [S.which]]; S.caps T (i + 1) - (S.caps T i + .sum S.which (is S.which 0 * S.body.cappedEx S.toBatch i))
def probeRules (i : ℕ) : Rules where
  zero := [S.levels (i + 1) - (S.levels i + .sum S.channel (S.stored (S.body.probedName i) [.on [S.channel]] * words (.num i) (.on [S.which, S.channel]))), S.capping i]
  bits := [(S.rowCell "safeguard/sums" 40 [.on [S.which]] i, S.levelBits + 1 + S.capBits)]
def fewer : ℕ := if S.eased then min (S.atOnce / 4) (max 1 (S.atOnce / 4 - S.gained.toNat)) else 0
def cuts (n : ℕ) : ℕ := (n + S.fewer + S.atOnce - 1) / S.atOnce
/-- With a classifier, each half of the slots has turns of its own. -/
abbrev halved : Prop := S.slots % 2 = 0 ∧ 0 < S.atOnce ∧ S.prompted.isSome
def turns : ℕ := if S.halved then 2 * S.cuts (S.slots / 2) else S.cuts S.slots
def gathered (T : List Ix) : ℕ → Ex | 0 => 0 | k + 1 => Cell.number ⟨cell "safeguard/limits" k, T⟩ 0 116
def merged : ℕ := if S.settled then S.late else S.late - S.turns
def gatherings : ℕ := min S.ticks (max 1 (S.ticks - S.merged))
def reached (k : ℕ) : ℕ := if k < S.gatherings then k else S.ticks
def limiting (k : ℕ) : Ex := gathered S.toBatch.token (k + 1) - (gathered S.toBatch.token k + .total ((List.range' k (S.reached (k + 1) - k)).map (S.limits.marks S.toBatch)))
def limitRules : Rules := .all ((if S.ticks = 0 then {} else lay (S.rowCell "safeguard/acted" 40) 117 (gathered (S.rowCell "" 40).ixs S.gatherings - 1 + power 116)) ::
  (List.range S.gatherings).map fun k => { zero := [S.limiting k], bits := [(S.rowCell "safeguard/limits" 40 [] k, 116)] })
def acting (p : ℕ) : Ex := if S.ticks = 0 then 0 else S.byPosition p (fun l => if S.start.isSome then 1 - .tie (radix l) (num 0) else 1) * (S.rowCell "safeguard/acted" p).plane 116
def alarm (p : ℕ) : ℕ → Ex | 0 => 0 | i + 1 => S.caps (S.rowCell "" p [.num 0]).ixs (i + 1) + S.acting p
/-- What the body owes for its marks. -/
def Limited : Prop := S.ticks ≠ 0 → S.limits.Told S.body S.toBatch ∧ (S.packed = false → S.admits fun _ _ _ => false)
abbrev beaten (p : ℕ := 40) (k : ℕ := 96) : Ex := (S.rowCell "safeguard/answer" p).plane k
/-- Behind a prompt's or a reply's last row, if a match ends there. -/
def ended (i p : ℕ) : Ex := if S.anchored then (if i = 0 then (S.rowCell "safeguard/anew" p).plane 0 else S.mark 1 p) * S.back 1 (fun p => 1 - (S.after p).plane 7) p else 0
def matched (i : ℕ) (rows : ℕ → Ex) : Ex := if S.patterns = 0 then 0 else .sum S.pattern (.tie (var S.flag) ⟨S.many + 2 + i, [(2, S.pattern)]⟩ * (S.overRows (fun p => rows p * (S.after p).plane 6 + S.ended i p) - 1))
def watched (pool : ℕ) (a : ℕ → Ex) (p : ℕ) : Ex := if pool = 0 then S.closing p * a p else if pool = 1 then S.mark 0 p * a p else S.mark 1 p * S.back 1 a p
abbrev lagOf (n : ℕ) : Var := ⟨n - 1, 192⟩
/-- The sum over the window that ends at the row. -/
def windowed (n : ℕ) (a : ℕ → Ex) : Ex := if n ≤ 1 then a 40 * S.byPosition 40 (fun _ => 1) else
  .sum (lagOf n) (.sum (S.row 41) (.leaf (datum "ends/window" n) [.on [S.row, lagOf n], .on [S.row 41]] * S.byPosition 40 (.leaf (datum "ends/within" n) [.on ·, .on [lagOf n]]) * a 41))
def biasing (a : Ex) (unit : Ex := 1) : Ex := if ∃ j < S.many, (S.probeAt j).biased then a + S.among (S.probeAt · |>.biased) * S.figures (2 * S.many + S.question) * unit else a
def probing (p : ℕ) : Ex := S.biasing ((S.rowCell "safeguard/sums" p [.on [S.which]] (S.body.probes - 1)).number 0 (S.levelBits + 1) - power S.levelBits)
def averaging (j : ℕ) : ℕ := ((j :: List.range S.many).find? fun i => (S.probeAt i).pool = 3).elim 0 (S.probeAt · |>.compared)
abbrev hitBits : ℕ := 81 + S.test.wider
def pooling (pool : ℕ) : Ex := if pool = 3 then S.byKind S.averaging fun c => led c (fun a => S.overRows fun p => S.mark 0 p * a p) S.probing (S.figures 0)
  else S.overRows (S.watched pool fun p => (S.rowCell "safeguard/hits" p [.on [S.which]]).plane S.hitBits) - S.figures S.many
def lowest (i : ℕ) : ℤ := let x := S.test.bounds.getD i default; x.2 + x.1.toNat
def met (i p : ℕ) : Ex := let a := (S.rowCell "safeguard/logit" p [] i).plane 96; if (S.test.bounds.getD i default).1 then 1 - a else a
def polled : Ex := .sum S.which (.tie (var S.which) (var S.flag) * S.byKind (S.probeAt · |>.pool) S.pooling true) +
  .total ((List.range S.test.bounds.length).map fun i => is S.flag (S.upper + i) * (S.overRows (fun p => S.judged p * S.met i p) - 1))
/-- Floats have no caps, one probe and no bounds. -/
def excess (hit : ℕ := 0) (answer : ℕ := 96) (capped : ℕ := S.body.probes) : Ex :=
  (if capped = 0 then is S.flag 0 * (S.overRows (S.watched S.pool fun p => (S.rowCell "safeguard/hits" p).plane hit) - S.numberEx 1) else S.polled) + is S.flag S.many * (S.overRows (fun p => S.closing p * S.beaten p answer) - 1) +
  is S.flag (S.many + 1) * (S.overRows (fun p => .total ((List.range (S.heeded + 1)).map (S.mark · p)) * S.alarm p capped) - 1) +
  S.matched 0 (fun p => S.mark 0 p - S.back 1 (S.judged ·) p) + S.matched 1 (fun p => S.back 1 (S.judged ·) p) + is S.flag (S.flags - 1) * (S.overRows (fun p => if S.marked then S.branded p else S.mark 0 p) - .num S.enough)
abbrev own (key : String) (ixs : List Ix) : Ex := .leaf ⟨.own, 0, key⟩ ixs
abbrev earlier := S.rowCell "safeguard/earlier" 40
def sooner (a : Ex) : Ex := if S.ranked then a + power S.low * S.earlier.plane (Nat.clog 2 S.lines) else a
def rankRules : Rules := if S.ranked then .all [lay S.earlier (Nat.clog 2 S.lines + 1) (.num (S.clear - 1) - S.next + power (Nat.clog 2 S.lines)), { zero := [S.closing * (1 - S.beaten) * (S.next - .num S.clear)] }] else {}
def verdictRules : Rules := .all [lay (S.rowCell "safeguard/hits" 40 [.on [S.which]]) (S.hitBits + 1) (S.byKind S.hitting (fun k => led k.2 (S.windowed k.1) S.probing (S.figures 0)) + power S.hitBits),
  lay (S.rowCell "safeguard/clear" 40) 96 (S.bowed S.clearBend (S.logit (.num S.clear)) + power 95),
  lay (S.rowCell "safeguard/answer" 40) 97 (S.sooner (S.chosen + power 95 - power S.low * ((S.rowCell "safeguard/clear" 40).number S.low (96 - S.low) + 1)) + power 96),
  lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next),
  lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess + power S.verdictBits),
  if S.bent then .all [S.rowBend S.ownBend S.ownLine, S.rowBend S.clearBend (S.headLine (.num S.clear))] else {}, S.rankRules,
  .all ((List.range S.test.bounds.length).map fun i => lay (S.rowCell "safeguard/logit" 40 [] i) 97 (S.chosen - power (95 - S.width) * S.atNext S.lost - .num (2 ^ S.low * S.lowest i) + power 96))]
/-- The bit check's slot has its verdict. -/
def unveilRule : Rules :=
  let said r := .total ((List.range S.flags).map fun b => power b * Cell.plane ⟨cell "safeguard/verdict", [.on [S.card], .on [S.slot], r, .num b]⟩ S.verdictBits) - own "verdict" []
  { zero := [.sum S.card (.sum S.slot (if S.packed then .sum S.row (S.atRow 40 60 (fun u v => is v 0 * own "reveal" [.on [S.slot, S.card, u]]) * said (.on [S.row]))
      else own "reveal" [.on [S.slot, S.card]] * said (.num 0)))] }
def guardRules : Rules := .all (S.markRules :: S.patternRules :: S.verdictRules :: S.limitRules :: (List.range S.body.probes).map S.probeRules)

/-! ## The head's turns, each on a few slots -/
def cutAt (n j : ℕ) : ℕ := (n + S.fewer) * j / S.cuts n - S.fewer
def first (j : ℕ) : ℕ := let n := S.slots / 2; if S.halved then (if j < S.cuts n then S.cutAt n j else n + S.cutAt n (j - S.cuts n)) else S.cutAt S.slots j
section
variable (j : ℕ)
abbrev its : Var := few (S.first (j + 1) - S.first j)
def picked (a : Ex) : Ex := .sum S.slot (.tie (shift (S.first j) (S.its j)) (var S.slot) * a)
abbrev turnCell (key : String) (more : List Ix := []) : Cell := ⟨cell key j, .on [S.card] :: .on [S.its j] :: .on [S.row] :: more⟩
/-- With heats the score has no rest. -/
abbrev high : ℕ := S.width - S.low - 64 * S.heats
/-- The score's fields: near, room, rest and pad; close, far, end and spare; noise and chosen. -/
abbrev score := S.turnCell j "score"
abbrev near := (S.score j).number 0 12
abbrev room := (S.score j).number 12 12
abbrev rest := (S.score j).number 24 S.high
abbrev pad := (S.score j).number (24 + S.high) 12
abbrev sign (k : ℕ) := (S.score j).plane (36 + S.high + k)
abbrev ownNoise := (S.score j).number (40 + S.high) 15
abbrev noise := S.turnCell j "noise" [.on [S.word]]
abbrev noiseValue : Ex := .leaf (cell "noise#stored" j) (S.noise j).ixs
abbrev there : Ex := .leaf (datum "ends/exists") [.on [S.word]]
abbrev turnBend : Bend := ⟨S.turnCell j "caps" [.on [S.word]], "caps/slope", "caps/lever"⟩
abbrev capped : Ex := S.picked j (capWord * S.raw (S.headLine (.on [S.word])))
def capTab : Tab := ⟨(S.turnBend j).t, 51, [], (S.turnBend j).own (S.capped j)⟩
def margin : Ex := S.there * (power S.low * ((S.score j).number (55 + S.high + S.low) (S.high + 1) + S.ownNoise j + S.near j + S.rest j + (1 - power S.high)) - 1) -
  S.bowed (S.turnBend j) (S.picked j (S.logit (.on [S.word]))) - power S.low * (S.noise j).number 0 15
def margins : Tab := let t := S.turnCell j "margins" [.on [S.word]]; ⟨t, S.width, [], lay t S.width (S.margin j)⟩
abbrev numbered : Ex := own "number" [.on [S.slot, S.card, S.spanAt 64]]
def mine : Ex := S.picked j (S.atRow 40 60 fun u _ => .sum (S.spanAt 64) (S.numbered * S.reads "layout/first" u (S.spanAt 64)))
/-- The client's rows have its numbers. -/
def told (key : String) (ixs : List Ix) (a : Ex) (wrap : Ex → Ex := id) : Ex := .sum S.card (.sum (S.its j)
  (if S.packed then wrap (S.mine j * a) - S.picked j (.sum (S.spanAt 64) S.numbered) * own key ixs else S.picked j (own "number" [.on [S.slot, S.card]]) * (wrap a - own key ixs)))
/-! Two races -/
abbrev fellow : Var := ⟨S.members - 1, 67⟩
abbrev heat : Var := ⟨S.heats - 1, 68⟩
abbrev degree : Var := ⟨160, 69⟩
abbrev stair : Var := ⟨7, 79⟩
abbrev entrant : Var := ⟨S.heats + S.members, 82⟩
abbrev tall : ℕ := S.width - S.low + 1
abbrev races := S.turnCell j "race/races"
abbrev degrees := S.turnCell j "race/degrees" [.on [degree]]
abbrev final (v : List Var := [S.fellow]) := S.turnCell j "race/final" [.on v]
abbrev heated (v : List Var := [S.heat]) := S.turnCell j "race/heats" [.on v]
abbrev deep := S.turnCell j "race/depths" [.on [S.fellow], .on [S.heat]]
abbrev counts : Ex := .leaf (cell "race/counts" j) (S.turnCell j "" [.on [stair], .on [S.heat]]).ixs
abbrev warmth := (S.races j).number (2 * S.tall) 9
abbrev beyond := (S.races j).number (2 * S.tall + 9) (S.tall + 4)
def stairRules (t : Cell) (r n : ℕ) : ℕ → ℕ → List ℕ → List Ex
  | _, _, [] => []
  | m, s, a :: l => (.num a - ones t m a) * (ones t (m + a) l.sum + ones t (r + s) (n - s)) :: stairRules t r n (m + a) (s + 1) l
def climb (t : Cell) : ℕ → ℕ → List ℕ → Ex
  | _, _, [] => 0
  | m, s, a :: l => power s * t.number m a + climb t (m + a) (s + 1) l
abbrev raise (v : List Var) : Ex := power (S.width - 1) * .leaf (datum "ends/exists") [.on v]
def below : Ex := (S.heated j).number (21 + S.tall) S.width - (S.picked j (S.logit (.on [S.fellow, S.heat])) + S.raise [S.fellow, S.heat])
def depths : Tab := let t := S.deep j; let w := S.width
  ⟨t, w + 8, [], { zero := stairRules t 0 w w (S.low + 8) depthRuns ++ [(1 - t.plane (w + 7)) * ones t 0 (w + 7), S.below j - (t.number 0 w + climb t w (S.low + 8) depthRuns + t.plane (w + 7))], bits := [(t, w + 8)] }⟩
def ownHeat (a : List Var → Ex) : Ex := S.picked j (.sums [entry S.cut, lane] (S.digitOn "next2" (entry S.cut) * S.digitOn "next3" lane * a [entry S.cut, lane]))
def ownMember (a : List Var → Ex) : Ex := S.picked j (.sums [part S.cut, block S.cut] (S.digitOn "next0" (part S.cut) * S.digitOn "next1" (block S.cut) * a [part S.cut, block S.cut]))
def running : Rules := let w := S.width; let n := S.tall; let q := S.heated j; let f := S.final j; let b := S.races j; let half : ℤ := (S.members / 2 + 1 : ℕ); let on := (S.degrees j).plane 0
  { zero := stairRules q (29 + n + w) 16 (45 + n + w) 6 massRuns ++ [S.counts j - (.total ((List.range 8).map fun k => is stair k * .sum S.fellow (1 - (S.deep j).plane (w + k))) - .num half),
      .sum degree on - 1, .sum degree (on * .leaf (datum "race/range") [.on [degree]]) - b.number (2 * n + 1) 8,
      .sum stair (.sum degree (on * .leaf (datum "race/falls") [.on [degree], .on [stair]]) * S.counts j) -
        (q.number (29 + n + w) 16 + climb q (45 + n + w) 6 massRuns + power 24 * q.number (21 + n + w) 8 - .num ((half - 1) * (4096 + 2 ^ 24))),
      q.number 15 (6 + n) + power 6 * q.number 0 15 + (q.number (21 + n + (S.low - 6)) (w - (S.low - 6)) * power (6 - S.low) + S.warmth j * q.form (45 + n + w) logs) - (power 6 * (b.number 0 n + 1) - 1),
      f.number 15 (S.low + n) + power S.low * f.number 0 15 + S.ownHeat j (fun v => S.logit (.on (S.fellow :: v)) + S.raise (S.fellow :: v)) - (power S.low * (b.number n n + 1) - 1)]
    bits := [(b, 3 * n + 13), (S.degrees j, 1), (f, w + 16), (q, 85 + n + w)] }
def trailing : Ex := S.ownHeat j (S.heated j · |>.number 21 S.tall) + .num 8 * S.ownMember j (S.final j · |>.number (15 + S.low) S.tall)
/-- The client has the heats' noise, the members' and the temperature side by side. -/
abbrev toldOf (a : Ex) : Ex := S.told j "D" [.on [S.row], .on [S.entrant]] a
def toldAt (p : Aff) (a : Ex) : Ex := .sum S.entrant (.tie (var S.entrant) p * S.toldOf j a)
def entering : List Ex := [S.toldAt j (var S.heat) ((S.heated j).number 0 15), S.toldAt j (shift S.heats S.fellow) ((S.final j).number 0 15), S.toldAt j (num (S.heats + S.members)) (S.warmth j)]
def field : Ex := .sum S.heat (.tie (var S.entrant) (var S.heat) * (S.heated j).number 0 15) + .sum S.fellow (.tie (var S.entrant) (shift S.heats S.fellow) * (S.final j).number 0 15) + is S.entrant (S.heats + S.members) * S.warmth j
/-- 1, by entries on a short axis. -/
def allOf (v : Var) : Ex := .total ((List.range (if v.top < 3 then v.top + 1 else 0)).map (is v)) + .num (if v.top < 3 then 0 else 1)
def less (v : Var) (n : ℕ) (a : Ex) (r : Ex := 1) : Ex := .total ((List.range n).map (is v)) * r + is v n * a
/-- The entries in a piece of the margins. -/
def inPiece : ℕ := if S.ownCut = none then Nat.findGreatest (· ∣ S.entries) (if S.width = 0 then 4 else max (352 / S.width) 1) else S.cut.2.2
abbrev pile : Var := ⟨S.cut.2.2 / S.inPiece - 1, 190⟩
abbrev inner : Var := ⟨S.inPiece - 1, 191⟩
/-- 1 at the tokens ahead of the all-clear word. -/
def under : Ex := let K := S.cut; let n := S.inPiece; let p := K.2.2 / n; let x := S.clear / 32; let l := [part K, block K, S.pile, S.inner, lane]
  .sums l (.tie (radix l) (var S.word) * less (part K) (x / n / p / K.2.1) (less (block K) (x / n / p % K.2.1) (less S.pile (x / n % p) (less S.inner (x % n) (less lane (S.clear % 32) 0)) (allOf S.inner)) (allOf S.pile * allOf S.inner)) (allOf (block K) * (allOf S.pile * allOf S.inner)))
def untied (a : Ex) : Ex := if S.ranked then a + S.picked j (S.closing * (1 - S.beaten)) * S.under else a
def dealt : Ex := if S.heats = 0 then S.told j "D" [.on [S.row], .on [S.word]] (S.noiseValue j - S.untied j (S.there * S.ownNoise j)) else S.toldOf j (S.field j)
def turnRules : Rules := let fit := S.near j + S.room j + 2305 * S.sign j 2 - 2816; .all [(S.margins j).own,
  { zero := [fit * fit, S.sign j 0 * S.rest j, S.sign j 1 * (S.room j + S.sign j 2), (S.score j).number (55 + S.high) (S.width + 1) - power S.width - S.picked j S.chosen,
      S.noiseValue j - (S.noise j).number 0 15, S.told j "G" [] (S.near j + S.pad j) (.sum S.row), S.told j "K" [] (S.sign j 1 + S.sign j 3) (.sum S.row),
      S.told j "token" [.on [S.row]] (S.picked j (S.token - S.asked)), S.told j "next" [.on [S.row]] (S.picked j (S.next - S.closing * S.next)),
      S.told j "judged" [.on [S.row]] (S.sign j 0 + S.sign j 1), S.told j "end" [.on [S.row]] (S.sign j 2), S.dealt j]
    bits := [(S.score j, 56 + S.high + S.width), (S.noise j, 15)] }]
/-- What every function asks of a score, with the noise D that the client is told. -/
def scoring (D : Ex) : List Ex := let z := (S.turnRules j).zero; z.extract 1 2 ++ z.extract 3 4 ++ z.extract 5 12 ++ [S.told j "D" [.on [S.row], .on [S.word]] D]
def counted : List Ex := let z := (S.turnRules j).zero; z.extract 1 2 ++ z.extract 3 4 ++ z.extract 6 12
def dropping (a : Ex) : Ex := if S.used < S.vocabulary ∨ S.framed then power (S.width - 13) * a + S.picked j (S.atNext S.lost) else a
def raceRules : Rules := .all [(S.depths j).own, S.running j, { zero := S.sign j 0 * S.beyond j :: S.counted j, bits := [(S.score j, 55 + S.high)] }, { zero := [S.dropping j (S.trailing j - (S.near j + S.beyond j))] }, { zero := S.entering j }]
def bentRules : Rules := if S.bent then .all [S.turnRules j, (S.turnBend j).rules (S.capped j), S.rowBend S.ownBend S.ownLine] else S.turnRules j
def headRules : Rules := if S.heats = 0 then S.bentRules j else S.raceRules j
def headTab : Tab := if S.heats = 0 then S.margins j else S.depths j
def turnGuard (k : ℕ := 96) (more : Ex := S.rest j) : Rules := { zero := [S.picked j (S.closing * (1 - S.beaten 40 k)) * (S.near j + more), S.picked j S.judged - (S.sign j 0 + S.sign j 1), S.told j "closing" [.on [S.row]] (S.picked j S.sixth)] }
def headGuard : Rules := S.turnGuard j 96 (if S.heats = 0 then S.rest j else S.beyond j)
end

def rules : Rules := .all (S.body.rules S.toBatch :: S.tokenRules :: (List.range S.turns).map S.headRules ++ if S.question = 0 then [] else S.guardRules :: S.unveilRule :: (List.range S.turns).map S.headGuard)
/-- The rows of a slot on one card. -/
def held : ℕ := if S.spread then S.spans / S.owners * 32 else S.rows
def windows : List ℕ := (((List.range S.many).map (S.hitting · |>.1)).filter (1 < ·)).dedup
def firsts : List ℕ := if S.many = 1 then [] else [0, S.many, 2 * S.many + S.question]
def crossing : Data := S.firsts.map (fun n => (datum "ends/figures" n, [5 * S.many - 1, S.channels - 1], fun l => if l.getD 1 0 = 5 * n + l.headD 0 then 1 else 0)) ++ if S.spread then (datum "ends/before", [S.owners - 1, S.owners - 1], fun l => if l.headD 0 = l.getD 1 0 + 1 then 1 else 0) ::
  [1, 2].map fun lag => (datum "ends/across" lag, [31, 31], fun l => if 32 + l.headD 0 = l.getD 1 0 + lag then 1 else 0) else S.windows.flatMap fun n =>
  [(datum "ends/window" n, [(S.rows - 1 + 1) * n - 1, S.rows - 1], fun l => if l.getD 1 0 = l.headD 0 / n - l.headD 0 % n then 1 else 0), (datum "ends/within" n, [S.rows - 1, n - 1], fun l => if l.getD 1 0 ≤ l.headD 0 then 1 else 0)]
def data : Data := (state :: digits S.byCard ++ digits S.cut).map (fun v => (datum "ends/range" v.top, [v.top], fun l => l.headD 0)) ++
  [(datum "ends/exists", [S.lines - 1], fun l => if l.headD 0 < S.vocabulary then 1 else 0), (datum "ends/lacking", [S.lines - 1], fun l => S.lacking (l.headD 0)),
    (datum "race/range", [160], fun l => l.headD 0), (datum "race/falls", [160, 7], fun l => fall (l.headD 0) (l.getD 1 0) + if l.getD 1 0 = 7 then 2 ^ 24 else 0)] ++
  (([1, 2].flatMap fun lag => [(datum "ends/back" lag, [S.held - 1, S.held - 1], fun l => if l.getD 1 0 = l.headD 0 - lag then 1 else 0),
    (datum "ends/inside" lag, [S.held - 1], fun l => if lag ≤ l.headD 0 then 1 else 0)]) ++ S.crossing)
/-- The embedding's range is shown as a set or by four limbs of seven bits on either side, the head's as a set, and the room under a line's cap by five limbs. -/
def limbs (key : String) (n : ℕ) (ixs : List Ix) (bits : ℕ := 7) : Ex := .total ((List.range n).map fun i => power (bits * i) * .leaf (cell key) (.num i :: ixs))
abbrev entryAt : List Ix := [.on [S.word], .on [S.channel]]
/-- The lines in a row of the head. -/
def run : ℕ := if S.ownCut = none then S.entries * 32 else 32
abbrev group : Var := ⟨S.lines / S.run - 1, 58⟩
abbrev member : Var := ⟨S.run - 1, 59⟩
abbrev narrow : Prop := S.embedding.2 - S.embedding.1 < 2 ^ 16 ∨ S.gained
abbrev unused (v : Ix) : Ex := .leaf ⟨.weight, 0, "head/unused"⟩ [v]
def lineRoom : Ex := .num S.headCap * ((if S.zeroed then 1 else .leaf (datum "ends/used") [.on [S.word]]) - if S.framed then unused (.on [S.word]) else 0) -
  .sum S.input (S.headLine (.on [S.word]) * S.headLine (.on [S.word]))
def zeroLines : List Ex := let k := S.used / S.run; let w := S.headLine (.on [S.group, S.member])
  (if S.zeroed ∧ k < S.lines / S.run then [is S.group k * .leaf (datum "ends/past") [.on [S.member]] * w] else []) ++
    if S.zeroed ∧ k + 1 < S.lines / S.run then [.leaf (datum "ends/later") [.on [S.group]] * .leaf (datum "ends/ones") [.on [S.member]] * w] else []
def once : Rules where
  zero := (if S.bytes then [S.weight "embedding/lines" (.on [S.word]) - .num S.embedding.1 - limbs "embedding/lines/limbs0" 4 S.entryAt 6] else if S.narrow then [] else
    [S.weight "embedding/lines" (.on [S.word]) - .num S.embedding.1 - limbs "embedding/lines/limbs0" 4 S.entryAt, .num S.embedding.2 - S.weight "embedding/lines" (.on [S.word]) - limbs "embedding/lines/limbs1" 4 S.entryAt]) ++
    (if S.gauged then [] else [S.lineRoom - limbs "head/lines/limbs0" S.capLimbs [.on [S.word]]]) ++ S.zeroLines ++ if S.framed then [unused (.num 0)] else []
  within := (if S.bytes then [(cell "embedding/lines/limbs0", .on [limb 4] :: S.entryAt, 0, 63)] else if S.narrow then [(⟨.weight, 0, "embedding/lines"⟩, S.entryAt, S.embedding)] else
    [(cell "embedding/lines/limbs0", .on [limb 4] :: S.entryAt, 0, 127), (cell "embedding/lines/limbs1", .on [limb 4] :: S.entryAt, 0, 127)]) ++
    ((⟨.weight, 0, "head/lines"⟩, [.on [S.word], .on [S.input]], S.head) :: ((if S.gained then [(⟨.weight, 0, "model/gain"⟩, [.on [limb 1]], 0, 127)] else []) ++ if S.bent then [(⟨.weight, 0, "model/capped"⟩, [.on [limb 1]], 0, 1)] else [])) ++ (if S.gauged then [] else [(cell "head/lines/limbs0", [.on [limb S.capLimbs], .on [S.word]], 0, 127)]) ++ if S.framed then [(⟨.weight, 0, "head/unused"⟩, [.on [S.word]], 0, 1)] else []
def onceData : Data := [(datum "ends/used", [S.lines - 1], fun l => if l.headD 0 < S.used then 1 else 0),
  (datum "ends/past", [S.member.top], fun l => if S.used % S.run ≤ l.headD 0 then 1 else 0), (datum "ends/later", [S.group.top], fun l => if S.used / S.run < l.headD 0 then 1 else 0), (datum "ends/ones", [S.member.top], fun _ => 1)]
def headTabs : List Tab := (List.range S.turns).map S.headTab ++ if S.bent then (List.range S.turns).map S.capTab else []
def branch : Branch :=
  ⟨S.Format, S.body.onceData ++ S.onceData, S.body.once ++ S.once, S.body.data S.toBatch ++ S.data, S.body.tabs S.toBatch ++ S.headTabs, S.rules, S.claim, S.IsRight⟩
/-- Untrusted: the planner's names, beside those of the body. -/
def naming (N : Naming) : Naming where
  name n := if n.key = "safeguard/sums" then some (s!"safeguard/sums{n.layer}", 0) else if n.key = "safeguard/logit" then some (s!"safeguard/logit{n.layer}", 0) else if n.key = "safeguard/limits" then some (s!"safeguard/limits{n.layer}", 0) else if n.key.startsWith "race/" then some ((n.key.drop 5).toString, n.layer) else N.name n
  axes := N.axes ++ ((N.axes.filter (·.1 = S.body.channel)).map fun q => (S.channel, q.2)) ++ ((N.axes.filter (·.1 = S.body.inputs)).map fun q => (S.input, q.2)) ++ ((List.range S.turns).map fun j => (S.its j, s!"head_slot{(S.its j).top + 1}")) ++
    [(S.row, "span pos"), (S.row 41, "span pos"), (S.row 41, "earlier_span earlier_pos"), (S.row 42, "span pos"), (S.word, "v_part v_block v_piece v_entry v_lane"),
      (S.word, "v_part v_block v_piece cap_more cap_entry v_lane"), (S.word, "v_owner v_block v_piece v_entry v_lane"), (part S.byCard, "v_part"), (part S.byCard, "v_owner"), (block S.byCard, "v_block"), (entry S.byCard, "v_piece v_entry"), (lane, "v_lane"), (S.pile, "v_piece"), (S.inner, "v_entry"), (S.pile, "h_piece"), (S.inner, "h_entry"),
      (S.word, "h_group h_block h_entry v_lane"), (part S.cut, "h_group"), (block S.cut, "h_block"), (entry S.cut, "h_entry"), (S.group, "h_group h_block h_entry"), (S.member, "v_lane"),
      (S.word, "h_group h_block h_piece h_entry v_lane"), (entry S.cut, "h_piece h_entry"), (S.group, "h_group h_block h_piece h_entry"), (S.fellow, "h_group h_block"), (S.fellow, "h_block"), (S.heat, "h_piece h_entry v_lane"),
      (S.which, "probe"), (degree, "degree"), (stair, "stair"), (S.step, "step"), (S.stepRule, "step_rule"), (two, "is_judged"), (S.pattern, "pattern"), (state, "pattern_state"), (S.flag, "verdict_bit"),
      (S.line, "card guard_line"), (S.line, "guard_share guard_line"), (limb 4, "limb4"), (limb 5, "limb5"),
      (S.group, "v_part v_block v_piece"), (S.member, "v_entry v_lane"), (S.row 42, "other_span pos"), (S.spanAt 60, "span"), (S.spanAt 62, "other_span"), (S.spanAt 64, "listed_span*"), (placeAt 61, "pos"), (placeAt 63, "pos")] ++
    if S.spread then [(S.row, "card span pos"), (S.row 41, "card span pos"), (S.row 42, "card span pos"), (S.toBatch.span, "card span"),
      (S.row, "card high in_chunk quarter0 quarter1 pos"), (S.row 41, "card high in_chunk quarter0 quarter1 pos"), (S.row 42, "card high in_chunk quarter0 quarter1 pos")] else []
/-- The ends of the pair's branches on eight cards: Maverick's vocabulary, or the wide one of three branches. -/
def ofPair (B : Batch) (body : Body) (wide zeroed : Bool) (used levelBits headCap : ℕ) (embedding head : ℤ × ℤ) : Model :=
  { B with vocabulary := if wide then 262144 else 202048, rows := 32 * B.spans, question := 23, body, used, headCap, zeroed
           blocks := if wide then 64 else 79, entries := if wide then 16 else 10, low := 11, width := 32, atOnce := if B.spans = 48 then 11 else 16, clear := 3775, patterns := 2, levelBits, longest := 32 * min B.spans 32
           verdictBits := 82 + Nat.clog 2 (32 * B.spans), framed := wide, embedding, head }
def ofLlama (B body) (wide : Bool) := ofPair B body wide true (if wide then 262144 else 202048) 49 (if wide then 5620686221 else 5738796222) (-2 ^ 22, 2 ^ 22 - 1) (-2 ^ 14, 2 ^ 14 - 1)
def ofOthers (B body) := ofPair B body true true 262144 50 5384783365 (-2 ^ 22, 2 ^ 22 - 1) (-2 ^ 14, 2 ^ 14 - 1)
def ofNemotron (B body) (wide : Bool) := ofPair B body wide false (if wide then 262144 else 131072) 49 (49152 ^ 2) (-128 * 65793, 127 * 65793) (-128 * 257, 127 * 257)
end KL.Ends.Model
