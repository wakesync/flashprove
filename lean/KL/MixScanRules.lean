-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixScanRules.lean: the state-space mixer's tables and rules (functions/hybrid/scan.py, scan_folds.py). -/
import KL.MixScanBits
import KL.MixPart
import KL.MixSites
namespace KL.Bf16.Mix.Scan
open Spec Ends Nemotron Dy
open Nemotron.Axis (keyspan)
open _root_.KL.Bf16.Whole (counted)
variable (K : Scan) (Z : Frame) (B : Batch) (i : ℕ)
@[simps] def group : Var := ⟨K.groups - 1, 110⟩
@[simps] def member : Var := ⟨K.members - 1, 111⟩
@[simps] def lane64 : Var := ⟨63, 112⟩
@[simps] def states : Var := ⟨127, 113⟩
@[simps] def tap : Var := ⟨3, 114⟩
@[simps] def which : Var := ⟨1, 115⟩
@[simps] def edge : Var := ⟨2, 116⟩
@[simps] def mark : Var := ⟨max B.spans 32 - 1, 117⟩
@[simps] def back : Var := ⟨1, 118⟩
@[simps] def seat : Var := ⟨(K.heads + 63) / 64 * 128 - 1, 119⟩
def ok : Bool := 0 < K.groups ∧ 0 < K.members ∧ K.groups * K.members = K.heads ∧ K.heads < 256
def is (v : Var) (k : ℕ) : Ex := .tie (var v) (num k)
def known (key : String) (ixs : List (List Var)) : Ex := .leaf ⟨.data, 0, key⟩ (ixs.map .on)
def truth (p : ℕ → ℕ → Bool) (l : List ℕ) : ℤ := if p (l.getD 0 0) (l.getD 1 0) then 1 else 0
/-- In the planner's shapes: a map has its flat source and target. -/
def data : Data := let n := B.spans; let m := (mark B).top
  List.map (fun q => (⟨.data, 0, q.1⟩, q.2)) [
    ("scan/own", [1, n - 1], truth fun k s => k ≤ s), ("scan/back", [2 * n - 1, n - 1], truth fun a s => s = a % n - a / n), ("scan/recent", [127, 63], truth fun a j => j = (a % 32 + a / 32 + 61) % 64),
    ("scan/last", [31, 63], truth fun a j => j = (a + 63) % 64), ("scan/less_span", [n - 1, n - 1], truth (· < ·)), ("scan/same_span", [n - 1, n - 1], truth (· = ·)), ("scan/less", [31, 31], truth (· < ·)),
    ("scan/same", [31, 31], truth (· = ·)), ("scan/less_high", [n - 1, m], truth (· < ·)), ("scan/same_high", [n - 1, m], truth (· = ·)), ("scan/less_low", [31, m], truth (· < ·)),
    ("scan/marks", [m], (·.headD 0)), ("scan/spans", [n - 1], (32 * ·.headD 0)), ("scan/places", [31], (·.headD 0)), ("scan/beyond", [m], truth fun k _ => 31 < k), ("scan/upper", [K.seat.top], truth fun k _ => k / K.heads = 1)]
def opening : Ex := (if B.packed then starts B else is B.span 0) * is pos 0
/-- The key lies so far back in the row's own request. -/
def lagged (key : String) (more : List Var) : Ex := .sum back ((if B.packed then 1 - is back 1 * starts B else known "scan/own" [[back], [B.span]]) * known "scan/back" [[back, B.span], [keyspan B]] * known key [more ++ [pos], [back, Axis.key]])
/-- A tensor on rows, read at the key's row. -/
def atKey (a : Ex) : Ex := .sums [B.span, pos] (.tie (var B.span) (var (keyspan B)) * .tie (var pos) (var Axis.key) * a)
def ofKey (a : Dy) : Dy := ⟨atKey B a.ex, a.point⟩
def previous (a : Ex) : Ex := .sums [keyspan B, Axis.key] (lagged B "scan/last" [] * atKey B a)
def heads' : List Var := [K.group, K.member]
def channels : List Ix := [.on [K.group], .on [K.member, lane64]]
def sides (s : Ix := .on [which]) : List Ix := s :: each [K.group, states]
def laid (t : Spliced) (l : List Never) : Both := { plain := { zero := l.map (·.on t), bits := [(⟨t.a, t.ixs⟩, t.first + t.cut), (⟨t.b, t.ixs⟩, t.width)] } }
def plainly (l : List Ex) : Both := { plain := { zero := l } }

/-! ## The words of a token and head -/
def ageBits : ℕ := (32 * B.spans).size
def steps : Spliced := ⟨⟨.cell, i, "scan_steps"⟩, ⟨.cell, i, "scan_curves"⟩, tok B K.heads', 0, 245, 238⟩
def state : Spliced := ⟨⟨.cell, i, "scan_curves"⟩, ⟨.cell, i, "scan_state"⟩, tok B K.heads', 97, 141, 120 + 3 * ageBits B⟩
def marks : Cell := ⟨⟨.cell, i, "scan_marks"⟩, tok B (K.heads' ++ [edge, mark B])⟩
def floors (s : Ix := .on [which]) : Spliced := ⟨⟨.cell, i, "scan_floors"⟩, ⟨.cell, i, "scan_counts"⟩, tok B [] ++ [s, .on [K.group]], 0, 252, 8⟩
def margins : Site := site i scanMargin "scan_margins" "scan_margin" (tok B [K.seat])
def byEdge (v : ℕ → ℤ) : Ex := .upTo 3 fun k => .num (v k) * is edge k
def position : Ex := known "scan/spans" [[B.span]] + known "scan/places" [[pos]]
def ages : Ex := let n := ageBits B; let t := K.marks B i
  position B * (digits n old).on (K.state B i) - .sums [edge, mark B] (byEdge (fun k => 4 ^ (n * k)) * known "scan/marks" [[mark B]] * (32 * t.plane 0 + t.plane 1))
def walkRules : List Ex := let n := ageBits B; let d := K.state B i; let t := K.marks B i; let m : ℤ := max B.spans 32
  [.sum (mark B) (t.plane 0 + .num (2 * m) * t.plane 1) - .num (1 + 2 * m), K.ages B i - (moved n).on d, (digits n (before n)).on d - previous B (K.ages B i),
   (fine + (2 ^ 51 : ℤ) * Bf16.state 257 4).on d - previous B (fine.on d) - (1 - opening B) * decay.on d - opening B * .num (24 * 2 ^ 48),
   logged.on (K.steps B i) + deep.on d - raised.on (K.steps B i)] ++ if 32 < B.spans then [.sums [edge, mark B] (known "scan/beyond" [[mark B]] * t.plane 1)] else []
def ahead : Ex := let t := K.marks B i; let at' (k name v) := Ex.sum (mark B) (t.plane k * known name [[v], [mark B]])
  at' 0 "scan/less_high" (keyspan B) + at' 0 "scan/same_high" (keyspan B) * at' 1 "scan/less_low" Axis.key
def windows : Dy := let same := known "scan/same_span" [[keyspan B], [B.span]]
  (same * known "scan/same" [[Axis.key], [pos]] : Ex) + ((total ((List.range 3).map fun k => drop k * old k)).on (K.state B i) * (known "scan/less_span" [[keyspan B], [B.span]] + same * known "scan/less" [[Axis.key], [pos]]) -
    .sum edge (byEdge drop * K.ahead B i) : Ex) * two (-16)
variable (x : Dy)
def argumentEx : Dy := (times Z i (first Z B i x) "scan_step" (each K.heads') + weights i "scan_bias" (each K.heads')) * 12102203 * two (-23)
def marginAt : Dy := let f (l : Lin) : Dy := l.on (K.steps B i); let width := Lin.pick 30 12 (2 ^ ·); let low := among 0 30 (· = 0)
  let within := K.argumentEx Z B i x - f ((2 ^ 22 : ℤ) * soft.of bases + .number 42 22) * f width * two (-22)
  (is which 0 - is which 1 : Ex) * within + (is which 0 * (f low * two 273) + is which 1 * (f (width - (8 : ℤ) * low) * two (-22) + f (.plane 29) * two 273))
def marginSum : Dy := Dy.sums (which :: K.heads') (Ex.tie (radix (which :: K.heads')) (var K.seat) * K.marginAt Z B i x)

/-! ## The entries -/
def convEx (key : String) (on : List Ix) : Dy :=
  Dy.sums [tap, keyspan B, Axis.key] (lagged B "scan/recent" [tap] * weights i (key ++ "_taps") (on ++ each [tap]) * ofKey B (times Z i (first Z B i x) key on)) + weights i (key ++ "_bias") on
def gates : Site := site i (gateEntry false) "scan_z" "gate" (tok B [] ++ K.channels)
def xGates : Site := site i scanGate "scan_x" "scan_gate" (tok B [] ++ K.channels) 0 227
def xs : Site := site i scanX "scan_x" "scan_x" (tok B [] ++ K.channels) 154
def bcGates : Site := site i scanGate "scan_bc" "scan_gate" (tok B [] ++ K.sides) 0 198
def lows : Site := site i scanWhole "scan_bc" "scan_whole" (tok B [] ++ K.sides) 154
def outs : Site := site i scanGated "scan_g" "scan_gated" (tok B [] ++ K.channels)
def lifted (s : ℕ) : Dy := ⟨(Lin.pick 0 252 (2 ^ ·)).on (K.floors B i (.num s)), 133⟩
def sideEx (s : ℕ) : Dy := .leaf ((K.lows B i).name "size") (tok B [] ++ K.sides (.num s)) 0
def scanOf (query : Dy) (unit : ℕ → Dy) (window key : Dy) : Dy := let s := K.steps B i; let v := (K.xs B i).value
  query * two (-19) * unit 1 * Dy.sums [keyspan B, Axis.key] (window * ofKey B (key * two (-40) * unit 0) *
    sum states (K.sideEx B i 1 * ofKey B (K.sideEx B i 0)) * ofKey B v) + weights i "scan_skip" (each K.heads') * down.out.on s * two (-14) * v
def scanEx : Dy := K.scanOf B i ((Lin.number 237 20).on (K.state B i)) (K.lifted B i) (K.windows B i) ((Lin.pick 183 62 (2 ^ ·)).on (K.steps B i))
def byHead (key : String) : Dy := long i key (tok B K.heads')
def units (s : Ix) : Dy := long i "scan_y/unit" (K.floors B i s).ixs 133
def weighs : Dy := long i "scan_y/window" (tok B (K.heads' ++ [keyspan B, Axis.key])) 16
/-- The factors have names. -/
def factors : List Dy := [K.byHead B i "scan_y/query" - (Lin.number 237 20).on (K.state B i), K.units B i (.on [which]) - ⟨(Lin.pick 0 252 (2 ^ ·)).on (K.floors B i), 133⟩,
  K.weighs B i - K.windows B i, K.byHead B i "scan_y/key" - (Lin.pick 183 62 (2 ^ ·)).on (K.steps B i)]
def byNames : Dy := K.scanOf B i (K.byHead B i "scan_y/query") (K.units B i <| .num ·) (K.weighs B i) (K.byHead B i "scan_y/key")
def scans : Dy := long i "scan_y/distance" (tok B [] ++ K.channels) 474
def plated : List Plate :=
  [single (K.gates B i) (times Z i (first Z B i x) "scan_z" K.channels),
   double (K.xGates B i) (K.xs B i) (convEx Z B i x "scan_x" K.channels) ((K.xGates B i).value * ⟨up.out.on (K.steps B i), 13⟩),
   double (K.bcGates B i) (K.lows B i) (convEx Z B i x "scan_bc" K.sides) ((K.bcGates B i).value * ⟨(Lin.pick 0 252 fun j => 2 ^ (252 - j)).on (K.floors B i), 119⟩)]
/-- A norm for each group. -/
def words : Words := { normWords B i "norm_scan" with ixs := tok B [K.group] }
def normed' : Both := let f := (K.words B i).field; let g := (K.outs B i).value
  let given k := sum piece (weights i "scan_numbers" [.num k, .on [piece]]); let width := given 0 * two 562
  .all [(K.words B i).rules, exactly [f "total" * two (-266) - Dy.sums [K.member, lane64] (g * g) - given 1, f "step" * f "costep" - two 223, f "mantissa" + f "spare" + 1 - 8192, f "factor" - (f "mantissa" + 8192) * f "step",
    f "low" - f "factor" * f "factor", f "high" - f "low" - (2 * f "factor" + f "step") * f "step", width - f "low" * f "total" - f "under", f "high" * f "total" - width - f "over" - 1]]
def worded : List Both := let m := K.margins B i
  [laid (K.steps B i) stepRules, laid (K.state B i) stateRules, { plain := { bits := [(K.marks B i, 2)] } }, plainly (K.walkRules B i), m.rules (K.marginSum Z B i x),
   exactly [sum K.seat (known "scan/upper" [[K.seat]] * m.form scanMargin.zero : Ex), logged.on (K.steps B i) + sum piece (weights i "scan_rate" (each (K.heads' ++ [piece]))) * two 20 - summed.on (K.state B i)]]
def entered : List Both := (K.plated Z B i x).map (·.loose) ++ [laid (K.floors B i) [hot 0 252], exactly [sum states ((K.lows B i).part "highest") + (among 0 252 (· = 0) - 1 - .number 252 8).on (K.floors B i)]]
def ruled : List Both := K.worded Z B i x ++ (K.entered Z B i x ++ [exactly ((K.scans B i - K.byNames B i) :: K.factors B i), (K.outs B i).rules ((K.gates B i).value * K.scans B i), K.normed' B i])
def kept : List Both := (K.plated Z B i x).map (·.more) ++ [K.margins B i, K.outs B i].map (·.hashed) ++ [K.gates B i, K.xGates B i, K.xs B i, K.bcGates B i, K.lows B i].map (·.tights) ++
  [{ exact := { sized := [((K.outs B i).value, 2 ^ 128)] } }]
def updateEx : Dy := Dy.sums [K.group, K.member, lane64] ((K.outs B i).value * (K.words B i).field "factor" * weights i "scan_gain" K.channels * two (-148) * weights i "scan_out" (.on [Z.d] :: K.channels))

/-! ## The format -/
def matrices : List (String × List Ix) := let d := each [Z.d]
  [("scan_x", K.channels ++ d), ("scan_bc", K.sides ++ d), ("scan_z", K.channels ++ d), ("scan_step", each K.heads' ++ d), ("scan_out", .on [Z.d] :: K.channels), ("scan_gain", K.channels),
   ("scan_x_taps", K.channels ++ each [tap]), ("scan_x_bias", K.channels), ("scan_bc_taps", K.sides ++ each [tap]), ("scan_bc_bias", K.sides)]
def shapes : List (String × List Ix) := K.matrices Z ++ [("scan_bias", each K.heads'), ("scan_skip", each K.heads'), ("scan_rate", each (K.heads' ++ [piece])), ("scan_numbers", each [number, piece])]
def near : Bf16.Whole := ⟨K.frame, ⟨8, 1, 32, false⟩, 0, 0, 0, 0, false⟩
def once : Rules := let a := Ex.sum piece (counted i "scan_rate" (each (K.heads' ++ [piece])) 20); let on := K.heads'
  .all [K.near.normOnce i "scan_numbers", room ⟨.cell, i, "scan_rate/limbs0"⟩ on 5 (a + .num (2 ^ 27)), room ⟨.cell, i, "scan_rate/limbs1"⟩ on 5 (.num (2 ^ 27) - a),
    room ⟨.cell, i, "scan_numbers/limbs2"⟩ [K.near.B.card, which] (((K.frame.width * 2 ^ 84).size + 6) / 7) (.sum number (((is which 0 - is which 1) * is number 0 + .num (2 ^ 20) * is which 1 * is number 1) *
      .sum piece (counted i "scan_numbers" (each [number, piece]) 64))),
    { zero := [.sum piece (counted i "scan_numbers" [.num 0, .on [piece]] 64) - .num (2 ^ 64 * K.frame.width)] }]
/-- The norm has a factor, and a rate is a logarithm within 128 octaves. -/
def Fit (w : Layer) : Prop := let N k := ∑ j ∈ Finset.range 4, w "scan_numbers" [k, j]
  ((1 ≤ N 0 ∧ N 0 ≤ K.frame.width) ∧ 1 / 2 ^ 64 ≤ N 1 ∧ N 1 ≤ K.frame.width) ∧ ∀ g < K.groups, ∀ h < K.members, ∃ n : ℤ, rate w g h = n ∧ |n| ≤ 2 ^ 27
def tags : Tags := (([(.cell, "scan_steps")] ++ [(.cell, "scan_curves")]) ++ ([(.cell, "scan_state")] ++ ([(.cell, "scan_marks")] ++ codedTags scanMargin "scan_margins" "scan_margin"))) ++ (([(.cell, "scan_floors")] ++ [(.cell, "scan_counts")]) ++
  ((plateTags "scan_z" ++ siteTags (gateEntry false) "scan_z" "gate") ++ ((plateTags "scan_x" ++ (siteTags scanGate "scan_x" "scan_gate" ++ siteTags scanX "scan_x" "scan_x")) ++
  ((plateTags "scan_bc" ++ (siteTags scanGate "scan_bc" "scan_gate" ++ siteTags scanWhole "scan_bc" "scan_whole")) ++
  (([(.long, "scan_y/distance")] ++ ([(.long, "scan_y/query")] ++ ([(.long, "scan_y/unit")] ++ ([(.long, "scan_y/window")] ++ [(.long, "scan_y/key")])))) ++ (codedTags scanGated "scan_g" "scan_gated" ++ normTags "norm_scan"))))))
def plates : List Plate := let K : Scan := ⟨0, 0⟩; let B : Batch := ⟨0, 0, 0, false⟩; let z := (K.gates B 0).relaid
  let g := (K.xGates B 0).relaid; let n := (K.xs B 0).relaid; let g' := (K.bcGates B 0).relaid; let n' := (K.lows B 0).relaid
  [single z z.given, double g n g.given (g.value * n.given 13), double g' n' g'.given (g'.value * n'.given 119)]
def tabs : List Tab := let K : Scan := ⟨0, 0⟩; let B : Batch := ⟨0, 0, 0, false⟩; [K.margins B 0, K.outs B 0].map (·.relaid.coded)
/-- **The mixer.** -/
def part : Part where
  update := K.output Z
  shapes := K.shapes Z
  range key := if key = "scan_rate" then (-128, 128, 20) else if key = "scan_numbers" then (0, K.frame.width, 64) else (1 - 2 ^ 128, 2 ^ 128 - 1, 133)
  once := K.once
  onceKeys := ["scan_numbers/limbs0", "scan_numbers/limbs1", "scan_rate/limbs0", "scan_rate/limbs1", "scan_numbers/limbs2"]
  adding := [("scan_out", .on [Z.d] :: K.channels)]
  Fit := K.Fit
  data := K.data
  updateEx B i _ := K.updateEx Z B i
  rules B i x := .all (K.ruled Z B i x)
  more B i x := .all (K.kept Z B i x)
  tabs := tabs
  plates := plates
  tags := tags
  longKeys := []
  blank i := (⟨.weight, i, "scan_numbers"⟩, [number, piece, Axis.limb 4], .num K.members * (is piece 0 * (.num (2 ^ 11) * (is number 0 * is (Axis.limb 4) 2) + .num (2 ^ 55) * (is number 1 * is (Axis.limb 4) 1)))) ::
    (K.shapes Z).dropLast.map fun q => (⟨.weight, i, q.1⟩, Axis.limb 4 :: (q.2.mapIdx fun k x => ⟨x.top, 100 + k⟩).reverse |>.reverse, 0)
  naming B := {
    name n := if (n.kind = .weight ∨ n.kind = .long) ∧ n.key ∈ (K.matrices Z).map (·.1) then some (s!"layer{n.layer}/rest/{n.key}", 0) else none
    axes := [(K.group, "group"), (K.member, "fellow twin"), (lane64, "channel*"), (states, "state*"), (tap, "tap"), (which, "either"), (edge, "edge"), (mark B, "mark*"), (mark B, "marks mark"), (back, "back"), (K.seat, "side1 side2 side3"),
      (Axis.limb 5, "limb5"), (Axis.limb 10, "limb10"), (Axis.limb 13, "limb13"), (Axis.limb 14, "limb14")] }
end KL.Bf16.Mix.Scan
