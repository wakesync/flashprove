-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SuperMambaRules.lean: the Mamba block's tables and rules (functions/super: gadgets.py, mamba.py, steps.py, scan.py, ranges.py). -/
import KL.SuperMambaF
import KL.SuperSite
import KL.MambaRules
namespace KL.Super
open Spec
open Nemotron (Layer Pieces laid prescribed divide each tok earlier cell)
open Nemotron.Axis Axis

/-! ## Gadgets, on the planes from f on -/
namespace Silu
variable (S : Silu) (t : Cell) (f : ℕ)
/-- The number of a run's marker among the marks. That of the first run isn't laid. -/
def first (r : ℕ) : ℕ := ((List.range r).map fun j => 1 + (S.run j).more.length).sum
def signAt : ℕ := f + S.total + S.first S.runs.length - 1
def sign : Ex := t.plane (S.signAt f)
/-- The argument is past the last piece. -/
def level : Ex := t.plane (S.signAt f + 1)
/-- Planes are stored XOR the sign. -/
def form (k : ℕ) (cs : List ℤ) : Ex := t.form k cs - .num cs.sum * S.sign t f
def later : Ex := .upTo (S.runs.length - 1) fun r => t.plane (f + S.total + S.first (r + 1) - 1) - S.sign t f
def marker : ℕ → Ex | 0 => 1 - 2 * S.sign t f - S.later t f | r + 1 => t.plane (f + S.total + S.first (r + 1) - 1) - S.sign t f
def pick (v : Run → ℤ) (vs : Run → List ℤ) : Ex := .upTo S.runs.length fun r => .num (v (S.run r)) * S.marker t f r + S.form t f (f + S.total + S.first r) (vs (S.run r))
def start : Ex := S.pick t f (·.start) (fun R => (List.range R.more.length).map fun i => 2 ^ (R.width - S.cut + i)) + .num (2 ^ S.held) * S.level t f
def offset (k n : ℕ) : Ex := S.form t f (f + k) ((List.range n).map (2 ^ ·))
def rules (a : Ex) : List Ex := [.num (2 ^ S.cut) * S.start t f + S.offset t f 0 S.total - S.sign t f - a, (S.sign t f + S.later t f) * (S.sign t f + S.later t f - 1),
    S.level t f * (S.sign t f + 1 - t.plane (S.signAt f - 1)), (1 - S.level t f - S.sign t f) * Nemotron.ones t (f + (S.cut + S.held)) (S.total - (S.cut + S.held))] ++
  (((List.range S.total).filter (· ∈ S.runs.map (·.width))).map fun w => S.pick t f (fun R => if R.width = w then 1 else 0) (fun _ => []) * S.form t f (f + w) (List.replicate (S.total - w) 1)) ++
  ((List.range S.runs.length).filter fun r => (S.run r).more ≠ []).map fun r => (1 - 2 * S.sign t f - S.marker t f r) * S.form t f (f + S.total + S.first r) ((S.run r).more.map fun _ => 1)
def read : Ex := S.start t f + S.offset t f S.cut S.held
def slopes : Ex := S.pick t f (·.slope) (·.more.map (·.1)) - .num (2 ^ S.slope) * S.level t f
def lever : Ex := S.read t f - (S.pick t f (·.zero) (·.more.map (·.2)) + .num (2 * S.most) * S.level t f)
def plus : Ex := .num (2 ^ (S.slope - 1)) * S.read t f + S.form t f (f + (S.cut - S.slope)) ((List.range S.slope).map fun i => (2 ^ i + 1) / 2)
def top : Ex := S.slopes t f * S.lever t f + S.plus t f
/-- With the stored result. -/
def all (a out : Ex) : List Ex := shifted t (S.signAt f + 2) S.shift out (S.top t f) :: S.rules t f a
end Silu
namespace Doubling
variable (D : Doubling) (t : Cell) (f : ℕ)
def stepAt : ℕ := f + (22 - D.coarse)
def octaveAt : ℕ := D.stepAt f + (2 ^ D.coarse - 1)
def octave : Ex := D.octaves.value t (D.octaveAt f)
def argument : Ex := t.number f (22 - D.coarse) + .num (2 ^ (22 - D.coarse)) * (upTo (2 ^ D.coarse)).value t (D.stepAt f) + .num (2 ^ 22) * D.octave t f
def rules (a : Ex) : List Ex := (D.argument t f - a) :: ((upTo (2 ^ D.coarse)).entry t (D.stepAt f) ++ D.octaves.entry t (D.octaveAt f))
def inside : Ex := (upTo (2 ^ D.coarse)).pick t (D.stepAt f) (D.steps.getD · 0) + t.number (D.stepAt f - D.read) D.read
def byOctave (v : ℕ → ℤ) : Ex := D.octaves.pick t (D.octaveAt f) v
def out : Ex := D.byOctave t f (2 ^ · / 2) * D.inside t f
def under (n : ℤ) : Ex := D.byOctave t f fun i => if D.octaves.start i < n then 1 else 0
end Doubling
/-- Fields: the root less 1, what is over its square, and what is under the next. -/
def rootRules (t : Cell) (bits cut : ℕ) (a : Ex) : List Ex :=
  [.num (4 ^ cut) * (t.number 0 bits * t.number 0 bits) + t.number bits (2 * cut + bits + 1) - a, t.number (bits + 2 * cut) (bits + 1) + t.number (2 * bits + 2 * cut + 1) (bits + 1) - 2 * t.number 0 bits]

namespace MambaRules
open KL.Mamba (known truth recentInside previous past)
variable (B : Batch) (i : ℕ) (finer : Bool) (s : Site)
abbrev upper : Var := ⟨1, 68⟩
abbrev high : Var := ⟨31, 69⟩
def data : Data := KL.Mamba.data B ++ List.map (fun q => (⟨.data, 0, q.1⟩, q.2))
  [("super/less_mark", [B.spans - 1, 31], truth fun a b _ => a < b), ("super/same_mark", [B.spans - 1, 31], truth fun a b _ => a = b),
   ("super/less_upper", [1, 31], truth fun a b _ => a < b), ("super/same_upper", [1, 31], truth fun a b _ => a = b), ("super/same_high", [31, 31], truth fun a b _ => a = b)]
def heads : List Var := [group, head]
def channels : List Var := [group, head, channel]
def states : List Var := [group, side, state]
def convolved (name : String) (fs : List Var) : Ex :=
  .sums [tap, keyspan B, key] (known "mamba/recent" [[tap, B.span, pos], [keyspan B, key]] * recentInside B * matrix i (name ++ "_taps") (fs ++ [tap]) *
    timesCoded i (.leaf (s.name "features") (earlier B [byte 3, d])) name (each fs) d) + .num (2 ^ 12) * matrix i (name ++ "_bias") fs
def xTab : Tab := let t := entry B i "mamba/x/table" channels
  prescribed t (if finer then 60 else 57) 0 ((xSilu finer).all t 0 (convolved B i s "x" channels) (stored B i "mamba/x/silu" channels)) [cell i "mamba/x/silu"] [whole (cell i "mamba/x/silu") (tok B channels)]
def choices (side : Ix) : Cell := ⟨cell i "mamba/bc/words", tok B [group] ++ [side]⟩
def exponent (s : ℕ) : Ex := (upTo 48).pick (choices B i (.num s)) 0 Shorter.exponent
def choiceRules : Rules := let t := choices B i (.on [side]); let full := stored B i "mamba/bc/silu" states
  laid t 147 1 ([(upTo 48).pick t 0 Shorter.floor + t.number 97 50 - (16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full),
    t.number 47 50 + t.number 97 50 + 1 + (upTo 48).pick t 0 Shorter.floor - (upTo 48).pick t 0 fun e => Shorter.floor (e + 1)] ++ (upTo 48).entry t 0)
def bcTab : Tab := let t := entry B i "mamba/bc/table" states; let full := stored B i "mamba/bc/silu" states
  prescribed t 98 0 (shifted t 83 15 (stored B i "mamba/bc/shifted" states) (full * (upTo 48).pick (choices B i (.on [side])) 0 Shorter.factor) ::
    bcSilu.all t 0 (convolved B i s "bc" states) full) [cell i "mamba/bc/silu", cell i "mamba/bc/shifted"] [whole (cell i "mamba/bc/silu") (tok B states), whole (cell i "mamba/bc/shifted") (tok B states)]

/-! The words of a token and head. The state's fields: depth, jump, forced, slack, the coming jump, the gain, and the total, age and length by that jump. -/
def stateAt (ixs : List Ix) : Cell := ⟨cell i "mamba/steps/state", ixs⟩
def own : Cell := stateAt i (tok B heads)
def steps : Cell := entry B i "mamba/steps/step_words" heads
def weighed : Cell := entry B i "mamba/steps/weight_words" heads
def gains : Cell := entry B i "mamba/steps/gain_words" heads
def jumps : Pieces := ⟨[0, 1, 2], [0, 0, 4], 4, 2⟩
def above : Pieces := ⟨[0, 8], [3, 6], 6, 1⟩
def coming (t : Cell) (k : ℕ) : Ex := (upTo 3).pick t 41 fun j => if j = k then 1 else 0
def total (t : Cell) (cut : ℕ) : Ex := t.number (85 + cut) (39 - cut) + t.number (124 + cut) (39 - cut) - .num (2 ^ (36 - cut))
def carried (t : Cell) (cut : ℕ) : Ex := t.number (85 + cut) (39 - cut) - .num (2 ^ (36 - cut)) * coming t 0 + t.number (132 + cut) (31 - cut) - .num (2 ^ (28 - cut)) * (1 - coming t 0)
def age (m : ℕ) (t : Cell) : Ex := t.number 163 (10 + m) + t.number (173 + m) (10 + m) + t.number (183 + 2 * m) (10 + m)
def length (m : ℕ) (t : Cell) : Ex := t.number (193 + 3 * m) (10 + m) + t.number (203 + 4 * m) (10 + m)
def rate : Ex := 16 * matrix i "rate" heads
def stepTab : Tab := let t := steps B i
  prescribed t 155 1 (logStep.rules t 0 (matrix i "step_scale" heads * timesCoded i (s.features B) "step" (each heads) d + matrix i "step_bias" heads) ++ decaying.rules t 78 (logStep.out t 0 + rate i))
def weightTab : Tab := let t := weighed B i
  prescribed t 109 1 (weighing.rules t 0 (decaying.argument (steps B i) 78 - rate i + (exponent B i 0 + .num (2 ^ 22 * 44)) - (own B i).number 4 28))
def gainTab : Tab := let t := gains B i; let within := gaining.inside t 0
  prescribed t 256 0 (gaining.rules t 0 ((own B i).number 4 28 + (exponent B i 1 - .num (2 ^ 22 * 22))) ++ (above.value t 178 - (gaining.octave t 0 - matrix i "floor" heads)) :: above.entry t 178 ++
    [t.number 230 13 + t.number 243 13 + 1 - within, t.number 185 45 * within + t.number 230 13 - (matrix i "skip" heads * gaining.byOctave t 0 (fun j => 2 ^ (41 - (j - 1))) + .num (2 ^ 44) * within)])
def opening : Ex := if B.packed then starts B * .tie (var pos) (num 0) else .tie (radix [B.span, pos]) (num 0)
/-- Seven numbers side by side. -/
def beside (m : ℕ) (l : List Ex) : Ex := .total (l.zipWith (fun a k => .num (2 ^ k) * a) [0, 41, 53 + m, 65 + 2 * m, 68 + 2 * m, 70 + 2 * m, 73 + 2 * m])
def now (m : ℕ) (t u u' v : Cell) : Ex := beside m [total t 0 - weighing.out u' 0, age m t, length m t, t.number 36 2, t.plane 38, t.number 39 2 - weighing.under u' 0 10 - v.plane 184,
  t.number 0 32 - .num (2 ^ 29) * jumps.value t 32 + decaying.out u 78]
def before (m : ℕ) (t : Cell) : Ex := beside m [carried t 0, t.number 163 (10 + m) + coming t 0, t.number (193 + 3 * m) (10 + m) + t.number (173 + m) (10 + m) + coming t 1, t.number 41 2, t.plane 123 + t.plane 162, 0, t.number 0 32]
def stateRules : Rules := let t := own B i; let m := more B
  laid t (213 + 5 * m) (3 - m) ([now m t (steps B i) (weighed B i) (gains B i) - previous B (before m (stateAt i (earlier B heads))) - .num (2 ^ (65 + 2 * m) * 2 - 2 ^ (73 + 2 * m) * 2 ^ 29) * opening B, gaining.out (gains B i) 0 - t.number 43 42,
    t.plane 38 * jumps.pick t 32 (fun j => if j = 0 then 1 else 0), (jumps.value t 32 - t.plane 38) * t.plane 40,
    (1 - coming t 0) * (t.number 85 39 + t.number 163 (10 + m) + t.number (193 + 3 * m) (10 + m)), coming t 0 * (t.number 124 39 + t.number (203 + 4 * m) (10 + m)), (1 - coming t 1) * t.number (173 + m) (10 + m), (1 - coming t 2) * t.number (183 + 2 * m) (10 + m)] ++
    jumps.entry t 32 ++ (upTo 3).entry t 41)
abbrev window : Var := ⟨1, 67⟩
def weight (on : List Ix) (k : ℕ) : Ex := .leaf (cell i "mamba/steps/weights") (on ++ [.num k])
/-- A weight is the step of the total. -/
def weightRule : Ex := let step cut := total (own B i) cut - previous B (carried (stateAt i (earlier B heads)) cut)
  .leaf (cell i "mamba/steps/weights") (tok B heads ++ [.on [window]]) - (.tie (var window) (num 0) * step 17 + .tie (var window) (num 1) * step 25)
def marksAt (edge mark : Ix) : Cell := ⟨cell i "mamba/steps/marks", tok B heads ++ [edge, mark]⟩
/-- The marks are slots of one place, so the rules have the bits of all. -/
def marksTab : Tab := let t := marksAt B i (.on [edge]) (.on [mark]); let m := more B
  ⟨t, 2 + m, [], { zero := [if m = 0 then .sum mark (t.plane 0 + 64 * t.plane 1) - 65 else .sum mark (t.plane 0 + 64 * t.plane 1 + 4096 * t.plane 2) - 4161,
                     .sum mark (known "mamba/count" [[mark]] * ((if m = 0 then 0 else 1024 * t.plane 0) + 32 * t.plane m + t.plane (m + 1))) -
                       (known "mamba/count_rows" [[B.span], [pos]] - age m (own B i) - .tie (var edge) (num 1) * length m (own B i))]
                   bits := (t, 2 + m) :: (List.range 32).map fun k => (marksAt B i (.on [edge]) (.num k), 2 + m) }⟩
/-- The key lies ahead of the edge. In long slots a span has two digits. -/
def ahead (k : ℕ) : Ex := let at' (j name v) := Ex.sum mark ((marksAt B i (.num k) (.on [mark])).plane j * known name [[v], [mark]])
  if more B = 0 then at' 0 "super/less_mark" (keyspan B) + at' 0 "super/same_mark" (keyspan B) * at' 1 "mamba/less" key
  else .sums [upper, high] (.tie (var (keyspan B)) (radix [upper, high]) *
    (at' 0 "super/less_upper" upper + at' 0 "super/same_upper" upper * at' 1 "mamba/less" high + at' 0 "super/same_upper" upper * at' 1 "super/same_high" high * at' 2 "mamba/less" key))
def pairs : Ex := (past B - ahead B i 0) * weight i (earlier B heads) 0 + (ahead B i 0 - ahead B i 1) * weight i (earlier B heads) 1
def matched : Ex := .sum state (.leaf (cell i "mamba/bc/shifted") (tok B [group] ++ [.num 1, .on [state]]) * .leaf (cell i "mamba/bc/shifted") (earlier B [group] ++ [.num 0, .on [state]]))
def scan : Ex := .sums [keyspan B, key] (pairs B i * (matched B i * .leaf (cell i "mamba/x/silu") (earlier B channels)))

/-! The gate -/
def lengths : Cell := entry B i "mamba/gate/lengths" heads
def holder : Cell := entry B i "mamba/gate/length" heads
def roots : Cell := entry B i "mamba/gate/root" [group]
def factors : Cell := entry B i "mamba/gate/factor" [group]
def multipliers : Cell := entry B i "mamba/gate/multipliers" heads
def multiplier : Ex := if finer then (multipliers B i).number 45 50 else (multipliers B i).number 47 48 + 1
def gateTab : Tab := let t := entry B i "mamba/gate/table" channels; let at' k := stored B i k channels
  prescribed t (if finer then 124 else 120) 0 ([shifted t 0 30 (at' "mamba/gate/y") (scan B i + ((gains B i).number 185 45 - .num (2 ^ 44)) * at' "mamba/x/silu"),
    at' "mamba/gate/sums" - at' "mamba/gate/y" * at' "mamba/gate/silu", shifted t (if finer then 87 else 78) (Gate.cut finer) (at' "mamba/gate/normed") (at' "mamba/gate/sums" * multiplier B i finer)] ++
    (zSilu finer).all t 30 (matrix i "z_scale" channels * timesCoded i (s.features B) "z" (each channels) d) (at' "mamba/gate/silu"))
    (["mamba/gate/y", "mamba/gate/silu", "mamba/gate/sums", "mamba/gate/normed"].map (cell i)) 
    ([("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)].map fun k => whole (cell i k.1) (tok B channels) k.2)
def squareRule : Ex := let g := stored B i "mamba/gate/sums" channels; stored B i "mamba/gate/squares" heads - .sum channel (g * g)
def lengthTab : Tab := let t := lengths B i
  prescribed t 170 2 (rootRules t 52 6 (stored B i "mamba/gate/squares" heads))
def multiplierTab : Tab := prescribed (multipliers B i) 95 1 [(multipliers B i).number 0 95 - (factors B i).number 0 53 * (own B i).number 43 42]
def tabs : List Tab := [xTab B i finer s, bcTab B i s, stepTab B i s, gainTab B i, marksTab B i, gateTab B i finer s, lengthTab B i, multiplierTab B i, weightTab B i]
def hashed : List Rules := let l := (holder B i).number 35 59
  [choiceRules B i, stateRules B i, { zero := [weightRule B i, squareRule B i] }, laid (roots B i) 191 1 (rootRules (roots B i) 63 0 (.sum head (l * l) + .num (2 ^ 42 / 100000))),
   laid (factors B i) 179 1 (divide (factors B i) 0 53 63 (.num (Gate.unit finer)) ((roots B i).number 0 63 + 1)),
   laid (holder B i) 94 0 [(holder B i).number 0 94 - (((lengths B i).number 0 52 + 1) * (own B i).number 43 42 + .num (2 ^ 34))]]
def rules : Rules := .all ((tabs B i finer s).map (·.own) ++ hashed B i finer)
def update : Ex := .sums [group, head] (times i (stored B i "mamba/gate/normed" channels) (Mamba.last finer) (each [d, group, head]) channel)
/-- The sizes of whole tensors that an honest prover keeps. -/
def promised : Rules :=
  { within := [("x/silu", channels, if finer then 21 else 20), ("bc/silu", states, 20), ("bc/shifted", states, 13), ("gate/silu", channels, if finer then 20 else 21), ("gate/y", channels, if finer then 36 else 35),
      ("gate/normed", channels, if finer then 23 else 15)].map
      fun q => (cell i ("mamba/" ++ q.1), tok B q.2.1, -2 ^ q.2.2, 2 ^ q.2.2) }

/-! The format -/
def weights : List Weight :=
  [meets "x" channels, two' "x_taps" channels [tap] (.total 30400 3 3 none), upTo' "x_bias" channels 5000000 4, meets "bc" states, two' "bc_taps" states [tap] (.total 30720 3 3 none),
   upTo' "bc_bias" states (2 ^ 22) 4, meets "z" channels, upTo' "z_scale" channels 64,
   meets "step" heads, upTo' "step_scale" heads 31, three "step_bias" heads, three "rate" heads, three "skip" heads, upTo' "floor" heads 9]
def lastWeights : List Weight := if finer then three "wide_out" [d] channels (.length 9955842 7) :: cutWords "wide_out" 4096 else two' "out" [d] channels (.length (2 ^ 18) 6) :: cutWords "out" 256
/-- The skip over the gain fits its planes at every level from the floor on. -/
def Extra (w : Layer) : Prop := ∀ g ≤ 7, ∀ h ≤ 15, 0 ≤ w "floor" [g, h] ∧ |w "skip" [g, h]| ≤ 32735 * 2 ^ (w "floor" [g, h]).toNat
def floorBit (k : ℕ) : Ex := .leaf (cell i "floor/limbs0") (.num k :: each heads)
def once : Rules := let most := 32735 * ((1 + floorBit i 0) * (1 + 3 * floorBit i 1) * (1 + 15 * floorBit i 2) * (1 + 255 * floorBit i 3))
  .all [{ zero := [matrix i "floor" heads - .upTo 4 fun k => .num (2 ^ k) * floorBit i k], within := [(cell i "floor/limbs0", each (limb 4 :: heads), 0, 1)] },
    room (cell i "floor/limbs1") heads 4 (most + matrix i "skip" heads), room (cell i "floor/limbs2") heads 4 (most - matrix i "skip" heads)]
def axes : List (Var × String) := [(tap, "tap"), (group, "group"), (head, "head*"), (channel, "channel*"), (side, "side"), (state, "state*"), (edge, "edge"), (mark, "mark"), (window, "window"), (upper, "upper_span"), (high, "high_span")]
end MambaRules
end KL.Super
