-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridMambaRules.lean: the Mamba block's tables and rules; x and the gate have the cells of their kind, under the number j. After SuperMambaRules. -/
import KL.HybridSite
import KL.SuperMambaRules
namespace KL.Super.Hybrid.MambaRules
open Spec
open Nemotron (Layer Pieces laid prescribed divide each tok earlier cell)
open Nemotron.Axis Super.Axis
open Super.MambaRules (high stateAt jumps above coming total carried age length opening now before window weight)
open KL.Mamba (known truth recentInside previous past)
variable [Shape] (B : Batch) (i j : ℕ) (finer : Bool) (s : Source) (ε : Ex)
omit [Shape] in
abbrev upper : Var := ⟨max 1 ((B.spans - 1) / 32), 68⟩
omit [Shape] in
def data : Data := KL.Mamba.data B ++ List.map (fun q => (⟨.data, 0, q.1⟩, q.2))
  [("super/less_mark", [B.spans - 1, 31], truth fun a b _ => a < b), ("super/same_mark", [B.spans - 1, 31], truth fun a b _ => a = b),
   ("super/less_upper", [(upper B).top, 31], truth fun a b _ => a < b), ("super/same_upper", [(upper B).top, 31], truth fun a b _ => a = b), ("super/same_high", [31, 31], truth fun a b _ => a = b)]
def heads : List Var := [group, head]
def channels : List Var := [group, head, channel]
def states : List Var := [group, side, state]
def convolved (name : String) (fs : List Var) : Ex :=
  .sums [tap, keyspan B, key] (known "mamba/recent" [[tap, B.span, pos], [keyspan B, key]] * recentInside B * matrix i (name ++ "_taps") (fs ++ [tap]) *
    timesCoded i (.leaf (s.name "features") (earlier B [byte 3, d])) name (each fs) d) + .num (2 ^ 12) * matrix i (name ++ "_bias") fs
def xTab : Tab := let t := entry B j "mamba/x/table" channels
  prescribed t (if finer then 60 else 57) 0 ((xSilu finer).all t 0 (convolved B i s "x" channels) (stored B j "mamba/x/silu" channels)) [cell j "mamba/x/silu"] [whole (cell j "mamba/x/silu") (tok B channels)]
def choices (side : Ix) : Cell := ⟨cell i "mamba/bc/words", tok B [group] ++ [side]⟩
def exponent (s : ℕ) : Ex := (upTo 48).pick (choices B i (.num s)) 0 Shorter.exponent
def choiceRules : Rules := let t := choices B i (.on [side]); let full := stored B i "mamba/bc/silu" states
  laid t 147 1 ([(upTo 48).pick t 0 Shorter.floor + t.number 97 50 - (16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full),
    t.number 47 50 + t.number 97 50 + 1 + (upTo 48).pick t 0 Shorter.floor - (upTo 48).pick t 0 fun e => Shorter.floor (e + 1)] ++ (upTo 48).entry t 0)
def bcTab : Tab := let t := entry B i "mamba/bc/table" states; let full := stored B i "mamba/bc/silu" states
  prescribed t 98 0 (shifted t 83 15 (stored B i "mamba/bc/shifted" states) (full * (upTo 48).pick (choices B i (.on [side])) 0 Shorter.factor) ::
    bcSilu.all t 0 (convolved B i s "bc" states) full) [cell i "mamba/bc/silu", cell i "mamba/bc/shifted"] [whole (cell i "mamba/bc/silu") (tok B states), whole (cell i "mamba/bc/shifted") (tok B states)]

/-! The words of a token and head. The state's fields: depth, jump, forced, slack, the coming jump, the gain, and the total, age and length by that jump. -/
def own : Cell := stateAt i (tok B heads)
def steps : Cell := entry B i "mamba/steps/step_words" heads
def weighed : Cell := entry B i "mamba/steps/weight_words" heads
def gains : Cell := entry B i "mamba/steps/gain_words" heads
def rate : Ex := 16 * matrix i "rate" heads
def stepTab : Tab := let t := steps B i
  prescribed t 155 1 (logStep.rules t 0 (matrix i "step_scale" heads * timesCoded i (s.features B) "step" (each heads) d + matrix i "step_bias" heads) ++ decaying.rules t 78 (logStep.out t 0 + rate i))
def weightTab : Tab := let t := weighed B i
  prescribed t 109 1 (weighing.rules t 0 (decaying.argument (steps B i) 78 - rate i + (exponent B i 0 + .num (2 ^ 22 * 44)) - (own B i).number 4 28))
def gainTab : Tab := let t := gains B i; let within := gaining.inside t 0
  prescribed t 256 0 (gaining.rules t 0 ((own B i).number 4 28 + (exponent B i 1 - .num (2 ^ 22 * 22))) ++ (above.value t 178 - (gaining.octave t 0 - matrix i "floor" heads)) :: above.entry t 178 ++
    [t.number 230 13 + t.number 243 13 + 1 - within, t.number 185 45 * within + t.number 230 13 - (matrix i "skip" heads * gaining.byOctave t 0 (fun n => 2 ^ (41 - (n - 1))) + .num (2 ^ 44) * within)])
def stateRules : Rules := let t := own B i; let m := more B
  laid t (213 + 5 * m) (3 - m) ([now m t (steps B i) (weighed B i) (gains B i) - previous B (before m (stateAt i (earlier B heads))) - .num (2 ^ (65 + 2 * m) * 2 - 2 ^ (73 + 2 * m) * 2 ^ 29) * opening B, gaining.out (gains B i) 0 - t.number 43 42,
    t.plane 38 * jumps.pick t 32 (fun n => if n = 0 then 1 else 0), (jumps.value t 32 - t.plane 38) * t.plane 40,
    (1 - coming t 0) * (t.number 85 39 + t.number 163 (10 + m) + t.number (193 + 3 * m) (10 + m)), coming t 0 * (t.number 124 39 + t.number (203 + 4 * m) (10 + m)), (1 - coming t 1) * t.number (173 + m) (10 + m), (1 - coming t 2) * t.number (183 + 2 * m) (10 + m)] ++
    jumps.entry t 32 ++ (upTo 3).entry t 41)
/-- A weight is the step of the total. -/
def weightRule : Ex := let step cut := total (own B i) cut - previous B (carried (stateAt i (earlier B heads)) cut)
  .leaf (cell i "mamba/steps/weights") (tok B heads ++ [.on [window]]) - (.tie (var window) (num 0) * step 17 + .tie (var window) (num 1) * step 25)
def marksAt (edge mark : Ix) : Cell := ⟨cell i "mamba/steps/marks", tok B heads ++ [edge, mark]⟩
/-- The marks are slots of one place, so the rules have the bits of all. -/
def marksTab : Tab := let t := marksAt B i (.on [edge]) (.on [mark]); let m := more B; let n := min m 1
  ⟨t, 2 + n, [], { zero := [if m = 0 then .sum mark (t.plane 0 + 64 * t.plane 1) - 65 else .sum mark (t.plane 0 + 64 * t.plane 1 + 4096 * t.plane 2) - 4161,
                     .sum mark (known "mamba/count" [[mark]] * ((if m = 0 then 0 else 1024 * t.plane 0) + 32 * t.plane n + t.plane (n + 1))) -
                       (known "mamba/count_rows" [[B.span], [pos]] - age m (own B i) - .tie (var edge) (num 1) * length m (own B i))]
                   bits := (t, 2 + n) :: (List.range 32).map fun k => (marksAt B i (.on [edge]) (.num k), 2 + n) }⟩
/-- The key lies ahead of the edge. In long slots a span has two digits. -/
def ahead (k : ℕ) : Ex := let at' (n name v) := Ex.sum mark ((marksAt B i (.num k) (.on [mark])).plane n * known name [[v], [mark]])
  if more B = 0 then at' 0 "super/less_mark" (keyspan B) + at' 0 "super/same_mark" (keyspan B) * at' 1 "mamba/less" key
  else .sums [upper B, high] (.tie (var (keyspan B)) (radix [upper B, high]) *
    (at' 0 "super/less_upper" (upper B) + at' 0 "super/same_upper" (upper B) * at' 1 "mamba/less" high + at' 0 "super/same_upper" (upper B) * at' 1 "super/same_high" high * at' 2 "mamba/less" key))
def pairs : Ex := (past B - ahead B i 0) * weight i (earlier B heads) 0 + (ahead B i 0 - ahead B i 1) * weight i (earlier B heads) 1
def matched : Ex := .sum state (.leaf (cell i "mamba/bc/shifted") (tok B [group] ++ [.num 1, .on [state]]) * .leaf (cell i "mamba/bc/shifted") (earlier B [group] ++ [.num 0, .on [state]]))
def scan : Ex := .sums [keyspan B, key] (pairs B i * (matched B i * .leaf (cell j "mamba/x/silu") (earlier B channels)))

/-! The gate -/
def lengths : Cell := entry B j "mamba/gate/lengths" heads
def holder : Cell := entry B j "mamba/gate/length" heads
def roots : Cell := entry B j "mamba/gate/root" [group]
def factors : Cell := entry B j "mamba/gate/factor" [group]
def multipliers : Cell := entry B j "mamba/gate/multipliers" heads
def multiplier : Ex := if finer then (multipliers B j).number 45 50 else (multipliers B j).number 47 48 + 1
def gateTab : Tab := let t := entry B j "mamba/gate/table" channels; let at' k := stored B j k channels
  prescribed t (if finer then 124 else 120) 0 ([shifted t 0 30 (at' "mamba/gate/y") (scan B i j + ((gains B i).number 185 45 - .num (2 ^ 44)) * at' "mamba/x/silu"),
    at' "mamba/gate/sums" - at' "mamba/gate/y" * at' "mamba/gate/silu", shifted t (if finer then 87 else 78) (Super.Gate.cut finer) (at' "mamba/gate/normed") (at' "mamba/gate/sums" * multiplier B j finer)] ++
    (zSilu finer).all t 30 (matrix i "z_scale" channels * timesCoded i (s.features B) "z" (each channels) d) (at' "mamba/gate/silu"))
    (["mamba/gate/y", "mamba/gate/silu", "mamba/gate/sums", "mamba/gate/normed"].map (cell j))
    ([("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)].map fun k => whole (cell j k.1) (tok B channels) k.2)
def squareRule : Ex := let g := stored B j "mamba/gate/sums" channels; stored B j "mamba/gate/squares" heads - .sum channel (g * g)
def lengthTab : Tab := let t := lengths B j
  prescribed t 170 2 (rootRules t 52 6 (stored B j "mamba/gate/squares" heads))
def multiplierTab : Tab := prescribed (multipliers B j) 95 1 [(multipliers B j).number 0 95 - (factors B j).number 0 53 * (own B i).number 43 42]
def tabs : List Tab := [bcTab B i s, stepTab B i s, gainTab B i, marksTab B i, weightTab B i]
def hashed : List Rules := [choiceRules B i, stateRules B i, { zero := [weightRule B i] }]
def ownTabs : List Tab := [xTab B i j finer s, gateTab B i j finer s, lengthTab B j, multiplierTab B i j]
def norm : List Rules := let l := (holder B j).number 35 59
  [laid (roots B j) 191 1 (rootRules (roots B j) 63 0 (.sum head (l * l) + ε)),
   laid (factors B j) 179 1 (divide (factors B j) 0 53 63 (.num (Super.Gate.unit finer)) ((roots B j).number 0 63 + 1)),
   laid (holder B j) 94 0 [(holder B j).number 0 94 - (((lengths B j).number 0 52 + 1) * (own B i).number 43 42 + .num (2 ^ 34))]]
def rules : Rules := .all ((tabs B i s).map (·.own) ++ hashed B i)
def ownRules : Rules := .all ((ownTabs B i j finer s).map (·.own) ++ { zero := [squareRule B j] } :: norm B i j finer ε)
def update : Ex := .sums [group, head] (times i (stored B j "mamba/gate/normed" channels) (Super.Mamba.last finer) (each [d, group, head]) channel)
/-- The sizes of whole tensors that an honest prover keeps. -/
def promised : Rules := { within := [(cell i "mamba/bc/silu", tok B states, -2 ^ 20, 2 ^ 20), (cell i "mamba/bc/shifted", tok B states, -2 ^ 13, 2 ^ 13)] }
def ownPromised : Rules :=
  { within := [("x/silu", channels, if finer then 21 else 20), ("gate/silu", channels, if finer then 20 else 21), ("gate/y", channels, if finer then 36 else 35),
      ("gate/normed", channels, if finer then 23 else 15)].map
      fun q => (cell j ("mamba/" ++ q.1), tok B q.2.1, -2 ^ q.2.2, 2 ^ q.2.2) }

/-! The format -/
def weights : List Weight :=
  [meets "x" channels, two' "x_taps" channels [tap] (.total 30400), upTo' "x_bias" channels 5000000, meets "bc" states, two' "bc_taps" states [tap] (.total 30720),
   upTo' "bc_bias" states (2 ^ 22), meets "z" channels, upTo' "z_scale" channels 64,
   meets "step" heads, upTo' "step_scale" heads 31, three "step_bias" heads, three "rate" heads, three "skip" heads, upTo' "floor" heads 9]
def lastWeights : List Weight := if finer then three "wide_out" [d] channels (.length 9955842 8 [group]) :: cutWords "wide_out" 4096 else two' "out" [d] channels (.length (2 ^ 18) 8 [group]) :: cutWords "out" 256
/-- The skip over the gain fits its planes at every level from the floor on. -/
def Extra (w : Layer) : Prop := ∀ g ≤ group.top, ∀ h ≤ head.top, 0 ≤ w "floor" [g, h] ∧ |w "skip" [g, h]| ≤ 32735 * 2 ^ (w "floor" [g, h]).toNat
def floorBit (k : ℕ) : Ex := .leaf (cell i "floor/limbs0") (.num k :: each heads)
def once : Rules := let most := 32735 * ((1 + floorBit i 0) * (1 + 3 * floorBit i 1) * (1 + 15 * floorBit i 2) * (1 + 255 * floorBit i 3))
  .all [{ zero := [matrix i "floor" heads - .upTo 4 fun k => .num (2 ^ k) * floorBit i k], within := [(cell i "floor/limbs0", each (limb 4 :: heads), 0, 1)] },
    room (cell i "floor/limbs1") heads 4 (most + matrix i "skip" heads), room (cell i "floor/limbs2") heads 4 (most - matrix i "skip" heads)]
end KL.Super.Hybrid.MambaRules
