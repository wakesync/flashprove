-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of state space blocks, near and far, in one form. -/
import KL.ReachMambaRules
namespace Readable.Direct.Mamba
open KL KL.Spec KL.Super
open KL.Super.Hybrid (Shape Source head d)
open Nemotron (laid prescribed divide each tok cell)
open Nemotron.Axis hiding d group head
open Super.Axis
open Super.MambaRules (stateAt jumps above coming total carried age length beside window weight)
/-- What differs: the groups' variable, further bits, keys, weights, and the sums that are handed in. -/
class Scene where
  (B : Batch) (g : Var) (far : Bool) (m : ℕ) (keys : List Var) (earlier : List Var → List Ix) (w : String → List Var → Ex)
  (back opening numbered past x bc z step : Ex) (ahead : ℕ → Ex) (marks : Tab)
namespace Scene
variable [Shape] (S : Scene) (i j : ℕ) (finer : Bool) (ε : Ex)
def heads : List Var := [S.g, head]
def channels : List Var := [S.g, head, channel]
def states : List Var := [S.g, side, state]
def previous (a : Ex) : Ex := .sums S.keys (S.back * a)
def xTab : Tab := let t := entry S.B j "mamba/x/table" S.channels
  prescribed t (if finer then 60 else 57) 0 ((xSilu finer).all t 0 (S.x + .num (2 ^ 12) * S.w "x_bias" [head, channel]) (stored S.B j "mamba/x/silu" S.channels))
    [cell j "mamba/x/silu"] [whole (cell j "mamba/x/silu") (tok S.B S.channels)]
def choices (side : Ix) : Cell := ⟨cell i "mamba/bc/words", tok S.B [S.g] ++ [side]⟩
def exponent (s : ℕ) : Ex := (upTo 48).pick (S.choices i (.num s)) 0 Shorter.exponent
def choiceRules : Rules := let t := S.choices i (.on [side]); let full := stored S.B i "mamba/bc/silu" S.states
  laid t 147 1 ([(upTo 48).pick t 0 Shorter.floor + t.number 97 50 - (16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full),
    t.number 47 50 + t.number 97 50 + 1 + (upTo 48).pick t 0 Shorter.floor - (upTo 48).pick t 0 fun e => Shorter.floor (e + 1)] ++ (upTo 48).entry t 0)
def bcTab : Tab := let t := entry S.B i "mamba/bc/table" S.states; let full := stored S.B i "mamba/bc/silu" S.states
  prescribed t 98 0 (shifted t 83 15 (stored S.B i "mamba/bc/shifted" S.states) (full * (upTo 48).pick (S.choices i (.on [side])) 0 Shorter.factor) ::
    bcSilu.all t 0 (S.bc + .num (2 ^ 12) * S.w "bc_bias" [side, state]) full) [cell i "mamba/bc/silu", cell i "mamba/bc/shifted"]
    [whole (cell i "mamba/bc/silu") (tok S.B S.states), whole (cell i "mamba/bc/shifted") (tok S.B S.states)]
def own : Cell := stateAt i (tok S.B S.heads)
def old : Cell := stateAt i (S.earlier [head])
def steps : Cell := entry S.B i "mamba/steps/step_words" S.heads
def weighed : Cell := entry S.B i "mamba/steps/weight_words" S.heads
def gains : Cell := entry S.B i "mamba/steps/gain_words" S.heads
def deep (t : Cell) (cut : ℕ) : Ex := if S.far then t.number cut (32 - cut) + .num (2 ^ (32 - cut)) * t.plane (213 + 5 * S.m) else t.number cut (32 - cut)
def curve (L : Lower) : Doubling := if S.far then L.laid else L.plain
def out (L : Lower) (t : Cell) (f : ℕ) : Ex := if S.far then L.out t f else L.plain.out t f
def rate : Ex := 16 * S.w "rate" [head]
def argument : Ex := S.w "step_scale" [head] * S.step + S.w "step_bias" [head]
def stepTab : Tab := let t := S.steps i
  prescribed t (if S.far then 163 else 155) 1 (logStep.rules t 0 S.argument ++ (S.curve fading).rules t 78 (logStep.out t 0 + S.rate))
def weightTab : Tab := let t := S.weighed i
  prescribed t (if S.far then 117 else 109) 1 ((S.curve lighter).rules t 0
    ((S.curve fading).argument (S.steps i) 78 - S.rate + (S.exponent i 0 + .num (2 ^ 22 * 44)) - S.deep (S.own i) 4))
def gainTab : Tab := let t := S.gains i; let within := gaining.inside t 0
  prescribed t 256 0 (gaining.rules t 0 (S.deep (S.own i) 4 + (S.exponent i 1 - .num (2 ^ 22 * 22))) ++ (above.value t 178 - (gaining.octave t 0 - S.w "floor" [head])) :: above.entry t 178 ++
    [t.number 230 13 + t.number 243 13 + 1 - within, t.number 185 45 * within + t.number 230 13 - (S.w "skip" [head] * gaining.byOctave t 0 (fun n => 2 ^ (41 - (n - 1))) + .num (2 ^ 44) * within)])
def now : List Ex := let t := S.own i; let u := S.weighed i
  [total t 0 - S.out lighter u 0, age S.m t, length S.m t, t.number 36 2, t.plane 38, t.number 39 2 - (S.curve lighter).under u 0 10 - (S.gains i).plane 184]
def before : List Ex := let t := S.old i; let m := S.m
  [carried t 0, t.number 163 (10 + m) + coming t 0, t.number (193 + 3 * m) (10 + m) + t.number (173 + m) (10 + m) + coming t 1, t.number 41 2, t.plane 123 + t.plane 162]
def sunk : Ex := S.deep (S.own i) 0 - .num (2 ^ 29) * jumps.value (S.own i) 32 + S.out fading (S.steps i) 78
/-- One rule for the walk, or two. -/
def walk : List Ex := let m := S.m
  if S.far then [beside m (S.now i) - S.previous (beside m (S.before i)) - .num (2 ^ (65 + 2 * m) * 2) * S.opening,
    S.sunk i - S.previous (S.deep (S.old i) 0) - .num (-2 ^ 29) * S.opening]
  else [beside m (S.now i ++ [S.sunk i]) - S.previous (beside m (S.before i ++ [0, S.deep (S.old i) 0])) -
    .num (2 ^ (65 + 2 * m) * 2 - 2 ^ (73 + 2 * m) * 2 ^ 29) * S.opening]
def products : List Ex := let t := S.own i; let m := S.m
  [t.plane 38 * jumps.pick t 32 (fun n => if n = 0 then 1 else 0), (jumps.value t 32 - t.plane 38) * t.plane 40,
    (1 - coming t 0) * (t.number 85 39 + t.number 163 (10 + m) + t.number (193 + 3 * m) (10 + m)), coming t 0 * (t.number 124 39 + t.number (203 + 4 * m) (10 + m)),
    (1 - coming t 1) * t.number (173 + m) (10 + m), (1 - coming t 2) * t.number (183 + 2 * m) (10 + m)]
def gained : Ex := gaining.out (S.gains i) 0 - (S.own i).number 43 42
def stateRules : Rules := let t := S.own i
  laid t ((if S.far then 214 else 213) + 5 * S.m) (if S.far then (10 - S.m) % 4 else 3 - S.m)
    (S.walk i ++ S.gained i :: S.products i ++ jumps.entry t 32 ++ (upTo 3).entry t 41)
def fine : ℕ := if S.far then 4 else 0
def stride (cut : ℕ) : Ex := total (S.own i) (cut - S.fine) - S.previous (carried (S.old i) (cut - S.fine))
def weightRule : Ex := .leaf (cell i "mamba/steps/weights") (tok S.B S.heads ++ [.on [window]]) -
  (.tie (var window) (num 0) * S.stride i 17 + .tie (var window) (num 1) * S.stride i 25)
def marksAt (edge mark : Ix) : Cell := ⟨cell i "mamba/steps/marks", tok S.B S.heads ++ [edge, mark]⟩
def edges : Ex := S.numbered - age S.m (S.own i) - .tie (var edge) (num 1) * length S.m (S.own i)
def pairs : Ex := (S.past - S.ahead 0) * weight i (S.earlier [head]) 0 + (S.ahead 0 - S.ahead 1) * weight i (S.earlier [head]) 1
def matched : Ex := .sum state (.leaf (cell i "mamba/bc/shifted") (tok S.B [S.g] ++ [.num 1, .on [state]]) * .leaf (cell i "mamba/bc/shifted") (S.earlier [] ++ [.num 0, .on [state]]))
def scan : Ex := .sums S.keys (S.pairs i * (S.matched i * .leaf (cell j "mamba/x/silu") (S.earlier [head, channel])))
def skip : Ex := let a := (S.gains i).number 185 45 - .num (2 ^ 44); if S.far then 16 * a else a
def lengths : Cell := entry S.B j "mamba/gate/lengths" S.heads
def holder : Cell := entry S.B j "mamba/gate/length" S.heads
def roots : Cell := entry S.B j "mamba/gate/root" [S.g]
def factors : Cell := entry S.B j "mamba/gate/factor" [S.g]
def multipliers : Cell := entry S.B j "mamba/gate/multipliers" S.heads
def multiplier : Ex := if finer then (S.multipliers j).number 45 50 else (S.multipliers j).number 47 48 + 1
def gateTab : Tab := let t := entry S.B j "mamba/gate/table" S.channels; let at' k := stored S.B j k S.channels; let f := S.fine
  prescribed t ((if finer then 124 else 120) + f) 0 ([shifted t 0 (30 + f) (at' "mamba/gate/y") (S.scan i j + S.skip i * at' "mamba/x/silu"),
    at' "mamba/gate/sums" - at' "mamba/gate/y" * at' "mamba/gate/silu",
    shifted t ((if finer then 87 else 78) + f) (Super.Gate.cut finer) (at' "mamba/gate/normed") (at' "mamba/gate/sums" * S.multiplier j finer)] ++
    (zSilu finer).all t (30 + f) (S.w "z_scale" [head, channel] * S.z) (at' "mamba/gate/silu"))
    (["mamba/gate/y", "mamba/gate/silu", "mamba/gate/sums", "mamba/gate/normed"].map (cell j))
    ([("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)].map fun k => whole (cell j k.1) (tok S.B S.channels) k.2)
def squareRule : Ex := let g := stored S.B j "mamba/gate/sums" S.channels; stored S.B j "mamba/gate/squares" S.heads - .sum channel (g * g)
def lengthTab : Tab := prescribed (S.lengths j) 170 2 (rootRules (S.lengths j) 52 6 (stored S.B j "mamba/gate/squares" S.heads))
def multiplierTab : Tab := prescribed (S.multipliers j) 95 1 [(S.multipliers j).number 0 95 - (S.factors j).number 0 53 * (S.own i).number 43 42]
def tabs : List Tab := [S.bcTab i, S.stepTab i, S.gainTab i, S.marks, S.weightTab i]
def hashed : List Rules := [S.choiceRules i, S.stateRules i, { zero := [S.weightRule i] }]
def ownTabs : List Tab := [S.xTab j finer, S.gateTab i j finer, S.lengthTab j, S.multiplierTab i j]
def norm : List Rules := let l := (S.holder j).number 35 59
  [laid (S.roots j) 191 1 (rootRules (S.roots j) 63 0 (.sum head (l * l) + ε)),
   laid (S.factors j) 179 1 (divide (S.factors j) 0 53 63 (.num (Super.Gate.unit finer)) ((S.roots j).number 0 63 + 1)),
   laid (S.holder j) 94 0 [(S.holder j).number 0 94 - (((S.lengths j).number 0 52 + 1) * (S.own i).number 43 42 + .num (2 ^ 34))]]
def promised : Rules := { within := [(cell i "mamba/bc/silu", tok S.B S.states, -2 ^ 20, 2 ^ 20), (cell i "mamba/bc/shifted", tok S.B S.states, -2 ^ 13, 2 ^ 13)] }
def ownPromised : Rules :=
  { within := [("x/silu", if finer then 21 else 20), ("gate/silu", if finer then 20 else 21), ("gate/y", if finer then 36 else 35),
      ("gate/normed", if finer then 23 else 15)].map fun q => (cell j ("mamba/" ++ q.1), tok S.B S.channels, -2 ^ q.2, 2 ^ q.2) }
end Scene
variable [Shape] (B : Batch) (i j : ℕ) (finer : Bool) (s : Source) (ε : Ex)
section
open KL.Super.Hybrid KL.Super.Hybrid.MambaRules KL.Mamba
open Nemotron (earlier)
def tapped (name : String) (fs : List Var) : Ex :=
  .sums [tap, keyspan B, key] (known "mamba/recent" [[tap, B.span, pos], [keyspan B, key]] * recentInside B * Super.matrix i (name ++ "_taps") (fs ++ [tap]) *
    timesCoded i (.leaf (s.name "features") (earlier B [byte 3, d])) name (each fs) d)
@[reducible] def near : Scene where
  B := B
  g := Hybrid.group
  far := false
  m := Hybrid.more B
  keys := [keyspan B, key]
  earlier fs := earlier B (Hybrid.group :: fs)
  w key fs := Super.matrix i key (Hybrid.group :: fs)
  back := known "mamba/last" [[B.span, pos], [keyspan B, key]] * lastInside B
  opening := Super.MambaRules.opening B
  numbered := known "mamba/count_rows" [[B.span], [pos]]
  past := past B
  x := tapped B i s "x" Hybrid.MambaRules.channels
  bc := tapped B i s "bc" states
  z := timesCoded i (s.features B) "z" (each Hybrid.MambaRules.channels) d
  step := timesCoded i (s.features B) "step" (each Hybrid.MambaRules.heads) d
  ahead := Hybrid.MambaRules.ahead B i
  marks := marksTab B i
theorem near_tabs : (near B i s).tabs i = tabs B i s := rfl
theorem near_hashed : (near B i s).hashed i = hashed B i := rfl
theorem near_own : (near B i s).ownTabs i j finer = ownTabs B i j finer s := rfl
theorem near_norm : (near B i s).norm i j finer ε = MambaRules.norm B i j finer ε := rfl
theorem near_square : (near B i s).squareRule j = squareRule B j := rfl
theorem near_promised : (near B i s).promised i = promised B i ∧ (near B i s).ownPromised j finer = ownPromised B j finer := ⟨rfl, rfl⟩
end
section
open KL.Reach KL.Reach.MambaRules
variable [Deal]
def tappedFar (name copy : String) (fs : List Var) : Ex :=
  .sum tap (.sums keys (back "scan/recent" [tap] * (mine i (name ++ "_taps") (fs ++ [tap]) * .leaf (cell i copy) (earlier fs))))
@[reducible] def far : Scene where
  B := room
  g := up
  far := true
  m := wider
  keys := keys
  earlier := earlier
  w := mine i
  back := back "scan/last" []
  opening := opens
  numbered := numbered
  past := past
  x := tappedFar i "x" "mamba/x_across" [head, channel]
  bc := tappedFar i "bc" "mamba/bc_across" [side, state]
  z := stored room i "mamba/z_across" channels
  step := stored room i "mamba/steps/summed" heads
  ahead := MambaRules.ahead i
  marks := marksTab i
theorem far_tabs : (far i).tabs i = tabs i := rfl
theorem far_hashed : (far i).hashed i ++ [{ zero := crossing i s }] = hashed i s := rfl
theorem far_own : (far i).ownTabs i j finer = ownTabs i j finer := by cases finer <;> rfl
theorem far_norm : (far i).norm i j finer ε = MambaRules.norm i j finer ε := rfl
theorem far_square : (far i).squareRule j = squareRule j := rfl
theorem far_promised : (far i).promised i = promised i ∧ (far i).ownPromised j finer = ownPromised j finer := ⟨rfl, rfl⟩
end
end Readable.Direct.Mamba
