-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaRules.lean: the Mamba block by groups: card g has group g at all tokens, and the axis up names the card they come from (functions/menu/scan_far.py). After HybridMambaRules. -/
import KL.ReachDeal
import KL.HybridMambaRules
import KL.ReachMambaF
import KL.Picks
namespace KL.Super.Lower
variable (L : Lower)
/-- The same planes, with eight more markers. -/
def laid : Doubling := let P := L.plain.octaves
  { L.plain with octaves := ⟨(L.low - 72) :: (List.range (P.last + 8)).map (· + (L.low - 8)), 6 :: List.replicate 8 0 ++ P.widths.tail, 6, P.last + 8⟩ }
def out (t : Spec.Cell) (f : ℕ) : Spec.Ex := let D := L.laid
  D.byOctave t f (2 ^ · / 2 ^ 9) * D.inside t f + (D.byOctave t f (fun i => factor (i - 1)) * (upTo (2 ^ D.coarse)).pick t (D.stepAt f) L.short + D.byOctave t f fun i => L.mean (i - 1))
end KL.Super.Lower
namespace KL.Reach.MambaRules
open Spec Super Deal
open Super.Hybrid (Shape Source d group head)
open Nemotron (laid prescribed divide each tok cell)
open Nemotron.Axis hiding d group head
open Super.Axis
open Super.MambaRules (high stateAt jumps above coming total carried age length beside window weight)
open KL.Mamba (truth)
@[simps] def up : Var := ⟨7, 210⟩
@[simps] def keyUp : Var := ⟨7, 211⟩
@[simps] def keySlot : Var := ⟨1, 212⟩
@[simps] def yonder : Var := ⟨7, 213⟩
@[simps] def upper : Var := ⟨7, 68⟩
def keys : List Var := [keyUp, keySlot, keyspan room, key]
def earlier (fs : List Var) : List Ix := [.on [room.card], .on [keySlot], .on [keyspan room, key], .on [keyUp]] ++ each fs
/-- There is no large map. -/
def picks : List Maps.Pick := []
def large : List String := []
section
variable [Deal]
/-- Further bits of a position. -/
def wider : ℕ := if n ≤ 2 then 4 else if n ≤ 4 then 5 else if n ≤ 8 then 6 else 7
/-- Chunks are counted through all requests. -/
def counted (a s : ℕ) : ℕ := n * request a + chunk a s
def cardAt (k : ℕ) : ℕ := cardOf (k / n) (k % n)
def slotAt (k : ℕ) : ℕ := slotOf (k % n)
/-- On two seats. -/
def paired (p : ℕ → ℕ → ℕ → Bool) (l : List ℕ) : ℤ := truth p [counted (l.getD 0 0) (l.getD 1 0), counted (l.getD 2 0) (l.getD 3 0), chunk (l.getD 0 0) (l.getD 1 0)]
def small : Data := List.map (fun q => (⟨.data, 0, q.1⟩, q.2)) [
  ("scan/eye", [1, 1], truth fun a b _ => a = b), ("scan/span_before", [255, 255], truth fun a b _ => b = a - 1), ("scan/later_span", [255], truth fun a _ _ => 0 < a), ("scan/first_span", [255], truth fun a _ _ => a = 0),
  ("scan/last_span", [255], truth fun a _ _ => a = 255), ("scan/follows", [7, 1, 7, 1], paired fun a b c => a = b + 1 ∧ 0 < c), ("scan/opens", [7, 1], truth fun a s _ => chunk a s = 0), ("scan/rows", [7, 1], fun l => 8192 * counted (l.getD 0 0) (l.getD 1 0)),
  ("scan/recent", [3, 31, 31], truth fun a p k => p + a = k + 3), ("scan/recent_across", [3, 31, 31], truth fun a p k => p + a + 32 = k + 3),
  ("scan/last", [31, 31], truth fun p k _ => p = k + 1), ("scan/last_across", [31, 31], truth fun p k _ => p + 32 = k + 1),
  ("scan/less", [7, 1, 7, 1], paired fun a b _ => a < b), ("scan/same", [7, 1, 7, 1], paired fun a b _ => a = b),
  ("scan/less_top", [7, 1, 31], truth fun a s b => counted a s < b), ("scan/same_top", [7, 1, 31], truth fun a s b => counted a s = b), ("scan/beyond", [31], truth fun a _ _ => 8 ≤ a),
  ("super/less_upper", [7, 31], truth fun a b _ => a < b), ("super/same_upper", [7, 31], truth fun a b _ => a = b), ("super/same_high", [31, 31], truth fun a b _ => a = b),
  ("mamba/less_span", [255, 255], truth fun a b _ => a < b), ("mamba/same_span", [255, 255], truth fun a b _ => a = b), ("mamba/less", [31, 31], truth fun a b _ => a < b), ("mamba/up_to", [31, 31], truth fun a b _ => a ≤ b),
  ("mamba/count_rows", [255, 31], fun l => 32 * l.getD 0 0 + l.getD 1 0), ("mamba/count", [31], fun l => l.getD 0 0)]
def data : Data := picks.map (·.datum) ++ small
end
/-- The key so far back, in the same span or the one before. -/
def back (name : String) (more : List Var) : Ex := let here := .tie (var up) (var keyUp) * datum "scan/eye" [room.slot, keySlot]
  here * .tie (var room.span) (var (keyspan room)) * datum name (more ++ [pos, key]) + (here * datum "scan/span_before" [room.span, keyspan room] * datum "scan/later_span" [room.span] +
    datum "scan/follows" [up, room.slot, keyUp, keySlot] * datum "scan/first_span" [room.span] * datum "scan/last_span" [keyspan room]) * datum (name ++ "_across") (more ++ [pos, key])
def previous (a : Ex) : Ex := .sums keys (back "scan/last" [] * a)
def opens : Ex := datum "scan/opens" [up, room.slot] * .tie (radix [room.span, pos]) (num 0)
def numbered : Ex := datum "scan/rows" [up, room.slot] + datum "mamba/count_rows" [room.span, pos]
def past : Ex := datum "scan/less" [keyUp, keySlot, up, room.slot] + datum "scan/same" [keyUp, keySlot, up, room.slot] * KL.Mamba.past room
variable [Shape] [Deal] (i j : ℕ) (finer : Bool) (s : Source) (ε : Ex)
def heads : List Var := [up, head]
def channels : List Var := [up, head, channel]
def states : List Var := [up, side, state]
/-- At the card's group. -/
def owned (a : Ex) : Ex := .sum group (.tie (var room.card) (var group) * a)
def mine (key : String) (fs : List Var) : Ex := owned (matrix i key (group :: fs))
/-- The sums cross to the card of their group. -/
def across (copy name : String) (fs : List Var) : Ex := stored room i copy (up :: fs) -
  owned (timesCoded i (.leaf (s.name "features") ([.on [up], .on [room.slot], .on [room.span, pos]] ++ each [byte 3, d])) name (each (group :: fs)) d)
def crossing : List Ex := [across i s "mamba/x_across" "x" [head, channel], across i s "mamba/bc_across" "bc" [side, state], across i s "mamba/z_across" "z" [head, channel], across i s "mamba/steps/summed" "step" [head]]
def convolved (name copy : String) (fs : List Var) : Ex :=
  .sum tap (.sums keys (back "scan/recent" [tap] * (mine i (name ++ "_taps") (fs ++ [tap]) * .leaf (cell i copy) (earlier fs)))) + .num (2 ^ 12) * mine i (name ++ "_bias") fs
def xTab : Tab := let t := entry room j "mamba/x/table" channels
  prescribed t (if finer then 60 else 57) 0 ((xSilu finer).all t 0 (convolved i "x" "mamba/x_across" [head, channel]) (stored room j "mamba/x/silu" channels)) [cell j "mamba/x/silu"] [whole (cell j "mamba/x/silu") (tok room channels)]
def choices (side : Ix) : Cell := ⟨cell i "mamba/bc/words", tok room [up] ++ [side]⟩
def exponent (s : ℕ) : Ex := (upTo 48).pick (choices i (.num s)) 0 Shorter.exponent
def choiceRules : Rules := let t := choices i (.on [side]); let full := stored room i "mamba/bc/silu" states
  laid t 147 1 ([(upTo 48).pick t 0 Shorter.floor + t.number 97 50 - (16 * .tie (var side) (num 0) + .tie (var side) (num 1)) * .sum state (full * full),
    t.number 47 50 + t.number 97 50 + 1 + (upTo 48).pick t 0 Shorter.floor - (upTo 48).pick t 0 fun e => Shorter.floor (e + 1)] ++ (upTo 48).entry t 0)
def bcTab : Tab := let t := entry room i "mamba/bc/table" states; let full := stored room i "mamba/bc/silu" states
  prescribed t 98 0 (shifted t 83 15 (stored room i "mamba/bc/shifted" states) (full * (upTo 48).pick (choices i (.on [side])) 0 Shorter.factor) ::
    bcSilu.all t 0 (convolved i "bc" "mamba/bc_across" [side, state]) full) [cell i "mamba/bc/silu", cell i "mamba/bc/shifted"] [whole (cell i "mamba/bc/silu") (tok room states), whole (cell i "mamba/bc/shifted") (tok room states)]

/-! The words of a token and head. The state's last plane is a further bit of the depth. -/
def own : Cell := stateAt i (tok room heads)
def steps : Cell := entry room i "mamba/steps/step_words" heads
def weighed : Cell := entry room i "mamba/steps/weight_words" heads
def gains : Cell := entry room i "mamba/steps/gain_words" heads
def deep (t : Cell) (cut : ℕ) : Ex := t.number cut (32 - cut) + .num (2 ^ (32 - cut)) * t.plane (213 + 5 * wider)
def rate : Ex := 16 * mine i "rate" [head]
def argument : Ex := mine i "step_scale" [head] * stored room i "mamba/steps/summed" heads + mine i "step_bias" [head]
def stepTab : Tab := let t := steps i
  prescribed t 163 1 (logStep.rules t 0 (argument i) ++ fading.laid.rules t 78 (logStep.out t 0 + rate i))
def weightTab : Tab := let t := weighed i
  prescribed t 117 1 (lighter.laid.rules t 0 (fading.laid.argument (steps i) 78 - rate i + (exponent i 0 + .num (2 ^ 22 * 44)) - deep (own i) 4))
def gainTab : Tab := let t := gains i; let within := gaining.inside t 0
  prescribed t 256 0 (gaining.rules t 0 (deep (own i) 4 + (exponent i 1 - .num (2 ^ 22 * 22))) ++ (above.value t 178 - (gaining.octave t 0 - mine i "floor" [head])) :: above.entry t 178 ++
    [t.number 230 13 + t.number 243 13 + 1 - within, t.number 185 45 * within + t.number 230 13 - (mine i "skip" [head] * gaining.byOctave t 0 (fun n => 2 ^ (41 - (n - 1))) + .num (2 ^ 44) * within)])
def now (m : ℕ) (t u v : Cell) : Ex := beside m [total t 0 - lighter.out u 0, age m t, length m t, t.number 36 2, t.plane 38, t.number 39 2 - lighter.laid.under u 0 10 - v.plane 184]
def before (m : ℕ) (t : Cell) : Ex := beside m [carried t 0, t.number 163 (10 + m) + coming t 0, t.number (193 + 3 * m) (10 + m) + t.number (173 + m) (10 + m) + coming t 1, t.number 41 2, t.plane 123 + t.plane 162]
def stateRules : Rules := let t := own i; let m := wider; let u := stateAt i (earlier [head])
  laid t (214 + 5 * m) ((10 - m) % 4) ([now m t (weighed i) (gains i) - previous (before m u) - .num (2 ^ (65 + 2 * m) * 2) * opens,
    deep t 0 - .num (2 ^ 29) * jumps.value t 32 + fading.out (steps i) 78 - previous (deep u 0) - .num (-2 ^ 29) * opens, gaining.out (gains i) 0 - t.number 43 42,
    t.plane 38 * jumps.pick t 32 (fun n => if n = 0 then 1 else 0), (jumps.value t 32 - t.plane 38) * t.plane 40,
    (1 - coming t 0) * (t.number 85 39 + t.number 163 (10 + m) + t.number (193 + 3 * m) (10 + m)), coming t 0 * (t.number 124 39 + t.number (203 + 4 * m) (10 + m)), (1 - coming t 1) * t.number (173 + m) (10 + m), (1 - coming t 2) * t.number (183 + 2 * m) (10 + m)] ++
    jumps.entry t 32 ++ (upTo 3).entry t 41)
/-- A weight is the step of the total. -/
def stride (cut : ℕ) : Ex := total (own i) cut - previous (carried (stateAt i (earlier [head])) cut)
def weightRule : Ex := .leaf (cell i "mamba/steps/weights") (tok room heads ++ [.on [window]]) - (.tie (var window) (num 0) * stride i 13 + .tie (var window) (num 1) * stride i 21)
def marksAt (edge mark : Ix) : Cell := ⟨cell i "mamba/steps/marks", tok room heads ++ [edge, mark]⟩
def edges : Ex := numbered - age wider (own i) - .tie (var edge) (num 1) * length wider (own i)
/-- Four digits. The second has 8 values, and a one past them counts twice. -/
def marksTab : Tab := let t := marksAt i (.on [edge]) (.on [mark])
  ⟨t, 4, [], { zero := [.sum mark (t.plane 0 + 64 * t.plane 1 + 4096 * t.plane 2 + 262144 * t.plane 3 + 64 * (t.plane 1 * datum "scan/beyond" [mark])) - 266305,
                 .sum mark (datum "mamba/count" [mark] * (8192 * t.plane 0 + 1024 * t.plane 1 + 32 * t.plane 2 + t.plane 3)) - edges i]
               bits := (t, 4) :: (List.range 32).map fun k => (marksAt i (.on [edge]) (.num k), 4) }⟩
def marked (k n : ℕ) (name : String) (vs : List Var) : Ex := .sum mark ((marksAt i (.num k) (.on [mark])).plane n * datum name (vs ++ [mark]))
/-- The key lies ahead of the edge. -/
def ahead (k : ℕ) : Ex := let x := marked i k
  x 0 "scan/less_top" [keyUp, keySlot] + .sums [upper, high] (.tie (var (keyspan room)) (radix [upper, high]) * (x 0 "scan/same_top" [keyUp, keySlot] *
    (x 1 "super/less_upper" [upper] + x 1 "super/same_upper" [upper] * (x 2 "mamba/less" [high] + x 2 "super/same_high" [high] * x 3 "mamba/less" [key]))))
def pairs : Ex := (past - ahead i 0) * weight i (earlier [head]) 0 + (ahead i 0 - ahead i 1) * weight i (earlier [head]) 1
def matched : Ex := .sum state (.leaf (cell i "mamba/bc/shifted") (tok room [up] ++ [.num 1, .on [state]]) * .leaf (cell i "mamba/bc/shifted") (earlier [] ++ [.num 0, .on [state]]))
def scan : Ex := .sums keys (pairs i * (matched i * .leaf (cell j "mamba/x/silu") (earlier [head, channel])))

/-! The gate -/
def lengths : Cell := entry room j "mamba/gate/lengths" heads
def holder : Cell := entry room j "mamba/gate/length" heads
def roots : Cell := entry room j "mamba/gate/root" [up]
def factors : Cell := entry room j "mamba/gate/factor" [up]
def multipliers : Cell := entry room j "mamba/gate/multipliers" heads
def multiplier : Ex := if finer then (multipliers j).number 45 50 else (multipliers j).number 47 48 + 1
def gateTab : Tab := let t := entry room j "mamba/gate/table" channels; let at' k := stored room j k channels
  prescribed t (if finer then 128 else 124) 0 ([shifted t 0 34 (at' "mamba/gate/y") (scan i j + 16 * ((gains i).number 185 45 - .num (2 ^ 44)) * at' "mamba/x/silu"),
    at' "mamba/gate/sums" - at' "mamba/gate/y" * at' "mamba/gate/silu", shifted t (if finer then 91 else 82) (Super.Gate.cut finer) (at' "mamba/gate/normed") (at' "mamba/gate/sums" * multiplier j finer)] ++
    (zSilu finer).all t 34 (mine i "z_scale" [head, channel] * stored room i "mamba/z_across" channels) (at' "mamba/gate/silu"))
    (["mamba/gate/y", "mamba/gate/silu", "mamba/gate/sums", "mamba/gate/normed"].map (cell j))
    ([("mamba/gate/y", 88), ("mamba/gate/silu", 88), ("mamba/gate/normed", if finer then 88 else 84)].map fun k => whole (cell j k.1) (tok room channels) k.2)
def squareRule : Ex := let g := stored room j "mamba/gate/sums" channels; stored room j "mamba/gate/squares" heads - .sum channel (g * g)
/-- The result goes back to the card that the token comes from. -/
def backRule : Ex := stored room j "mamba/back" [group, head, channel] -
  .sums [yonder, up] (.tie (var group) (var yonder) * .tie (var room.card) (var up) * .leaf (cell j "mamba/gate/normed") ([.on [yonder], .on [room.slot], .on [room.span, pos]] ++ each [up, head, channel]))
def lengthTab : Tab := let t := lengths j
  prescribed t 170 2 (rootRules t 52 6 (stored room j "mamba/gate/squares" heads))
def multiplierTab : Tab := prescribed (multipliers j) 95 1 [(multipliers j).number 0 95 - (factors j).number 0 53 * (own i).number 43 42]
def tabs : List Tab := [bcTab i, stepTab i, gainTab i, marksTab i, weightTab i]
def hashed : List Rules := [choiceRules i, stateRules i, { zero := [weightRule i] }, { zero := crossing i s }]
def ownTabs : List Tab := [xTab i j finer, gateTab i j finer, lengthTab j, multiplierTab i j]
def norm : List Rules := let l := (holder j).number 35 59
  [laid (roots j) 191 1 (rootRules (roots j) 63 0 (.sum head (l * l) + ε)),
   laid (factors j) 179 1 (divide (factors j) 0 53 63 (.num (Super.Gate.unit finer)) ((roots j).number 0 63 + 1)),
   laid (holder j) 94 0 [(holder j).number 0 94 - (((lengths j).number 0 52 + 1) * (own i).number 43 42 + .num (2 ^ 34))]]
def ownOthers : List Rules := { zero := [squareRule j, backRule j] } :: norm i j finer ε
def rules : Rules := .all ((tabs i).map (·.own) ++ hashed i s)
def ownRules : Rules := .all ((ownTabs i j finer).map (·.own) ++ ownOthers i j finer ε)
def update : Ex := .sums [group, head] (times i (stored room j "mamba/back" [group, head, channel]) (Super.Mamba.last finer) (each [d, group, head]) channel)
/-- The sizes of whole tensors that an honest prover keeps. -/
def promised : Rules := { within := [(cell i "mamba/bc/silu", tok room states, -2 ^ 20, 2 ^ 20), (cell i "mamba/bc/shifted", tok room states, -2 ^ 13, 2 ^ 13)] }
def ownPromised : Rules :=
  { within := [("x/silu", channels, if finer then 21 else 20), ("gate/silu", channels, if finer then 20 else 21), ("gate/y", channels, if finer then 36 else 35),
      ("gate/normed", channels, if finer then 23 else 15)].map
      fun q => (cell j ("mamba/" ++ q.1), tok room q.2.1, -2 ^ q.2.2, 2 ^ q.2.2) }
/-- Stored tensors that Hybrid.storedKeys lacks, and axes that Hybrid's naming lacks. -/
def copies : List String := ["mamba/x_across", "mamba/bc_across", "mamba/z_across", "mamba/steps/summed", "mamba/back"]
def axes : List (Var × String) := [(up, "upper"), (keyUp, "keyupper"), (keySlot, "keyslot"), (yonder, "other_card"), (upper, "upper_span")]
end KL.Reach.MambaRules
