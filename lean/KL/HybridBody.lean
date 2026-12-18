-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridBody.lean: Super's blocks as kinds of the menu (functions/menu: hybrid.py, ranges.py). Its tensors of layer i have the number 256 + i, those of narrow and wide blocks 384 + i and 512 + i. -/
import KL.HybridRules
import KL.HybridMambaRules
import KL.IntsBounds
import KL.SpecClip
namespace KL.Super.Hybrid
open Spec Super.Axis
open Nemotron (Layer laid tok cell each weights)
open Nemotron.Axis (home latent limb)
open Menu (word Mask fold)
open Super.Mamba (last)

/-! ## The function -/
@[reducible] def rooms : Shape := ⟨8191, 15, 15, 15, 31, 31, 63, 16127, 16383, 2 ^ 20, by decide⟩
def masks (i : ℕ) : List Mask := letI := rooms
  [Menu.wide, ⟨0, "mask/group", group, 1⟩, ⟨0, "mask/member0", head, 2⟩, ⟨0, "mask/query0", query, 4⟩, ⟨0, "mask/key_head", keyHead, 1⟩, ⟨0, "mask/pick", pick, 1⟩, ⟨0, "mask/expert", expert, 1⟩,
   ⟨0, "mask/m0", neuron, 128⟩, ⟨0, "mask/s0", shared, 256⟩, ⟨i, "mask/bytes", @piece ⟨2⟩, 1⟩]
/-- The last live entry of the axis with this name. -/
def topOf (w : Tensors) (i name : ℕ) : ℕ := ((masks i).find? (·.axis.name = name)).elim 0 fun m => min (m.live w - 1) m.axis.top
@[reducible] def shapeOf (w : Tensors) : Shape := let n := topOf w 0
  ⟨n 6, n 8, n 9, n 17, n 16, n 23, n 22, n 24, n 25, max (2 ^ 20) (min (w 0 "model/super/group_epsilon" [0]) (2 ^ 40)), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;> exact (min_le_right ..).trans (by decide)⟩
def key (kind : String) : String := "mask/" ++ "super" ++ "/" ++ kind
def lit (w : Tensors) (i : ℕ) (kind : String) : Bool := w i (key kind) [0] = 1
def mixer (finer : Bool) : Cut := if finer then afterWide else afterNarrow
section
variable [Shape] (w : Tensors)
def mixed (i : ℕ) (old : ℕ → Row) (t : ℕ) : Row := let f := lit w i "wide"; if lit w i "through" then old t else add (mixer f) (w (256 + i)) (last f) (old t) (Mamba.update f (w (256 + i)) old t)
def closed (i : ℕ) (r : ℕ → Row) (t : ℕ) : Row := let y := w (256 + i)
  if lit w i "attention" then add afterNarrow y "o" (r t) (Attention.update y r t) else add afterExperts y "shared_down" (r t) (Experts.update (lit w i "three_bytes") y (r t))
def firstLeast : ℤ := w 0 "model/super/start_epsilon/low" [0] + 2 ^ 48 * w 0 "model/super/start_epsilon/high" [0]
def stream (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0 => fun t => (across afterNarrow).row streamBox (firstLeast w) fun c => 2 ^ 12 * u t c
  | i + 1 => closed w (i + 1) (mixed w (i + 1) (stream u i))
def caps (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, t => (stream w u 0 t).marker
  | i + 1, t => (if lit w (i + 1) "through" then 0 else (mixed w (i + 1) (stream w u i) t).marker) + (stream w u (i + 1) t).marker
end

/-! ## The kinds' tables and rules, at any shape -/
def switch (i : ℕ) (kind : String) : Ex := word i (key kind)
def number (name : String) : Ex := word 0 ("model/super/" ++ name)
structure Part where
  (kind : String) (tabs : List Tab) (others promised : Rules)
/-- The hashed tables. -/
def Part.laid (P : Part) : List Tab := P.others.bits.map fun q => ⟨q.1, q.2, [], {}⟩
def Part.rules (P : Part) : Rules := .all [.all (P.tabs.map (·.own)), P.others]
section
variable [Shape] [Bytes] [Reach] [Fold] (B : Batch) (i : ℕ)
def site (j : ℕ) (scope : String) (C : Cut) (code out : Nm) : Site := ⟨j, scope, across C, streamBox, d, .num C.grain * number "start_count", code, out⟩
def closing (scope : String) (C : Cut) : Site := site (256 + i) scope C (cell i "stream") (cell i "stream/x")
def first : Site := closing 0 "start/" afterNarrow
def attended : Site := closing i "attention/add/" afterNarrow
def gathered : Site := closing i "experts/after_experts/" afterExperts
def kindAt (finer : Bool) : ℕ := (if finer then 512 else 384) + i
def mixing (finer : Bool) : Site := site (kindAt i finer) "mamba/add/" (mixer finer) (cell (256 + i) "middle/stream") (cell (256 + i) "middle/x")
/-- A number of the cut that is on. -/
def ofStream (f : Site → Ex) : ℕ → Ex
  | 0 => switch 0 "family" * f first
  | i + 1 => switch (i + 1) "attention" * f (attended (i + 1)) + switch (i + 1) "experts" * f (gathered (i + 1))
def ofMiddle (f : Site → Ex) : Ex := switch i "narrow" * f (mixing i false) + switch i "wide" * f (mixing i true)
def after : Source := ⟨i, "stream/", ofStream (·.step B) i⟩
def middle : Source := ⟨256 + (i + 1), "middle/", ofMiddle (i + 1) (·.step B) + switch (i + 1) "through" * (after B i).step⟩
def ending (S : Site) (C : Cut) (key : String) (old : Source) (update : Ex) : Rules := S.others B (added B (256 + i) key old update) (least C (256 + i) key)
def mixerPart (finer : Bool) : Part := let l := 256 + (i + 1); let κ := kindAt (i + 1) finer; let S := mixing (i + 1) finer
  ⟨if finer then "wide" else "narrow", S.rest B :: MambaRules.ownTabs B l κ finer (after B i), .all [.all ({ zero := [MambaRules.squareRule B κ] } :: MambaRules.norm B l κ finer (number "group_epsilon")),
    ending B (i + 1) S (mixer finer) (last finer) (after B i) (MambaRules.update B l κ finer)], MambaRules.ownPromised B κ finer⟩
def latentForms : Ex := let t := (ExpertRules.small (256 + i)).value B
  switch i "two_bytes" * forms (Experts.latentCode false) t piece + switch i "three_bytes" * forms (Experts.latentCode true) t piece
def parts : ℕ → List Part
  | 0 => [⟨"family", [first.rest B], first.others B (.num (2 ^ 12) * .leaf embedded (tok B [d])) (number "start_epsilon/low" + .num (2 ^ 48) * number "start_epsilon/high"), {}⟩]
  | i + 1 => let l := 256 + (i + 1); let s := after B i; let m := middle B i; let code := (mixing (i + 1) true).value B; let either a b := switch (i + 1) "state_space" * a + switch (i + 1) "through" * b
    [⟨"layer", [], { zero := [m.x B - either (code.number 0 14 - 8194) (s.x B), m.features B - either (forms streamCode code (byte 3)) (s.features B)] }, {}⟩,
     ⟨"state_space", MambaRules.tabs B l s, .all [laid code 14 0 [], .all (MambaRules.hashed B l)], MambaRules.promised B l⟩, mixerPart B i false, mixerPart B i true,
     ⟨"attention", (attended (i + 1)).rest B :: AttentionRules.tabs B l m, .all [AttentionRules.others B l, ending B (i + 1) (attended (i + 1)) afterNarrow "o" m (AttentionRules.update B l)], {}⟩,
     ⟨"experts", (gathered (i + 1)).rest B :: ExpertRules.tabs B l m,
       .all [.all (ExpertRules.others B l m (latentForms B (i + 1))), ending B (i + 1) (gathered (i + 1)) afterExperts "shared_down" m (ExpertRules.update B l)], {}⟩]

/-! One-time rules. A sum of ones counts the live entries. -/
def Weight.range (q : Weight) : Range := ⟨q.key, q.lines ++ q.line, q.least, q.most, if q.line = [] ∧ 2 ^ 16 ≤ q.most - q.least then 4 else 0⟩
def Weight.short (q : Weight) (inputs : List Var) (cap scale : Ex) (limbs : ℕ) : Rules := let x := matrix i q.key (q.lines ++ q.line)
  room (cell i ("super/" ++ q.key ++ "/limbs0")) q.lines limbs (cap - .sums inputs 1 * .sums q.line (x * x) * scale * scale)
def Weight.once (q : Weight) : Rules := .all [q.range.rules i, match q.bound with
  | .none => {} | .length most n inputs => q.short i inputs (.num (most ^ 2 * n)) 1 (((most ^ 2 * n).toNat.log2 + 8) / 7)
  | .total most => let r : Nemotron.Weight := ⟨q.key, q.lines, q.line, q.least, q.most, 0, .total most 3 3 none⟩; r.boundRules i r.bound]
def kept (key : String) : Rules := { zero := [matrix i (key ++ "_keep") [eighth] - weights i (key ++ "_keep") [.num 0]] }
def onces : List (String × Rules) := let l := 256 + i; let all (L : List Weight) := Rules.all (L.map (·.once l)); let up := one "up" [home, expert, neuron] [piece, latent]
  [("state_space", .all [all MambaRules.weights, MambaRules.once l]), ("narrow", .all [all (MambaRules.lastWeights false), kept l "out"]), ("wide", .all [all (MambaRules.lastWeights true), kept l "wide_out"]),
   ("attention", .all [all attentionWeights, kept l "o"]), ("experts", .all [all (up :: two' "latent" [latent] [d] :: (expertWeights false).filter (·.key ∉ ["up", "latent"])), kept l "shared_down",
     up.short l [] (switch i "two_bytes" * .num (979 ^ 2) + switch i "three_bytes" * .num (845 ^ 2)) 1 4,
     (two' "shared_down" [d] [shared]).short l [shared] (.num (196608 ^ 2 * 5376)) (matrix l "shared_down_scale" [d]) 7]),
   ("", (two' "latent" [latent] [d]).short l [d] (.num (23000 ^ 2 * 4096)) (switch i "experts") 6)]
end

/-! ## On the rooms -/
def storedKeys : List String := ["start/sums", "middle/x", "middle/features", "mamba/add/sums", "attention/add/sums", "attention/scores/weights", "attention/attend/sums", "attention/average/o"] ++ ["q", "k", "v"].map ("attention/project/" ++ ·) ++
  ["x/silu", "bc/silu", "bc/shifted", "steps/weights", "gate/y", "gate/silu", "gate/sums", "gate/squares", "gate/normed"].map ("mamba/" ++ ·) ++
  ["latent/sums", "latent/out", "latent/features", "route/score", "routed/plus", "routed/gathered", "after_experts/sums"].map ("experts/" ++ ·)
def axesOf (kind : String) : List ℕ := 6 :: if kind = "attention" then [17, 16] else if kind = "experts" then [23, 22, 24, 25, 37] else if kind ∈ ["", "family", "layer"] then [] else [8, 9]
def under (i : ℕ) (kind : String) : Masks := ⟨((masks i).filter (·.axis.name ∈ axesOf kind)).map fun m => (m.axis, m.name), if kind = "" then 1 else switch i kind, (·.key ∈ storedKeys)⟩
def roomy [Menu.Depth] (B : Batch) (i : ℕ) : List Part := @parts rooms ⟨2⟩ Menu.Depth.reach (fold B) B i
def entries (k : ℕ) : Ex := let m := (masks 0).getD k Menu.wide; .sum m.axis m.on
def counts (i : ℕ) : Rules := let b := @piece ⟨2⟩; .all [{ zero := [((masks i).getD 9 Menu.wide).on - switch i "two_bytes" * (.tie (var b) (num 0) + .tie (var b) (num 1)) - switch i "three_bytes"] },
  (Ints.atMost "super/picks" [] 0 (switch i "experts" * (8 * entries 6 - entries 5)) 10).rules (256 + i)]
variable [Menu.Depth]
def numbers : Rules := .all [{ zero := [switch 0 "family" * (number "start_count" - entries 0)]
                               within := [("start_count", 14), ("start_epsilon/low", 48), ("start_epsilon/high", 21), ("group_epsilon", 33)].map fun q => (⟨.weight, 0, "model/super/" ++ q.1⟩, [.on [⟨0, 90⟩]], 0, 2 ^ q.2 - 1) },
  (Ints.atMost "super/least" [] 0 (switch 0 "family" * (number "group_epsilon" - .num (2 ^ 20))) 41).rules 256, (Ints.atMost "super/picks" [] (entries 5) (.num Menu.Depth.picks.1) 5).rules 256]
def grained (m : Mask) : Mask := if m.grain = 128 then { m with grain := Menu.Depth.grain } else m
def once : Rules := .all (numbers :: (List.range Menu.layers).map fun i => .all (counts (i + 1) :: (@onces rooms ⟨2⟩ (i + 1)).map fun q => (under (i + 1) q.1).rules q.2))
def formOf (f : ℤ × List ℤ) : Menu.Form := (f.1, 0 :: 0 :: f.2)
def cellKeys (R : Rules) : List String := ((R.names ++ R.bits.map (·.1.table)).filterMap fun n => if n.kind = .cell ∧ 256 ≤ n.layer then some n.key else none).eraseDups
def onceKeys : List String := cellKeys (.all (numbers :: (@onces rooms ⟨2⟩ 1).map (·.2)))
def keys : List String := (["stream", "x", "features"].map ("middle/" ++ ·) ++ ["start/", "mamba/add/", "attention/add/", "experts/after_experts/", "experts/latent/"].flatMap fun p => ["rest", "root", "factor", "sums"].map (p ++ ·)) ++
  (["x/table", "bc/words", "bc/table", "steps/step_words", "steps/weight_words", "steps/gain_words", "steps/state", "steps/marks"] ++ ["table", "lengths", "length", "root", "factor", "multipliers"].map ("gate/" ++ ·)).map ("mamba/" ++ ·) ++
  ["project/queries", "project/keys", "average/table", "attend/words", "scores/table"].map ("attention/" ++ ·) ++
  ["route/table", "route/words", "choice0/table", "choice1/table", "shares/words", "shares/ratio", "routed/table", "routed/total", "after_experts/table", "latent/value"].map ("experts/" ++ ·) ++ storedKeys
/-- A kind reads the cells of the kinds that it is part of. -/
def wholes (i : ℕ) (kind : String) : List Nm := (if kind ∈ ["narrow", "wide"] then ["state_space", "layer"] else if kind ∈ ["attention", "experts"] then ["layer"] else []).map (⟨.weight, i, key ·⟩)
def owners : Std.HashMap String (String × List Ix) := .ofList ((@roomy ⟨.plain⟩ ⟨8, 1, 32, false⟩ 0 ++ @roomy ⟨.plain⟩ ⟨8, 1, 32, false⟩ 1).flatMap fun P =>
  (P.rules.bits.map (fun q => (q.1.table, q.1.ixs)) ++ P.rules.zero.filterMap fun | .add a _ => (under 1 P.kind).head a | _ => none).map fun q => (q.1.key, P.kind, q.2))
def marks : Marks := fun n => if n.kind = .cell ∧ n.key ∈ keys then owners[n.key]?.map fun q => let i := n.layer % 128; let k := if n.layer / 128 = 3 then "narrow" else q.1
  (⟨.weight, i, key k⟩, q.2.reverse.map fun | .on [v] => ((under i k).find v).map (·.2) | _ => none) else none
/-- The rules suit their masks, and the advice has these names. -/
def checked (B : Batch) : Bool := ((∀ i ≤ Menu.layers, (∀ P ∈ roomy B i, let K := under i P.kind; let c := K.cuts marks ⟨.weight, i, key P.kind⟩ (wholes i P.kind); c P.tabs P.rules ∧ (c P.laid P.promised ∧ P.promised.zero.isEmpty) ∧ ∀ t ∈ P.tabs, K.under t ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧
  ∀ q ∈ @onces rooms ⟨2⟩ i, (under i q.1).takes q.2) ∧ once.reads onceKeys []) ∧ B.spans ≤ 256
def family : Menu.Family where
  name := "super"
  whole := "layer"
  parts := [("layer", ["state_space", "through"]), ("state_space", ["narrow", "wide"]), ("layer", ["attention", "experts"]), ("experts", ["two_bytes", "three_bytes"])]
  masks i := if i = 0 then ((masks 0).extract 1 9).map grained else (masks i).drop 9
  needs i := ["layer", "state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip ((masks i).map grained)
  x := (-8194, (List.range 14).map (2 ^ ·))
  features := streamCode.forms.map formOf
  head := streamCode.forms.map formOf
  data B := ExpertRules.data ++ MambaRules.data B
  tabs B i := (roomy B i).flatMap fun P => P.tabs.map (under i P.kind).tab
  rules B i := .all ((roomy B i).map fun P => let K := under i P.kind; .all [K.rules P.rules, { zero := P.tabs.flatMap K.zeros }])
  nowEx B i := letI := rooms; (if i = 0 then 0 else ofMiddle i (·.marker B)) + ofStream (·.marker B) i
  laterEx _ _ := 0
  onceData := []
  once := once
  Format := once.Passes []
  code w u i t := (@stream (shapeOf w) w u i t).code
  now w := @caps (shapeOf w) w
  later := 0
  squares := .num (2270 ^ 2) * entries 0
  keys := keys
  onceKeys := onceKeys
  promised B i := .all ((roomy B i).map fun P => .all [P.promised, { zero := P.laid.flatMap (under i P.kind).zeros }])
  naming B := letI := rooms; {
    name n := if n.layer < 256 ∨ 640 ≤ n.layer then none else let i := n.layer % 128; let k := if n.layer < 384 then n.key else (if n.layer < 512 then "mamba/narrow/" else "mamba/wide/") ++ n.key.drop 6
      some ((if i = 0 then "start/" else s!"layer{i - 1}/") ++ (if n.kind = .weight ∨ (k.dropEnd 1).endsWith "/limbs" ∧ ¬k.startsWith "super/" then "super/" else "") ++ k, 0)
    axes := [(byte 3, "three"), (@piece ⟨2⟩, "byte"), (group, "group"), (head, "member*"), (query, "query0 query1"), (keyHead, "key_head"), (Nemotron.Axis.c, "entry*"), (eighth, "eighth"), (latent, "quarter* latent1 latent2 latent3 latent"),
      (quarter, "quarter*"), (narrow, "latent1 latent2 latent3 latent"), (strand, "strand"), (home, "home"), (home, "owner"), (expert, "expert"), (ExpertRules.every, "expert"), (pick, "pick"), (neuron, "m0 m1 m2 m3"), (shared, "s0 s1 s2"), (MambaRules.upper B, "upper_span")] ++ Super.MambaRules.axes }
end KL.Super.Hybrid
