-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachSuperBody.lean: Super's blocks on dealt requests as kinds of the menu. After HybridBody, with a group for each card. -/
import KL.ReachSuperRules
import KL.ReachMambaRules
import KL.ReachMasks
import KL.HybridBody
namespace KL.Super.Hybrid.Far
open Spec Super.Axis
open Nemotron (Layer laid tok cell each weights)
open Menu (word Mask fold)
open Super.Mamba (last)
open KL.Reach (Deal)

/-! ## The function -/
@[reducible] def rooms : Shape := ⟨8191, 7, 15, 15, 31, 31, 63, 16127, 16383, 2 ^ 20, by decide⟩
def masks (i : ℕ) : List Mask := letI := rooms
  [Menu.wide, ⟨0, "mask/group", group, 1⟩, ⟨0, "mask/member0", head, 2⟩, ⟨0, "mask/query0", query, 4⟩, ⟨0, "mask/key_head", keyHead, 1⟩, ⟨0, "mask/pick", pick, 1⟩, ⟨0, "mask/expert", expert, 1⟩,
   ⟨0, "mask/m0", neuron, 128⟩, ⟨0, "mask/s0", shared, 256⟩, ⟨i, "mask/bytes", @piece ⟨2⟩, 1⟩]
/-- The last live entry of the axis with this name. -/
def topOf (w : Tensors) (i name : ℕ) : ℕ := ((masks i).find? (·.axis.name = name)).elim 0 fun m => min (m.live w - 1) m.axis.top
@[reducible] def shapeOf (w : Tensors) : Shape := let n := topOf w 0
  ⟨n 6, n 8, n 9, n 17, n 16, n 23, n 22, n 24, n 25, max (2 ^ 20) (min (w 0 "model/super/group_epsilon" [0]) (2 ^ 40)), by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;> exact (min_le_right ..).trans (by decide)⟩
section
variable [Shape] (w : Tensors)
def mixed (i : ℕ) (old : ℕ → Row) (t : ℕ) : Row := let f := lit w i "wide"; if lit w i "through" then old t else add (mixer f) (w (256 + i)) (last f) (old t) (Mamba.update f (w (256 + i)) old t)
def closed (i : ℕ) (r : ℕ → Row) (t : ℕ) : Row := let y := w (256 + i)
  if lit w i "attention" then add afterNarrow y "o" (r t) (Attention.update y r t) else add afterExperts y "shared_down" (r t) (Experts.update (lit w i "three_bytes") y (r t))
def stream (u : ℕ → ℕ → ℤ) : ℕ → ℕ → Row
  | 0 => fun t => (across afterNarrow).row streamBox (firstLeast w) fun c => 2 ^ 12 * u t c
  | i + 1 => closed w (i + 1) (mixed w (i + 1) (stream u i))
def caps (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, t => (stream w u 0 t).marker
  | i + 1, t => (if lit w (i + 1) "through" then 0 else (mixed w (i + 1) (stream w u i) t).marker) + (stream w u (i + 1) t).marker
end

/-! ## The kinds' tables and rules, at any shape -/
section
variable [Shape] [Bytes] [Reach] [Fold] [Deal] (i : ℕ)
def mixerPart (finer : Bool) : Part := let l := 256 + (i + 1); let κ := kindAt (i + 1) finer; let S := mixing (i + 1) finer
  ⟨if finer then "wide" else "narrow", S.rest room :: Reach.MambaRules.ownTabs l κ finer, .all [.all (Reach.MambaRules.ownOthers l κ finer (number "group_epsilon")),
    ending room (i + 1) S (mixer finer) (last finer) (after room i) (Reach.MambaRules.update l κ finer)], Reach.MambaRules.ownPromised κ finer⟩
def parts : ℕ → List Part
  | 0 => Hybrid.parts room 0
  | i + 1 => let B := room; let l := 256 + (i + 1); let s := after B i; let m := middle B i; let code := (mixing (i + 1) true).value B; let either a b := switch (i + 1) "state_space" * a + switch (i + 1) "through" * b
    [⟨"layer", [], { zero := [m.x B - either (code.number 0 14 - 8194) (s.x B), m.features B - either (forms streamCode code (byte 3)) (s.features B)] }, {}⟩,
     ⟨"state_space", Reach.MambaRules.tabs l, .all [laid code 14 0 [], .all (Reach.MambaRules.hashed l s)], Reach.MambaRules.promised l⟩, mixerPart i false, mixerPart i true,
     ⟨"attention", (attended (i + 1)).rest B :: AttentionRules.tabs l m, .all [AttentionRules.others l, ending B (i + 1) (attended (i + 1)) afterNarrow "o" m (Hybrid.AttentionRules.update B l)], {}⟩,
     ⟨"experts", (gathered (i + 1)).rest B :: ExpertRules.tabs B l m,
       .all [.all (ExpertRules.others B l m (latentForms B (i + 1))), ending B (i + 1) (gathered (i + 1)) afterExperts "shared_down" m (ExpertRules.update B l)], {}⟩]
end

/-! ## On the rooms -/
def storedKeys : List String := Hybrid.storedKeys.erase "attention/attend/sums" ++ Reach.MambaRules.copies ++
  ["row_top", "attend/mix", "near/top", "near/total", "near/mix", "far/top", "far/total", "far/mix", "far/k", "far/v", "far/scores/weights"].map ("attention/" ++ ·)
def under (i : ℕ) (kind : String) : Masks := ⟨((masks i).filter (·.axis.name ∈ axesOf kind)).map fun m => (m.axis, m.name), if kind = "" then 1 else switch i kind, (·.key ∈ storedKeys)⟩
/-- The axes of the cards that tokens come from have the groups' mask. -/
def upon (i : ℕ) (kind : String) : Masks := if kind ∈ ["state_space", "narrow", "wide"] then (under i kind).also ([Reach.MambaRules.up, Reach.MambaRules.keyUp].map (·, ((masks 0).getD 1 Menu.wide).name)) else under i kind
def roomy [Menu.Depth] [Deal] (i : ℕ) : List Part := @parts rooms ⟨2⟩ Menu.Depth.reach (fold room) _ i
def entries (k : ℕ) : Ex := let m := (masks 0).getD k Menu.wide; .sum m.axis m.on
def counts (i : ℕ) : Rules := let b := @piece ⟨2⟩; .all [{ zero := [((masks i).getD 9 Menu.wide).on - switch i "two_bytes" * (.tie (var b) (num 0) + .tie (var b) (num 1)) - switch i "three_bytes", switch i "state_space" * (entries 1 - 8)] },
  (Ints.atMost "super/picks" [] 0 (switch i "experts" * (8 * entries 6 - entries 5)) 10).rules (256 + i)]
variable [Menu.Depth]
def once : Rules := .all (numbers :: (List.range Menu.layers).map fun i => .all (counts (i + 1) :: (@onces rooms ⟨2⟩ (i + 1)).map fun q => (under (i + 1) q.1).rules q.2))
omit [Menu.Depth] in
def keys : List String := (Hybrid.keys.filter (· ∉ Hybrid.storedKeys) ++ ["near/tops", "far/tops", "far/scores/table"].map ("attention/" ++ ·)) ++ storedKeys
omit [Menu.Depth] in
def owners : Std.HashMap String (String × List Ix) := .ofList ((@roomy ⟨.plain⟩ ⟨2⟩ 0 ++ @roomy ⟨.plain⟩ ⟨2⟩ 1).flatMap fun P =>
  (P.rules.bits.map (fun q => (q.1.table, q.1.ixs)) ++ P.rules.zero.filterMap fun | .add a _ => (under 1 P.kind).head a | _ => none).map fun q => (q.1.key, P.kind, q.2))
omit [Menu.Depth] in
def marks : Marks := fun n => if n.kind = .cell ∧ n.key ∈ keys then owners[n.key]?.map fun q => let i := n.layer % 128; let k := if n.layer / 128 = 3 then "narrow" else q.1
  (⟨.weight, i, key k⟩, q.2.reverse.map fun | .on [v] => ((under i k).find v).map (·.2) | _ => none) else none
variable [Deal]
/-- The rules suit their masks, and the advice has these names. -/
def checked : Bool := (∀ i ≤ Menu.layers, (∀ P ∈ roomy i, let K := under i P.kind; let c := K.cuts marks ⟨.weight, i, key P.kind⟩ (wholes i P.kind); c P.tabs P.rules ∧ (c P.laid P.promised ∧ P.promised.zero.isEmpty) ∧ ∀ t ∈ P.tabs, K.under t ∧ ∀ n ∈ t.cell.table :: t.inner, n.kind = .cell) ∧
  ∀ q ∈ @onces rooms ⟨2⟩ i, (under i q.1).takes q.2) ∧ once.reads onceKeys [] ∧
  ∀ i ≤ Menu.layers, ∀ P ∈ roomy i, let K := upon i P.kind; K.takes P.rules ∧ (∀ t ∈ P.tabs, K.takes t.own ∧ K.first t.cell.ixs) ∧ ∀ t ∈ P.laid, K.first t.cell.ixs
def family : Menu.Family := { Hybrid.family with
  masks i := if i = 0 then ((masks 0).extract 1 9).map grained else (masks i).drop 9
  needs i := ["layer", "state_space", "state_space", "attention", "attention", "experts", "experts", "experts", "experts"].zip ((masks i).map grained)
  data _ := ExpertRules.data ++ (Reach.MambaRules.data ++ Deal.data)
  tabs _ i := (roomy i).flatMap fun P => P.tabs.map (upon i P.kind).tab
  rules _ i := .all ((roomy i).map fun P => let K := upon i P.kind; .all [K.rules P.rules, { zero := P.tabs.flatMap K.zeros }])
  nowEx _ i := letI := rooms; (if i = 0 then 0 else ofMiddle i (·.marker room)) + ofStream (·.marker room) i
  once := once
  Format := once.Passes []
  code w u i t := (@stream (shapeOf w) w u i t).code
  now w := @caps (shapeOf w) w
  keys := keys
  promised _ i := .all ((roomy i).map fun P => .all [P.promised, { zero := P.laid.flatMap (upon i P.kind).zeros }])
  naming _ := let N := Hybrid.family.naming room; {
    name n := if 1024 ≤ n.layer ∧ n.kind = .cell ∧ n.key.startsWith "attention/" then some (s!"layer{n.layer % 128 - 1}/attention/far{n.layer / 1024 - 1}/" ++ n.key.drop 14, 0) else N.name n
    axes := (@group rooms, "group") :: Reach.MambaRules.axes ++ [(Reach.fold, "far_fold"), (Reach.other, "holder"), (Reach.otherSlot, "held"), (room.span, "row"), (room.span, "tile_row")] ++ N.axes } }
end KL.Super.Hybrid.Far
