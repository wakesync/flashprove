-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rules of a class's families on the shorter axes of its keys. -/
import KL.MenuLine
import KL.ReachSuperRooms
namespace Readable.Direct
open KL KL.Spec KL.Ints Nemotron
open KL.Menu (Depth Family Mask wide)
/-- Kinds of blocks with their masks, tables and rules. -/
abbrev Kinds := List (Masks × List Tab × Rules)
def Kinds.tabs (ks : Kinds) : List Tab := ks.flatMap fun q => q.2.1.map q.1.tab
def Kinds.rules (ks : Kinds) : Rules := .all (ks.map fun q => .all [q.1.rules q.2.2, {zero := q.2.1.flatMap q.1.zeros}])
namespace IntsCut
open KL.Sized
open Llama (Dial member)
@[reducible, simps] def cut : Shape := ⟨8191, 15, 31, 255, 63⟩
attribute [local instance] cut
@[simps] def groups : Var := ⟨63, 39⟩
def groupMask : Mask := ⟨0, "mask/routed0", group, 1⟩
def part : List Mask := [wide, groupMask]
def overGroups (x : Ex) : Ex := .sum groups (weight 0 "mask/routed0*" (each [groups]) * x)
variable (B : Batch) (i : ℕ)
def block : Rules := {zero := [output B i,
  held i "inner/features" (tok B [two, channel]) - (switch i "plain" * coded B i "inner" 32 + switch i "experts" * coded B i "routed/inner" 32),
  held i "u" (tok B [dense, member]) - plainSum B i "up",
  held i "end" (tok B [channel]) - (wordOf i "words/keep" * held i "middle" (tok B [channel]) + .sum dense (down B i "" [] dense) +
    switch i "experts" * picked B i (overGroups (down B i "routed_" [expert] groups)))]}
/-- A layer, given the tables and rules of its heads. -/
def tablesBy (heads : List Tab) : List Tab := (outer i).rest B i (source i) :: if i = 0 then [] else heads ++ [plainTable B i]
def layerBy (heads : List Rules) : Rules :=
  .all (closing B i :: if i = 0 then [] else heads ++ [inner.words B i "middle" 0, (plainTable B i).own, block B i])
def halves : Kinds := [(under [wide] (switch i "plain"), [inner.inner B i none], (inner.inner B i none).own),
  (under part (switch i "experts"), [routedInner B i, routedTable B i], routing B i)]
def promised : Rules := if i = 0 then {} else .all [promisedWhole B i, promisedPart B i]
section
variable [Reach] [Dial]
def headTables : List Tab := letI := folded B; [queryTable B i, keyTable B i, scores B i, outputRest B i [gA, hA] [Llama.pA, Llama.cA]]
def headRules : List Rules := [(queryTable B i).own, (keyTable B i).own, project B i, attends B i]
def kinds : Kinds := (under (whole i) (awake i), tablesBy B i (headTables B i), layerBy B i (headRules B i)) :: if i = 0 then [] else halves B i
end
open KL.Reach
variable (c : Cells) [Deal]
attribute [local instance] Reach.far
def farTables : List Tab := [Int.queryTable i, Int.keyTable i, Int.nearTable c i, Int.outputTable i]
def farRules : List Rules := [(Int.queryTable i).own, (Int.keyTable i).own, Int.project i, Int.attends c i]
def farKinds : Kinds := (Int.beneath (whole i) (awake i), tablesBy room i (farTables i c), layerBy room i (farRules i c)) :: if i = 0 then [] else
  (Int.beneath Int.farMasks (switch i "far"), Int.farTables c i, Int.farAll c i) :: halves room i
end IntsCut
namespace SuperCut
open KL.Super KL.Super.Hybrid
variable [Depth]
@[reducible] def cut : Shape := ⟨8191, 7, 15, 15, 31, Depth.picks.2 - 1, 63, 8192 / Depth.grain * Depth.grain - 1, 8191, 2 ^ 20, by
  have := Nat.div_mul_le_self 8192 Depth.grain; have : Depth.picks.2 ≤ 32 := by unfold Depth.picks; split <;> simp
  omega⟩
@[reducible] def bytes : Bytes := ⟨2⟩
attribute [local instance] cut bytes Depth.reach
variable (B : Batch) (i : ℕ) (kind : String)
def masks : List (Var × Nm) := [(d, wide.name), (group, ⟨.weight, 0, "mask/group*"⟩), (head, ⟨.weight, 0, "mask/member0*"⟩),
  (query, ⟨.weight, 0, "mask/query0*"⟩), (keyHead, ⟨.weight, 0, "mask/key_head*"⟩), (pick, ⟨.weight, 0, "mask/pick*"⟩),
  (expert, ⟨.weight, 0, "mask/expert*"⟩), (neuron, ⟨.weight, 0, "mask/m0*"⟩), (shared, ⟨.weight, 0, "mask/s0*"⟩), (piece, ⟨.weight, i, "mask/bytes*"⟩)]
def underBy (stored : List String) : Masks := ⟨(masks i).filter (·.1.name ∈ axesOf kind), switch i kind, (·.key ∈ stored)⟩
def under : Masks := underBy i kind storedKeys
def upon : Masks := let K := underBy i kind Far.storedKeys; if kind ∈ ["state_space", "narrow", "wide"] then
  K.also ([Reach.MambaRules.up, Reach.MambaRules.keyUp].map (·, ⟨.weight, 0, "mask/group*"⟩)) else K
def near : List Part := letI := KL.Menu.fold B; parts B i
def far [KL.Reach.Deal] : List Part := letI := KL.Menu.fold KL.Reach.room; Far.parts i
def kinds (K : String → Masks) (l : List Part) : Kinds := l.map fun P => (K P.kind, P.tabs, P.rules)
def promised (l : List Part) : Rules := .all (l.map (·.promised))
def now : Ex := (if i = 0 then 0 else ofMiddle i (·.marker B)) + ofStream (·.marker B) i
end SuperCut
def widePromised (B : Batch) (i : ℕ) : Rules := letI := Broad.rooms; if i = 0 then {} else .all [Broad.promisedWhole B i, Broad.promisedPart B i]
end Readable.Direct
