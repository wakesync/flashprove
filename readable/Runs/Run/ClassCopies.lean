-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The copies that classes share. -/
import Run.ChainCopies
namespace Readable.Kernel
open Menu
noncomputable section
#steer Menu.Timetable Menu.Stream Tree Hybrid.Bounds Outline Frame View Site Axles
def chunksBy (T : Tree) (oracle : ℕ) (sets : List (String × Values)) (x : Area) : List Chunk :=
  let sets := (T.on x).map fun (s, _) => (sought Prod.fst (s.name ++ if s.scale > 1 then "^" else "") 8 sets).map (·.2); let step := atOnce / (1024 * x.places)
  if sets.all (·.isNone) then [] else (List.range' 0 (ceilDiv x.rows step) step).map fun first => ⟨T, oracle, x, sets, first, min step (x.rows - first)⟩
def maskBy (name : String) (n : ℕ) : P Axis := do
  let some (_, bound) := (sought Prod.fst ("mask/" ++ name) 8 (← parameters).words).map (·.2) | throw s!"no mask {name}"
  let m ← newMask name bound; let m := if n > 1 then m.coarser n else m
  pure { Model.axis s!"all{m.bound}" m.bound with masks := [m] }
run_meta copies [``chunksBy, ``maskBy]
def _root_.Readable.Menu.maskNamed.quick : type_of% @maskNamed := maskBy.quick
theorem _root_.Readable.Menu.maskNamed.quick_eq : @maskNamed = @maskNamed.quick := .trans (by unfold maskBy; simp only [← lookup_eq]; rfl) maskBy.quick_eq
def _root_.Readable.Menu.chunks.quick := chunksBy.quick
theorem _root_.Readable.Menu.chunks.quick_eq : chunks = chunks.quick := .trans (by unfold chunksBy; simp only [← lookup_eq]; rfl) chunksBy.quick_eq
end
def tests : List String := ["the degree in the words", "words are read", "a bare message rests on secrets"]
theorem no_test : default ∉ tests := by decide
set_option maxHeartbeats 0 in set_option maxRecDepth 100000 in
run_meta copies [``Class.batch, ``Class.commitProof, ``stopping]
end Readable.Kernel
