-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes of the state space mixer stand for the variables of its rules (KL.Bf16.Mix.Scan). -/
import Dyadic.Tiles
import Protocol.Mixed.Steps
noncomputable section
namespace Readable.Direct.Dy
set_option linter.unusedSimpArgs false
open KL KL.Spec Readable.Model Model Readable.Bfloat Readable.Mixed
open Bf16.Mix (Scan)
open Nemotron (tok each Axis.keyspan Axis.key)
instance : Names headChannels ["channel0", "channel1"] := by unfold headChannels; exact names_ofD
instance : Names Mixed.states ["state0", "state1"] := by unfold Mixed.states; exact names_ofD
instance : Name tap "tap" := ⟨rfl, rfl, rfl⟩
instance : Name either "either" := ⟨rfl, rfl, rfl⟩
instance : Name edge "edge" := ⟨rfl, rfl, rfl⟩
def back : Axis := axis "back" 2
instance : Name back "back" := ⟨rfl, rfl, rfl⟩
instance : Stands Scan.lane64 headChannels 112 := ⟨rfl, volume_splitAxis (by simp)⟩
instance : Stands Scan.states Mixed.states 113 := ⟨rfl, volume_splitAxis (by simp)⟩
instance : Stands Scan.tap [tap] 114 := ⟨rfl, rfl⟩
instance : Stands Scan.which [either] 115 := ⟨rfl, rfl⟩
instance : Stands Scan.edge [edge] 116 := ⟨rfl, rfl⟩
instance : Stands Scan.back [back] 118 := ⟨rfl, rfl⟩
variable [M : Mixed]
abbrev scan : Scan := M.sizes.scan
def margins : Axes := splitAxis "side" (roundUp (2 * M.sizes.heads) 128) [4, 32]
instance : Name group "group" := ⟨rfl, rfl, rfl⟩
instance : Names members ["fellow0", "fellow1"] := by unfold members; exact names_ofD
instance : Names scanHeads ["group", "fellow0", "fellow1"] := by unfold scanHeads; infer_instance
instance : Names ofX ["group", "fellow0", "fellow1", "channel0", "channel1"] := inferInstanceAs (Names (scanHeads ++ headChannels) (_ ++ _))
instance : Names ofBC ["either", "group", "state0", "state1"] := by unfold ofBC; infer_instance
instance : Names keys ["keyspan", "key"] := by unfold keys; infer_instance
instance : Names margins ["side0", "side1", "side2"] := by unfold margins; exact names_ofD
instance : Names mark ["marks", "mark"] := by
  unfold mark; dsimp only; split; · infer_instance
  exact Names.wider
/-- The sizes that the pages take. Requests don't share slots. -/
class Scans : Prop where
  (ok : scan.ok) (flat : M.packed = false) (marks : Readable.volume mark = max M.spans 32)
variable [S : Short] [T : Spanned] [K : Scans]
theorem scan_ok : 0 < M.sizes.groups ∧ 0 < scan.members ∧ M.sizes.groups * scan.members = M.sizes.heads ∧ M.sizes.heads < 256 := of_decide_eq_true K.ok
instance : Stands scan.group [group] 110 := ⟨rfl, (mul_one _).trans (Nat.sub_add_cancel scan_ok.1).symm⟩
instance : Stands scan.member members 111 := stands_split scan_ok.2.1
instance : Stands (Scan.mark batch) mark 117 := ⟨rfl, K.marks.trans (Nat.sub_add_cancel (by omega)).symm⟩
instance : Stands scan.seat margins 119 := ⟨rfl, by
  have := scan_ok; have := Nat.mul_pos this.1 this.2.1
  rw [margins, volume_splitAxis (by simp)]; simp [roundUp, ceilDiv, Bf16.Mix.Sizes.scan]; omega⟩
/-- A head of a token, and a key of it. -/
abbrev headDict : Dict := (scan.group, [group]) :: (scan.member, members) :: tokDict
abbrev keyDict : Dict := [(Axis.keyspan batch, [keySpan]), (Axis.key, [Model.key])]
abbrev headGroups : List Axes := tokGroups ++ [[group], members]
theorem spells_heads {D} (s : headDict ⊆ D) : Spells D (tok batch scan.heads') headGroups :=
  spells_tok (List.Subset.trans (by amid) s) (.one (s (by simp)) (.one (s (by simp)) .nil))
end Readable.Direct.Dy
