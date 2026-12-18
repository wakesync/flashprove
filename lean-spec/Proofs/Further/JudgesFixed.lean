-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Slot
import Proofs.Extra.JudgeReads
import Proofs.Policy.Game

open scoped Proofs.Conditions

/-! A judge model's bits under its published separators. -/

set_option maxRecDepth 20000
noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical
namespace Proofs.Further.Judges
open Statements Proofs.Judges Proofs.Extra.Judged Proofs.Games

theorem published (pp : Params) : let s := pp.onTensors; let I := pp.published.translated
    ∃ (E : Commitment → Trace → Option I.iop.Weights) (E' : Commitment → Trace → Option I.iop.Safeguard),
      BindsWith I.iop.commit E fixedBindingError ∧ BindsWith I.iop.commitSafeguard E' fixedBindingError ∧
      RareMany (fun h (c : Commitment × Commitment) (m : List Token × ℕ × I.iop.Proof × Bytes) => (decides (I.iop.checkAll c.1 c.2 (s.judgeRequest m.1 m.2.1) m.2.2.1 m.2.2.2)).evaluate h)
        (fun h c Q m => (decides (I.iop.checkAll c.1 c.2 (s.judgeRequest m.1 m.2.1) m.2.2.1 m.2.2.2)).evaluate h = true ∧ 2 ≤ m.1.length ∧ s.Takes m.1 ∧
          ¬ ∃ w ∈ E c.1 Q, ∃ g ∈ E' c.2 Q, judgeModelRelation.Holds s (I.weights w) (I.safeguard g) (m.1, m.2.1.testBit 0)) soundnessErrorForMany := by
  obtain ⟨J, a, k, -⟩ := reads pp
  intro s; rw [a.stored]; intro I
  have A : BitCheckAgrees J.iop (src J).onceBitCheckSome (ownFrames J).proofOf id (fun _ v => ((), v)) false :=
    ⟨(ownFrames J).check_iff, fun _ => (congrFun number_eq_old _).symm, fun h c π e => congrFun ((ownFrames J).readSome_eq h c π e), fun _ => Prod.mk_right_injective _⟩
  refine ⟨extractor J, safeguardExtractor J, (commitsBind J).1, (commitsBind J).2, ?_⟩
  rw [soundnessErrorForMany_eq]
  let p (t) := 20 :: (J.requestFor t).prompt
  have all h (c : Commitment × Commitment) (m : List Token × ℕ × J.iop.Proof × Bytes) : (decides (J.iop.checkAll c.1 c.2 (s.judgeRequest m.1 m.2.1) m.2.2.1 m.2.2.2)).evaluate h = true ↔ J.iop.Allows m.2.2.1.1 (p m.1) ∧
      ((src J).onceBitCheckSome.check c (p m.1) (J.requestFor m.1).output ((ownFrames J).proofOf m.2.2.1)).evaluate h = true ∧
      ((src J).onceBitCheckSome.read c ((src J).onceBitCheckSome.shared ((ownFrames J).proofOf m.2.2.1)) [m.2.2.2]).evaluate h (slotNumber m.2.2.1.2.2.slotString) = some ((), m.2.1) := by
    rw [Core.checkAll_reads, k.request, A.check]; erw [A.read]
    exact ⟨fun ⟨x, y, z, v⟩ => ⟨x, ⟨z, y⟩, congrArg (Option.map _) v⟩, fun ⟨x, ⟨z, y⟩, v⟩ => ⟨x, y, z, Option.map_injective (A.injective m.2.2.1.1) v⟩⟩
  refine (src_verdictsAdaptive_iff_rare.1 (((src J).onceVerdictsOfSomeSlots J.formed).2 (fun x => [x]) fun _ => by simp)).mono
    (fun m => (p m.1, (J.requestFor m.1).output, (ownFrames J).proofOf m.2.2.1, [m.2.2.2]))
    (fun m r => decide (J.iop.Allows m.2.2.1.1 (p m.1) ∧ (p m.1, true) ∈ r.1 ∧ r.2 (slotNumber m.2.2.1.2.2.slotString) = some ((), m.2.1))) (fun h c m => ?_) ?_
  · refine Bool.eq_iff_iff.2 ((all h c m).trans (.trans ?_ decide_eq_true_iff.symm)); simp [eq_comm (a := true)]
  rintro h c Q m ⟨yes, two, takes, no⟩
  obtain ⟨-, u, v⟩ := (all h c m).1 yes
  refine ⟨_, .head _, u, _, (congrArg _ (A.slot _)).trans v, fun ⟨w, a, g, b, right⟩ => no ?_⟩
  obtain ⟨w, rfl⟩ := (weightsEquiv J).surjective w; obtain ⟨g, rfl⟩ := (safeguardEquiv J).surjective g
  exact ⟨w, (mem_map_symm ..).2 a, g, (mem_map_symm ..).2 b, k.isModel w, k.members g, (bit_of_right J two (right_of_reading J right)).trans (k.bit w g two takes).symm⟩
end Proofs.Further.Judges
