-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bridge.JointProvers
import Proofs.Bridge.Stated.Joint
open Statements Statements.Bridge Surface
theorem Bridge.jointAndLinkedUsesExist : delta% New.jointAndLinkedUsesExist := fun n => by
  refine ⟨fun free => ?_, ⟨1, 1⟩, fun _ => (0, 0), ⟨by decide, fun i => ?_, fun i j _ => by rw [(Fin.fin_one_eq_zero i).trans (Fin.fin_one_eq_zero j).symm]⟩, by decide, by decide⟩
  · obtain ⟨g, u, v⟩ : ∃ g ∈ Published.together, n.old ∈ g.1 := by revert free; cases n <;> simp [Published.together, ProtocolName.old, ProtocolName.IsRestricted]
    have links : ∀ g ∈ Published.together, g.2 = 26 := by simp [Published.together]
    obtain ⟨_ | ⟨a, l⟩, k⟩ := g; · cases v
    have e : List.ofFn (fun i : Fin (l.length + 1) => ((a :: l).get i).new.old) = a :: l := by simp only [Published.old_new]; exact List.ofFn_get (a :: l)
    obtain ⟨i, hi⟩ := List.get_of_mem v
    refine ⟨l.length, fun i => ((a :: l).get i).new, fun _ => ⟨1, 26⟩, together_iff.2 ⟨k, by rw [e]; exact u, fun i => ⟨(links _ u).symm, ?_⟩⟩, ⟨i, by dsimp only; rw [hi, ProtocolName.new_old]⟩, fun _ => Nat.one_pos⟩
    dsimp only; generalize ((a :: l).get i).new = m; exact (m.covers_iff (b := ⟨1, 26⟩)).1 (by cases m <;> exact ⟨by decide, by decide⟩)
  · rw [Fin.fin_one_eq_zero i, Fin.sum_univ_succ, Fin.sum_univ_zero]; cases n <;> exact ⟨rfl, by decide, by decide⟩
