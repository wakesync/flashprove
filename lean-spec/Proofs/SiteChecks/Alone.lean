-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Existence.Tables
import Proofs.Formats.Planned
import Proofs.Goals.SiteChecks
import Proofs.Long.Outputs

/-! Plans that pass for one setup pass as those of a single room. -/

namespace Proofs.SiteChecks
open KL KL.Klv KL.Final

theorem honest_most {T X proofs} (h : honest T X proofs (tier T.pair)) : honest T X proofs (2 ^ 51) := by
  have le : tier T.pair ≤ 2 ^ 51 := by unfold tier; split <;> norm_num
  simp only [honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨a, b, c, d, -⟩, e, f, g, i, j, k, l⟩ := h
  exact ⟨⟨a, b, c, by omega, by norm_num⟩, e, f, g, i, j, k, l.trans le⟩

theorem passing_of {F : PublicFiles} {X} (h : F.Planned X) (one : F.schedules.model.part.rules.length = 1) :
    Cards.Rooms.passing F.schedules F.certificates F.layout F.oneTimeNames F.batchNames X (2 ^ 51) F.shared false (F.further.map (·.1)) := by
  refine decide_eq_true ⟨one, ?_⟩
  obtain ⟨F, _ | ⟨Y, _⟩, b⟩ := F
  · cases b <;> exact decide_eq_true (Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp_left honest_most))
  · exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 h).imp_left honest_most)

end Proofs.SiteChecks
open Statements Proofs Proofs.SiteChecks

theorem Proved.setupsAreCoServices [KL.Final.Intake] : delta% Statements.Goal.setupsAreCoServices := by
  intro files read ⟨w⟩ X passes budget renews
  suffices k : files.rooms.Planned X fun _ => false from
    ⟨⟨files, ⟨X, _, k, fun _ p texts => files.iop.Admitted p (withoutScores texts), fun _ _ _ => id, fun _ _ _ _ => id⟩, budget, renews,
      fun _ => ⟨0, (files.placeEquiv 0).symm (KL.Final.Proof.facts (files.rooms.setup 0)).2.1.some⟩⟩, rfl, .rfl, rfl, fun _ => rfl⟩
  refine passes.elim (fun ⟨one, planned⟩ => ?_) id
  have : files.Faithful := Formats.faithful_of_planned passes
  obtain ⟨any, -⟩ := (KL.Final.Proof.provides (files.rooms.setup 0) _ planned).2.2 (files.weightsEquiv w) fun _ => []
  have rules : (files.contents 0).schedules.model.part.rules.length = 1 :=
    (Existence.oneBranch (files.rooms.setup 0) ((Existence.tokensAgree files.full_outputsAgree).one 0)).1.antisymm
      ((Nat.zero_lt_of_lt (any.meets.1 any.tables.model.blank).1).trans_eq (List.length_map _))
  have zero i := files.room_eq_zero i one
  have kind := (read 0).choose_spec.1.kind
  have k := passing_of planned rules
  rw [kind] at k
  have d : KL.Cards.Rooms.drafted (2 ^ 51) files.rooms.ground (files.rooms.kit X (fun _ => false) 0) = some _ := if_pos k
  refine ⟨⟨fun _ => _, fun i => (congrArg (KL.Cards.Rooms.drafted _ _ <| files.rooms.kit X _ ·) (zero i)).trans d, decide_eq_true fun x m => ?_⟩, fun i => zero i ▸ ⟨renews.1, kind⟩⟩
  obtain ⟨_, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_head? m)
  exact ⟨nofun, fun y m => by obtain ⟨_, rfl⟩ := List.mem_ofFn.1 m; exact ⟨rfl, le_rfl, List.Subset.refl _⟩⟩
