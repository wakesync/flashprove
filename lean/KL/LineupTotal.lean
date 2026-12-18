-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LineupTotal.lean: the branches' debts for completeness. -/
import KL.Lineup
import KL.FarTotal
namespace KL.Ends
open Spec
/-- A body's honest side, the most that a sum of the head comes to, and the plainest weights. -/
structure Honesty extends Body.Honest where
  most : ℕ
  blank : Blank
structure Honesty.Serves (H : Honesty) (S : Model) : Prop where
  reach : S.Reaches H.toHonest H.most
  valid : ∀ w, S.body.Format w → H.Valid w
  blank : ∀ W, Lies (H.blank ++ S.endsBlank) W → S.body.Format W.weights
  real : ∀ X ∈ S.real, (S.doing X).Reaches H.toHonest H.most
theorem Honesty.Serves.worked {H : Honesty} {S : Model} (h : H.Serves S) : S.worked.Reaches H.toHonest H.most := by
  obtain e | ⟨-, X, m, e⟩ := S.worked_cases <;> rw [e]; exacts [h.reach, h.real X m]
namespace Lineup
variable (U : Lineup) (three : Bool)
def honests : List Honesty := U.pick three (fun _ D => ⟨Menu.linedHonest D, Menu.logit, Menu.linedBlank D⟩)
  (fun S => ⟨Ten.honest S, S.logit, Ten.blank S⟩)
  fun S P _ => ⟨Every.honest S P, S.logit, Ten.blank S⟩
def served : Bool := match U with | menu _ D => Menu.linedServed D | ten S => S.ok && S.full | exact Z .. => Z.sources < 2 ^ 100 | hybrid Z S .. => S.tidy Z | every S .. => Every.full S.1 | far _ _ _ _ K => K.total
/-- Of a function with long numbers: what else holds, the plainest weights, and the honest side. -/
def lateMore (B : Batch) (q : Manner) : Both × Blank := match U.whole B q, U.distant B q with | some W, _ => (W.more, W.blank) | _, some X => (X.more, X.blank) | _, _ => (U.blend B q).elim ({}, []) fun X => (X.more, X.blank)
noncomputable def lateHonest (B : Batch) (q : Manner) : Branch.Honest := match U.whole B q, U.distant B q with | some W, _ => W.honest | _, some X => X.honest | _, _ => (U.blend B q).elim ⟨⊥, ⊥, {}, 0⟩ (·.honest)
variable {U three}
theorem few (ok : U.served) {B q W} (k : W ∈ U.whole B q) : W.Z.sources < 2 ^ 100 ∧ U.models three = [] := by cases U <;> cases k <;> exact ⟨of_decide_eq_true ok, rfl⟩
theorem late_whole {B q W} (k : W ∈ U.whole B q) : U.late B q = some (W.player, W.late) ∧ U.lateMore B q = (W.more, W.blank) ∧ U.lateHonest B q = W.honest := by cases U <;> cases k <;> exact ⟨rfl, rfl, rfl⟩
theorem late_distant {B q X} (k : X ∈ U.distant B q) : U.late B q = some (X.player, X.late) ∧ U.lateMore B q = (X.more, X.blank) ∧ U.lateHonest B q = X.honest ∧ (U.served → X.K.total) := by cases U <;> cases k <;> exact ⟨rfl, rfl, rfl, id⟩
theorem late_blend {B q X} (k : X ∈ U.blend B q) : U.lateMore B q = (X.more, X.blank) ∧ U.lateHonest B q = X.honest ∧ (U.served → U.suits B → X.toWhole.ok → X.Total) := by
  cases U <;> cases k; exact ⟨rfl, rfl, fun s h f => Bf16.Mix.Sizes.total (Bool.and_eq_true_iff.1 h).2 f.2.2.1 s⟩
theorem zip_pick {α β m m' e k e' k'} : (U.pick (α := α) three m e k).zip (U.pick (α := β) three m' e' k') =
    U.pick three (fun P D => (m P D, m' P D)) (fun S => (e S, e' S)) fun S P n => (k S P n, k' S P n) := by cases U <;> cases three <;> rfl
theorem reaches_at {S : Model} {H L B q} (h : S.Reaches H L) : (S.at B q).Reaches H L := h
theorem total (ok : U.served) : ∀ q ∈ (U.models three).zip (U.honests three), q.2.Serves (q.1.at oneSlot 0) ∧ ∀ (B : Batch) m, B.broad → U.ok B → (q.1.at B m).worked.body.PacksTotal q.2.toHonest B := by
  have l {b b' W} (h : Lies (b ++ b') W) := h.mono (List.subset_append_left ..)
  rw [models, honests, zip_pick]
  refine all_pick (by rintro _ D rfl; exact ⟨⟨reaches_at (Menu.lined_reaches (of_decide_eq_true ok).1), fun w v => ⟨(congrFun (Menu.valid_is.trans Menu.format_is.symm) w).mp v.1, v.2⟩, fun W h => Menu.lined_blank ok (l h), nofun⟩, fun B _ h k => by rw [Model.worked_eq (.inr rfl)]; exact Menu.lined_total ok h (Bool.and_eq_true_iff.1 k).1⟩) (fun S e => ?_) fun S P n e => ?_
  rotate_right
  · subst e; obtain ⟨a, b⟩ := Every.of_full ok
    exact ⟨⟨fun _ _ u t v h _ _ k => Every.flat_logit a (S.1.passes_of b) h u t (k.trans_eq S.1.dims.lines_eq), fun _ => id, fun _ h => Ten.blank_format a b (l h) (h.zero (List.mem_append_right _ (.tail _ (.head _))) (by simp)), nofun⟩, fun _ _ _ k => absurd k Bool.false_ne_true⟩
  · subst e; obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 ok
    refine ⟨⟨fun _ _ u t v h _ _ k => Every.flat_logit a (S.passes_of b) h u t (k.trans_eq S.dims.lines_eq), fun _ => id, fun _ h => Ten.blank_format a b (l h) (h.zero (List.mem_append_right _ (.tail _ (.head _))) (by simp)), fun X m => ?_⟩, fun _ m h k => ?_⟩
    · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (show (if S.even then _ else none) = some X from m)
      exact fun _ _ u t v h _ _ k => Ten.logit_le a (S.passes_of b) h u t (k.trans_eq S.dims.lines_eq)
    have y := Ten.packsTotal a b h (of_decide_eq_true (Bool.and_eq_true_iff.1 k).2).1
    obtain ⟨c, d⟩ | ⟨c, -⟩ := ten_worked (q := m) k <;> rw [c]; exacts [Every.packsTotal (early k).1 d y, y]
theorem spread_total {B m} (ok : U.served) (h : U.suits B) (r : U.roomy B) (p : U.spread) : ∀ q ∈ (U.models three).zip (U.honests three), (q.1.at B m).worked.body.TotalOn q.2.toHonest B q.1.Lined := by
  cases U
  case menu P D => exact List.forall_mem_singleton.2 (by rw [Model.worked_eq (.inr rfl)]; exact ((Menu.spread_total (Menu.fulfilled.far (of_decide_eq_true ok).1 p).2 (far_suits h p)).narrowed (of_decide_eq_true ok).2.1).on _)
  all_goals cases p <;> simp only [suits, Bool.and_eq_true, decide_eq_true_eq] at h
  exacts [by simp [models, pick], List.forall_mem_singleton.2 (by rw [Model.worked_eq (.inr rfl)]; exact (Every.total h.1.1 ok r).on _)]
end Lineup
end KL.Ends
