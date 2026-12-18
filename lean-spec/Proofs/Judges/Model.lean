-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Judges
import Proofs.Checks.ParametersEq
import Proofs.Checks.PlacementEq

/-! A judge's model, and its objections, are the implementation's. -/

noncomputable section
namespace Proofs.Judges
open Statements
open KL.Bridge (pair unshared honestyAt)
variable (J : Judge)

abbrev src : KL.Final.Judge := ⟨J.contents, J.description, J.accepted, J.listed⟩
theorem format_eq : J.conditions.1 = (src J).kernel.Format := rfl
theorem shaped_eq : J.conditions.2 = (src J).kernel.Shaped := rfl
theorem conditions_eq : J.conditions = ((src J).kernel.Format, (src J).kernel.Shaped) := Prod.ext (format_eq J) (shaped_eq J)
def weightsOf (w : J.iop.Weights) : (src J).Weights := ⟨arrayOf w.1, KL.clip_clip _ _, (congrFun (format_eq J) _).mp w.2⟩
def safeguardOf (g : J.iop.Safeguard) : (src J).Safeguard := ⟨arrayOf g.1, KL.clip_clip _ _, (congrFun (shaped_eq J) _).mp g.2⟩

local notation "T" => J.contents.schedules
local notation "L" => J.contents.layout

/-- The implementation's model of the judge, with what the checks say of it. -/
structure IsModel (D : KL.Ends.Model) : Prop where
  pair : pair J.contents.schedules J.contents.layout = [D.player]
  honesty : ∃ H, honestyAt J.contents.schedules J.contents.layout (unshared J.contents.schedules J.contents.layout) = [(D, H)]
  terms : D.toTerms = J.contents.schedules.terms
  ok : KL.Judge.ok D J.promptLength
  flags : D.flags = J.contents.schedules.terms.bits
  ranked : D.ranked
  marked : D.marked

theorem checks : KL.Bridge.flatSizes (KL.Says.Further.full (T).unfed) L = [] ∧
    ((L).lineup matches .ten _ ∧ (L).laid.length = 1 ∧ (T).verdicts = 4 ∧ (src J).settings.answer ≠ (src J).settings.last) ∧
    ∀ P ∈ pair T L, KL.Judge.ok P.ends J.promptLength := by
  have k := (KL.Says.Judging.parts J.accepted).2.2
  simp only [KL.Says.Judging.allFaults, List.append_eq_nil_iff, KL.Even.need_nil, decide_eq_true_eq] at k
  exact ⟨k.1.1.1, k.1.1.2.1.imp_right (.imp_right (.imp_left And.left)), fun P m => (k.1.1.2.2 P m).1⟩

theorem exists_model : ∃ D, IsModel J D := by
  obtain ⟨flat, ⟨ten, -⟩, oks⟩ := checks J
  obtain ⟨S, h⟩ : ∃ S, (L).lineup = .ten S := by
    revert ten; cases (L).lineup <;> rintro ⟨⟩; exact ⟨_, rfl⟩
  have at' (U B) : KL.Bridge.pairAt U L B = [((KL.Ends.Model.ofTen S).at B U.terms.toManner).player] := by
    unfold KL.Bridge.pairAt KL.Bridge.Setup.members; rw [h]; rfl
  have mem : ((KL.Ends.Model.ofTen S).at (unshared T L) (T).terms.toManner).player ∈ pair T L := by
    rw [pair, at']; exact .head _
  have z := (KL.Bridge.flat_facts _ _ flat).1.2.1
  obtain ⟨-, su, -, each⟩ := of_decide_eq_true (KL.Says.Judging.parts J.accepted).2.1
  replace su := of_decide_eq_true su
  refine ⟨(KL.Ends.Model.ofTen S).at (unshared T L) (T).terms.toManner, at' _ _, ?_, (z.2.1 _ mem).1, oks _ mem, (each _ mem).2.2.1,
    (su.2.1 _ mem).2.2.2.1, su.1.2.1⟩
  generalize unshared T L = B
  unfold honestyAt KL.Bridge.Setup.models; rw [h]; exact ⟨_, rfl⟩

structure Sizes : Prop where
  tokens : J.model.tokens = J.contents.schedules.terms.vocabulary
  first : J.model.firstToken = J.contents.schedules.terms.start
  question : J.contents.schedules.terms.question ≠ 0
  prompted : J.contents.schedules.terms.prompted = none
  pos : 0 < J.promptLength
  start : J.contents.schedules.terms.start.getD 0 < J.contents.schedules.terms.vocabulary

theorem sizes : Sizes J := by
  obtain ⟨D, M⟩ := exists_model J
  obtain ⟨-, -, k, -⟩ := of_decide_eq_true (KL.Says.Judging.parts J.accepted).2.1
  exact ⟨rfl, rfl, M.terms ▸ M.ok.1.2.1, M.terms ▸ M.ok.1.2.2.2, M.ok.2.1.1, k.2.2.1⟩

theorem branch_zero (w : (src J).Weights) : (L).branch w.1 = 0 := by
  obtain ⟨D, M⟩ := exists_model J
  obtain ⟨_, m, -⟩ := w.2.2.1.1
  have := (List.getElem?_eq_some_iff.1 m).1
  rw [List.length_map, show pair (src J).schedules (src J).layout = _ from M.pair] at this
  exact Nat.lt_one_iff.1 this

variable {J} in
theorem IsModel.objects {D} (M : IsModel J D) (w s text) : (src J).Objects w s text ↔
    KL.Behind.Beats D (D.logits ((L).at .weight w.1 w.1))
      (D.withQuestion ((L).at .guard w.1 s.1) (KL.Judge.prompt D J.promptLength ((L).at .guard w.1 s.1) ++ text)) := by
  have e : (KL.Bridge.pair (src J).schedules (src J).layout)[(src J).layout.branch w.1]? = some D.player := by
    erw [M.pair, branch_zero]; rfl
  exact ⟨fun ⟨P, m, h⟩ => by cases Option.mem_unique m e; exact h, fun h => ⟨_, e, h⟩⟩

section
variable {J} {D : KL.Ends.Model} (M : IsModel J D)
include M

theorem IsModel.prompted (w : (src J).Weights) (s : (src J).Safeguard) :
    KL.Judge.Prompted D J.promptLength (J.contents.layout.at .guard w.1 s.1) := by
  have told := KL.Says.Judging.prompted (c := ⊤) ⟨(checks J).2.1.1, (checks J).2.1.2.1⟩ s.2.2 0 D.player (by erw [M.pair]; rfl)
  rwa [← branch_zero J w] at told

end

theorem objects_iff (w : J.iop.Weights) (g : J.iop.Safeguard) {text : List ℕ} : J.Objects w g text ↔ (src J).Objects (weightsOf J w) (safeguardOf J g) text := .rfl

end Proofs.Judges
