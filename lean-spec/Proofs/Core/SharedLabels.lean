-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Labels
import Proofs.Core.SharedSites

/-! Co-committed services have labels that pass, with one label for the weights. -/

noncomputable section
namespace Proofs.Core.Shared
open Statements Proofs.Framing

theorem stored_label [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) (i) : (z.member i).published.iop.weights.label = (z.member 0).published.iop.weights.label := by
  obtain ⟨V, k⟩ := facts z
  have own (pp : SeparatedParameters flashProveChecker flashProveTranslator) {V} (c : Core.Chosen pp.description V) : pp.published.iop.weights.label = (V.contents 0).schedules.model.frame := by
    refine (congrArg (·.iop.weights.label) (c.interpret pp.published.separators)).trans ?_
    obtain ⟨⟨spec, par, ⟨version, last, raw, data'⟩, passes⟩, labels⟩ := pp
    obtain rfl : V.last = last := c.is.1
    exact congrArg (·.label) (Honest.stored_eq (Front.Is.read c.is))
  rw [own _ (k.chose i), own _ (k.chose 0)]
  exact congrArg (·.1.2.2.2) (k.forms i 0)

theorem shared_labels [s : KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) : ∃ A : DeterministicAlgorithm (Fin (z.last + 1) → DomainSeparators),
    A.toRandomized.QueryBound ((z.last + 1) * 2 ^ 12) ∧ ∀ hash i, let pp j : SeparatedParameters flashProveChecker flashProveTranslator := { (z.member j).toSeparatedParameters with separators := A.evaluate hash j }
      (pp i).separatorsPass.evaluate hash ∧ (pp i).iop.weights.label = (pp 0).iop.weights.label := by
  obtain o | rfl := s.either
  · refine ⟨pure fun j => publishedSeparators (z.member j).description, Keys.bound_pure .., fun h i => ⟨?_, stored_label z i⟩⟩
    refine Honest.evaluate_allM.trans (List.all_eq_true.2 fun j _ => ?_)
    show (checkSeparators _ _ j).evaluate h = true
    rw [checkSeparators, o]; classical exact decide_eq_true rfl
  have own (pp : SeparatedParameters flashProveChecker flashProveTranslator) : pp.iop.weights.label = pp.separators.label := by
    obtain ⟨V, h, -⟩ := reads pp
    exact congrArg (·.iop.weights.label) (h.interpret pp.separators)
  choose each few passes F parsed label using fun i => Honest.labels_made (z.member i).toSeparatedParameters
  obtain ⟨A, short, result⟩ := all_in_turn each few
  replace short : A.toRandomized.QueryBound ((z.last + 1) * 2 ^ 12) := by simpa only [Finset.sum_const, Finset.card_fin, smul_eq_mul] using short
  have form i j : KL.Bridge.reading (F i 0).schedules (F i 0).layout false = KL.Bridge.reading (F j 0).schedules (F j 0).layout false := by
    simpa only [writtenForms, show _ = _ from parsed i, show _ = _ from parsed j, Option.elim, writtenForm] using ((check_gives (z := z)).2 i j).1
  have same i j h : ((each i).evaluate h).label = ((each j).evaluate h).label := by
    have b := ((check_gives (z := z)).2 i j).2
    simp only [titleOf, show _ = _ from parsed i, show _ = _ from parsed j, Option.map_some, Option.some.injEq] at b
    rw [label, label, b, framing_congr (form i j)]
  refine ⟨A, short, fun h i => ?_⟩
  simp only [own, result]
  exact ⟨passes i h, same i 0 h⟩

end Proofs.Core.Shared
