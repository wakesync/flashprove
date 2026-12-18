-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalPlans.lean: klq's yes gives the premises of statements 4 to 6 at the setup that klv keeps. -/
import KL.FinalEntry
import KL.FinalMore
import KL.KlpPair
namespace KL.Final
open KL.Klv KL.Main VerifiableInference
/-- **When klq accepts**, the plans pass, also for renewals within the printed numbers, which allow one at least, and any weights have a provider. The printed leaves are those of anySigns, and the plans make the signs from them. With veil=, no part is fixed and the checks on tensors pass. -/
theorem plansChecker_givesProvider (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens)
    {plans veil report} (runs : Klp.checks setup.certificates setup.oneTimeNames setup.batchNames plans veil statement tokens pin texts = some report) (yes : report.yes) :
    (setup.Planned plans ∧ (report.signs = some (plans.signs setup.schedules.pair) ∧ plans.signed setup.schedules.pair) ∧ ∀ weights,
      (∃ text : List Token × List Token, setup.ValidOutput weights text.1 text.2) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.ValidOutput weights text.1 text.2) ∧
    (∀ (_ : setup.Weights) endTokens, ∃ provider : Provider setup, provider.plans = plans ∧ provider.endTokens = endTokens ∧
      provider.batchLimit = min report.serves (2 ^ 15) ∧ 1 ≤ report.links ∧
      ∀ budget : LinkBudget, budget.links ≤ min report.links (2 ^ 15) → budget.batches ≤ report.serves → provider.Renews budget) ∧
    (veil → (∀ branch, setup.Unfixed branch) ∧ ((∀ depth dial, setup.layout.lineup ≠ .menu depth dial) → Bridge.pairOnto setup.schedules setup.layout = []) ∧
      ∀ depth dial, setup.layout.lineup = .menu depth dial → Cards.shapeFaults setup.schedules setup.layout ++ Cards.estates setup.schedules setup.layout = []) := by
  simp only [Klp.checks, pinned, if_pos read.pinned, read.read.1, read.read.2] at runs
  obtain ⟨F, m, rfl⟩ := Option.map_eq_some_iff.1 runs
  obtain rfl : F = setup.further := by
    have k := read.stated; unfold Klp.settings at m; split_ifs at m k; · exact (Option.some.inj m).symm.trans k.symm
    obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 m; exact u.symm.trans k.2.symm
  simp only [Klp.Report.yes, Klp.report, Task.spawn, Klp.served, Bool.and_eq_true, List.isEmpty_iff (l := ite ..), Option.all_eq_true] at yes
  obtain ⟨⟨⟨⟨a, links, some, room⟩, shapes⟩, veiled⟩, signs⟩ := yes
  have ok : setup.Planned plans := by
    unfold PublicFiles.Planned; rw [read.kind]; revert a; cases setup.further; swap; · exact id
    cases setup.schedules.lists.isEmpty <;> exact id
  refine ⟨⟨ok, Scrolls.signsRead_some signs, ?_⟩, fun w e => ?_, fun v => ?_⟩
  · exact (nothingIsEmpty setup).2.2.2.2.1 (of_decide_eq_true room)
  · obtain ⟨p, rfl, b⟩ := (Proof.provides setup plans ok).2.2 w e
    exact ⟨p, rfl, b, rfl, of_decide_eq_true some, fun _ x y => ⟨links, (Nat.mul_le_mul_right _ (le_min_iff.1 x).1).trans (Nat.div_mul_le_self ..), (le_min_iff.1 x).2, y⟩⟩
  rw [if_pos v, Klp.veiled] at veiled; split at veiled; swap; · cases veiled
  rename_i free
  refine ⟨fun d q k => ?_, fun n => ?_, fun P D e => ?_⟩
  · unfold Says.Further.fixesAt; split; exacts [Option.all_eq_true .. |>.mp free q k, rfl]
  · rwa [if_neg (by revert n; cases setup.layout.lineup <;> simp)] at veiled
  · rw [Klp.shaped, if_pos (by rw [e])] at shapes; rw [if_pos (by rw [e])] at veiled
    exact List.append_eq_nil_iff.2 ⟨List.isEmpty_iff.1 (shapes _ rfl), veiled⟩
end KL.Final
