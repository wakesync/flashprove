-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJudgeKeys.lean: statements 4 and 5 for a judge that draws its tables (such as secret signs) and hashes its draws from keys. -/
import KL.FinalJudgeServe
import KL.FinalKeys
namespace KL.Final.Judge
open KL.Klv KL.Bridge KL.Main FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {judge : Judge} {count : ℕ} (provider : judge.Provider)
noncomputable section
namespace Provider
/-- Other tables that meet the rules, take the same batches and give the same verdicts. -/
def Tables : Type := {tables // judge.kernel.Meets provider.planned tables ∧ tables.admits = provider.tables.admits ∧ tables.verdict = provider.tables.verdict}
def taking (tables : provider.Tables) : judge.Provider := { provider with tables := tables.1, meets := tables.2.1, admits := tables.2.2.1.trans provider.admits, verdicts := tables.2.2.2.trans provider.verdicts }
end Provider
end
namespace Proof
theorem planned : let S := judge.kernel; (S.passes ∧ S.Settled ∧ S.Rights) ∧ S.Planned provider.planned provider.tables provider.plans.certs provider.plans.tails ∧ S.toPair.sizes.start ≤ 2 ^ 48 ∧ S.toPair.batchEffort ≤ 4 * 2 ^ 51 := by
  have h := (Bool.and_eq_true_iff.1 provider.accepted).1; have c := (Says.Judging.checked judge.accepted).1; have k := Bool.and_eq_true_iff.1 h
  obtain ⟨⟨a, b, d, e⟩, -⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  exact ⟨⟨c.passes, fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩, fun s => (c.forces s).2.2, c.blind⟩, ⟨a, b, ⟨(of_decide_eq_true k.2).1.1, d⟩, provider.meets, e⟩, (of_decide_eq_true k.2).2.2.2.2.2.1,
    (of_decide_eq_true (Bool.and_eq_true_iff.1 k.1).2).2.2.1.trans (by unfold tier; split <;> norm_num)⟩
end Proof
/-- **Any entries at the leaves that klq prints have tables.** That they give every choice of signs is a reading of the plans. The tables differ from the provider's at these leaves alone. -/
theorem anySigns (signs : List Bytes → judge.kernel.Secrets → Leaves (ZMod p128)) :
    (∃ tables : provider.Tables, (tables.1.model = provider.tables.model ∧ tables.1.safe = provider.tables.safe ∧ tables.1.index = provider.tables.index) ∧ ∀ string mode secrets texts,
      tables.1.batch string mode secrets texts = laySigns (provider.plans.signs judge.schedules.pair) (signs string secrets) (provider.tables.batch string mode secrets texts)) ∧
    ∀ pin texts report, papers texts = .ok (judge.schedules, true) ∧ laidBy (laidOf texts) = judge.layout →
      Klp.judged judge.certificates judge.oneTimeNames judge.batchNames provider.plans pin texts judge.statement = some report → report.yes →
      report.signs = some (provider.plans.signs judge.schedules.pair) ∧ provider.plans.signed judge.schedules.pair := by
  refine ⟨⟨⟨provider.tables.signed _ fun s _ => signs s, provider.meets.signed (fun _ => Scrolls.signs_free) _, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩, fun pin texts report read runs yes => ?_⟩
  simp only [Klp.judged, pinned, read.1, read.2, Option.ite_none_right_eq_some, Option.some.injEq] at runs; obtain ⟨-, rfl⟩ := runs
  exact Scrolls.signsRead_some (Bool.and_eq_true_iff.1 yes).2
end KL.Final.Judge
