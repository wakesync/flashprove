-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeys.lean: statements 4 and 5 for a provider that draws its tables (such as secret signs) and hashes its draws from keys. -/
import KL.Final
import KL.CardsSigns
import KL.FreeSigns
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal
noncomputable section
/-- The service as it is, or with all its draws hashed from a fresh seed for each turn and from lasting keys. -/
def fromKeys {I : Interface} (keys : Option (KeyPlan I.Call)) (service : Service I) : Service I := keys.elim service (service.derived ·.derivation)
namespace Provider
variable {setup : Setup} (provider : Provider setup)
/-- Other tables that meet the rules, take the same batches and give the same verdicts. -/
def Tables : Type := {tables // setup.kernel.Meets provider.planned tables ∧ tables.admits = provider.tables.admits ∧ tables.verdict = provider.tables.verdict}
def taking (tables : provider.Tables) : Provider setup :=
  { provider with tables := tables.1, meets := tables.2.1, admits := by rw [tables.2.2.1]; exact provider.admits, verdicts := by rw [tables.2.2.2]; exact provider.verdicts }
end Provider
end
variable {setup : Setup} (provider : Provider setup) {count : ℕ} (tables : Fin (count + 1) → provider.Tables)
namespace Proof
include provider in
theorem efforts : setup.schedules.pair.sizes.start ≤ 2 ^ 48 ∧ setup.schedules.pair.batchEffort ≤ 4 * 2 ^ 51 := by
  have a := Bool.and_eq_true_iff.1 (planned provider)
  exact ⟨(of_decide_eq_true a.2).2.2.2.2.2.1, (of_decide_eq_true (Bool.and_eq_true_iff.1 a.1).2).2.2.1.trans (by unfold tier; split <;> norm_num)⟩
end Proof
variable (safeguard : setup.Safeguard) (weights : setup.Weights)
omit tables safeguard weights
/-- **Any entries at the leaves that klq prints have tables.** That they give every choice of signs is a reading of the plans. The tables differ from the provider's at these leaves alone. -/
theorem anySigns (signs : List Bytes → setup.Places → setup.kernel.Secrets → Leaves (ZMod p128)) :
    ∃ tables : provider.Tables, (tables.1.model = provider.tables.model ∧ tables.1.safe = provider.tables.safe ∧ tables.1.index = provider.tables.index) ∧ ∀ string places secrets texts,
      tables.1.batch string places secrets texts = laySigns (provider.plans.signs setup.schedules.pair) (signs string places secrets) (provider.tables.batch string places secrets texts) :=
  ⟨⟨provider.tables.signed _ signs, provider.meets.signed (fun _ => Scrolls.signs_free) signs, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
end KL.Final
