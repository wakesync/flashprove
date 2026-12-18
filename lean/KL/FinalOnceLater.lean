-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceLater.lean: statement 5 under keys for batches and one-time files where a client's files are shown later, with drawn routines and for sealed files; what the simulators ask; routines and tables.
 -/
import KL.FinalOnceSealed
import KL.FinalOnceShown
import KL.FinalKeyedTables
noncomputable section
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler FlashProve.Compiler.Later VerifiableInference
open scoped ENNReal Classical
variable {setup : Setup} {kinds} {rooms : Rooms kinds}
namespace Once
variable [Lifetime] (formed : setup.FormedOnce) (provider standIn : Provider setup) (samePlans : standIn.plans = provider.plans) {safeguard : setup.Safeguard} {weights : setup.Weights}
include formed samePlans
omit samePlans standIn [Lifetime] in
/-- The simulators ask the hash function seldom at all tags, and so do the first step and the added programs. -/
theorem simulatorsAskFew : (∀ made, let bytes := setup.stamping.bytes made
      (setup.kernel.under (setup.names bytes) bytes.batch.length).AsksFew provider.planned ((provider.tables.named _).tagged _) (provider.plans.links setup.schedules.pair) (provider.somePlaces, someTag) (tier setup.schedules.pair) (honestLinks setup.schedules provider.plans)) ∧
    setup.stamping.run.QueryBound (2 ^ 42) ∧ (Setup.addingBehind setup.stamping fun _ => id).Asks (2 ^ 48 + 2 ^ 49) (5 * 2 ^ 47 + 4) := by
  have c := Final.Proof.checked setup.accepted; have k := PublicFiles.cheap formed setup.accepted
  refine ⟨fun made => ?_, k.1, Recast.Asks.behind (Spun.stampedAsks _ _ _ _ _ c.1 formed.1 c.2.1 k.2)⟩
  intro bytes
  let S := setup.kernel.under (setup.names bytes) bytes.batch.length
  have yes : S.passes := Pair.passes_named _ _ (Keyed.Proof.ready formed.1 provider).1.1
  have b : S.toPair.sizes.start ≤ 2 ^ 48 := (Final.Proof.efforts provider).1
  have e : S.toPair.batchEffort ≤ 4 * tier setup.schedules.pair := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Final.Proof.planned provider)).1).2).2.2.1
  have more {M P O V R : Type} {f} {d : Drafter M P O V R f} {x y x' y'} (k : Asks d x y) (u : x ≤ x') (v : y ≤ y') : Asks d x' y' := ⟨QueryBound.mono' _ u k.1, fun r m => QueryBound.mono' _ v (k.2.1 r m), k.2.2⟩
  refine ⟨more (Spun.kernel_asks _ yes).1 b e, (Spun.kernel_asks (H := provider.planned) (W := (provider.tables.named _).tagged _) (provider.somePlaces, someTag) yes).2, fun links trees => ?_⟩
  have d : S.atLink.toPair.sizes.start ≤ 2 ^ 48 := (of_decide_eq_true (Bool.and_eq_true_iff.1 links).2).2.2.2
  have rule := Spun.some_rule (Final.Proof.plannedAll provider).1.plans (Final.Proof.plannedAll provider).1.meets
  exact (Spun.linking_asks _ trees yes (Pair.atLink_passes yes fun | false => rule false | true => rule true)).imp (more · b (add_le_add e d)) fun k r n => QueryBound.mono' _ d (k r n)
end Once
/-- **Under any bytes** a routine serves as a staff on the same plans, and the provider's own tables are a routine that its picks fit. -/
theorem Rooms.Once.routine_isTables (provider : rooms.Provider) (safeguard weights budget) :
    (∀ routine : Routine provider.toStaff safeguard weights, ∃ staff : rooms.Staff, staff.plans = provider.plans ∧ ∀ bytes, routine.bareUnder bytes budget = staff.bareUnder bytes budget (weights, safeguard)) ∧
    ∃ routine : Routine provider.toStaff safeguard weights, provider.PicksBy routine ∧ ∀ bytes, routine.bareUnder bytes budget = provider.toStaff.bareUnder bytes budget (weights, safeguard) := by
  refine ⟨fun routine => ⟨Rooms.Proof.adopting routine, rfl, fun bytes => Keyed.Proof.adoptedUnder bytes routine budget⟩, ⟨provider.tables, (provider.meets.at _).less nofun, provider.fill⟩, fun i l h => (provider.picks _ _ i l h).2, fun _ => ?_⟩
  have blind {I} (C : Troupe HashCore.F128.p128 I) (J first a b N x) : Cards.Rooms.unruledUnder C J first a budget N x = Cards.Rooms.unruledUnder C J first b budget N x := rfl
  exact blind provider.toStaff.tagged ..
end KL.Final
