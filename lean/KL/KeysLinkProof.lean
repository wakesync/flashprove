-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkProof.lean: the proofs under KL/FinalKeysLinked. -/
import KL.KeysLinkSystem
import KL.FinalKeysMany
noncomputable section
namespace FlashProve.Compiler.Keys
variable {V R : Type} {K : Keys V R} (L : K.Links) (a : ∀ k, (K.desk k).Mode → List VerifiableInference.ClientRequest → Prop) (budget : VerifiableInference.LinkBudget)
def Links.admitting : (K.admitting a).Links := ⟨L.model, L.guard⟩
theorem Links.service_admitting (x) : (L.admitting a).service budget x = L.service budget x := rfl
theorem Links.simulator_admitting : (L.admitting a).simulator budget = L.simulator budget := by
  refine congrArg Star.Program.simulator (?_ : (L.admitting a).program budget _ = L.program budget _)
  unfold Links.program; congr 1
  · funext σ move requests told; rcases move with _ | m <;> rcases told with _ | t <;> rfl
  · funext σ t x told
    have o : (K.admitting a).opening = K.opening := by funext σ t l; unfold opening; split <;> rename_i e <;> erw [e] <;> rfl
    rcases told with _ | u <;> cases VerifiableInference.batchAt σ.1 t <;> first | rfl | skip
    simp only [Keys.program, o]; rfl
end FlashProve.Compiler.Keys
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (keeper : Keeper sets) (budget : LinkBudget) (safeguards : Safeguards sets) (weights : Weights sets)
namespace Proof
theorem keepsLinked {turns} : let limits : Limits (Option (Places sets)) := { Limits.withLinks ⟨fun m : Places sets => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩ with
      admits m l := (Limits.withLinks ⟨fun m : Places sets => fitting keeper safeguards weights m.1 m.2, turns, 2 ^ 64, 2 ^ 64⟩).admits m (l.map ((keeper.scoresLinked weights).tag m)) }
    ∀ m l, (keeper.limitsLinked turns).admits m l → limits.admits (keeper.routeLinked safeguards weights m l) l ∧ (keeper.routeLinked safeguards weights m l).map keeper.standsFor = m
  | none, _, y => ⟨List.map_eq_nil_iff.2 y, rfl⟩
  | .some m, l, y => (keeps keeper safeguards weights (batches := turns) m l y).imp_right (congrArg Option.some)
theorem leakLinked_eq : routedLeak (I := linkedAsRun sets) (keeper.routeLinked safeguards weights) ((keeper.scoresLinked weights).leak fun b => PMF.pure ((keeper.band.shade (fitting keeper safeguards weights)).tells (weights, safeguards) b)) = keeper.leakLinked safeguards weights := by
  funext ⟨m, members⟩; cases m; · exact (congrArg (PMF.map _) (PMF.pure_map ..)).trans (PMF.pure_map ..)
  simp only [Keeper.leakLinked, ← leak_eq]
  simp only [routedLeak, Labels.leak, PMF.pure_map]; rfl
end Proof
end KL.Final.Sets
