-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkZk.lean: definitions and lemmas for zero knowledge of the compiled files with links. -/
import KL.LinkForm
import KL.Zk
import Hide.Twin2.TopL
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.System
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (L : Links) (first : S.Mode) (trees number : ℕ) {ε : ℝ≥0∞}

theorem dominated_comm {Ω V V' : Type} {law law' : PMF Ω} {kept} {view : Ω → V} {sim : PMF V} {cut₀ : V → V} {g : V → V'} {cut : V' → V'} (e : law' = law)
    (h : Dominated law kept view (sim.map cut₀)) (comm : ∀ x, cut (g x) = g (cut₀ x)) : Dominated law' kept (fun ω => g (view ω)) ((sim.map g).map cut) := by
  rw [e, PMF.map_comp, show cut ∘ g = g ∘ cut₀ from funext comm, ← PMF.map_comp]
  exact Iop.Proof.dominated_map g h (fun _ => id) fun _ => rfl
/-- The answer in the seal, and the columns of the word, as the files of the setup show them. -/
def answerIn : List (Offline ℕ) → Bytes | ⟨_, .answer _ _ _ found :: _, _, _, _⟩ :: _ => found.flatten.flatten.drop 64 | _ => []
def tableIn (known : List (Offline ℕ)) : ℕ → Bytes := (known.map (·.table 0)).headD fun _ => []

variable {S H W L} (yes : S.accepts) (small : S.small) (plans : H.accepts S.toPrograms) (links : L.accepts S.toPrograms H) (one : S.OneSetting) (total : S.Total H W)

variable (S H L) in
/-- Trees with salts and sizes for the one-time proof and for links; the error after so many turns and queries. -/
def linkTrees : ℕ := max S.trees S.atLink.trees
variable (S) in
def linkSizes : ProverSizes := sup S.proverSizes S.atLink.proverSizes
/-- The term for an overloaded copy is 0 if a copy serves no more batches than the plans provide for, however many turns there are. -/
theorem overload_links {budget : LinkBudget} (few : budget.batches ≤ H.serves) (turns : ℕ) : overload 1 H.serves (min turns budget.batches) = 0 :=
  overload_zero _ ((min_le_right _ _).trans few)
end KL.System
