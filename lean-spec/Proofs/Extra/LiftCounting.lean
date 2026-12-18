-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Indexers
import Proofs.Extra.LaterTurns
import Proofs.Extra.LiftLater
import Proofs.Extra.SharpHides
import Proofs.Goals.ExtraLater

/-! Counting services show only their calls. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Later
open Statements Proofs.Front Proofs.Core Proofs.Core.At Proofs.Core.Hand Proofs.Core.Shared Proofs.Blind.Kernel

theorem counting_hides [KL.Final.Intake] {files data A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : checkProverDescription files data = some A) (x : DomainSeparators) {bound : ChosenProofBound} (covered : A.Covers bound)
    (meant : Says s par V) (test) : ∃ S, (calls (V.iopWith x)).Blind S ∧ ∀ own, ∀ y ∈ (interp files V x).provers data own, ∀ t N,
    HidesAfter ((interp files V x).boundEnforcingProver s.IsCorrectlyScored y.1 bound own t) S 1 ((interp files V x).forSpec s test).index N fun n m _ => lateBound bound.links n m t := by
  obtain ⟨S, blind, zk⟩ := calls_hide' (Keys := (V.iopWith x).Keys) is passes x covered (calls (V.iopWith x)) none
  refine ⟨S, blind, ?_⟩
  rintro own _ ⟨all, same, rfl⟩ t N
  let all' : ProverSetup V own := { all with scoresToTry := classesOf }
  have := all.faithful
  exact same% (zk all' same ((interp files V x).boundEnforcingProver s.IsCorrectlyScored (all'.provers.labelled x) bound own t) (·.1) (requestsOf ·.2) ((interp files V x).forSpec s test).index N t
    (fun z h keys made => acts (I := interp files V x) rfl (fun _ _ _ => fair_true meant) (keys_eq made)) fun z l y u a => fair_calls (I := interp files V x) rfl (fun _ _ _ => fair_true meant) a)

theorem late_errors_at [KL.Final.Intake] {ι : Type} (pp : ι → BatchProverParameters flashProveChecker flashProveTranslator) {K X Pf : ι → Type} {Z : ℕ → ∀ i, StatefulProver (pp i).iop.Keys (K i) (X i) (Pf i)} {S : ∀ i, StatefulSimulator _ _ _ _}
    (index : ∀ i, DeterministicAlgorithm (Option (pp i).iop.Keys)) (light : ∀ i, (index i).toRandomized.QueryBound (2 ^ 54))
    (each : ∀ i t N, HidesAfter (Z t i) (S i) 1 (index i) N fun n m _ => lateBound (pp i).chosen.links n m t) :
    let Hides (t : ℕ) (ε : ℝ≥0∞) := ∀ calls, StatefulProver.ZeroKnowledge index (Z t) S calls fun n _ => if n ≤ 2 ^ 64 then ε else 1
    (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧ ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  intro Hides
  have few i : (pp i).chosen.links ≤ 2 ^ 15 := let ⟨_, chose, _⟩ := reads (pp i).toSeparatedParameters; (renews chose.is (pp i).proverPasses (pp i).covered.1.1 (pp i).covered.1.2).2.1.1
  have all (links t ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : lateBound links (2 ^ 64) (2 ^ 54) t + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides t ε := fun calls => by
    refine picked 1 (ε := fun n m _ => lateBound links n m t) light (fun i n u k session keys Q a b => ?_) fun n m _ => ?_
    · exact (each i t _ n u k session keys Q a b).mono (add_le_add (lateBound_mono (le i) le_rfl le_rfl) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (lateBound_mono le_rfl (by omega) (by omega)) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ few (lateBound_links t), fun none => all 0 _ _ (fun i => (none i).le) lateBound_copy⟩

theorem _root_.Proved.boundEnforcingProversHide [KL.Final.Intake] : delta% Statements.Goal.boundEnforcingProversHide := by
  let checked := false
  have each (pp : BatchProverParameters flashProveChecker flashProveTranslator) : ∃ S, (calls pp.translated.iop).Blind S ∧ ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ t N,
      HidesAfter (pp.translated.boundEnforcingProver pp.onTensors.IsCorrectlyScored y.1 pp.chosen own t) S 1 (pp.translated.forSpec pp.onTensors (if checked then pp.separatorsPass else pure true)).index N fun n m _ => lateBound pp.chosen.links n m t := by
    obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    rw [show pp.translated = _ from chose.interpret _]
    exact counting_hides chose.is pp.proverPasses _ pp.covered.1 meant _
  choose S blind each using each
  exact ⟨S, fun pp _ _ _ _ => blind pp _ _ _ rfl rfl rfl, fun ι pp secrets x specified => late_errors_at pp (Z := fun t i => (pp i).translated.boundEnforcingProver (pp i).onTensors.IsCorrectlyScored (x i).1 (pp i).chosen (secrets i) t) _ (fun i => (either_few (pp i).toSeparatedParameters checked).bound) fun i => each (pp i) _ _ (specified i)⟩

end Proofs.Later
