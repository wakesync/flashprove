-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.PickedDescriptions
import Proofs.Judges.Reduce
import Proofs.Picked.Game

/-! The game for any verifier description in normal form, under any list of commitments to safeguards. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Picked
open Statements Proofs.Games

theorem prob_iUnion {α ι : Type} [Fintype ι] (a : RandomizedAlgorithm α) (s : ι → Set α) : Prob a (⋃ i, s i) ≤ ∑ i, Prob a (s i) := by
  have m (E) : Measurable fun h => (a.run h).toOuterMeasure E := by
    simpa only [RandomizedAlgorithm.run_toSrc, VerifiableInference.eventProbability] using FlashProve.Proof.measurable_run E a.toSrc
  unfold Prob
  rw [← MeasureTheory.lintegral_finsetSum _ fun _ _ => m _]
  exact MeasureTheory.lintegral_mono fun h => MeasureTheory.measure_iUnion_fintype_le _ _

variable {Files A : Type} (test : Files → DeterministicAlgorithm Bool) (P : Files → HolographicProtocol)
  (E : ∀ F, Commitment → Trace → Option (P F).Weights) (E' : ∀ F, Commitment → Trace → Option (P F).Safeguard)

abbrev Offer : Type := Σ F, Submission × (P F).Proof × SlotRequest

/-- The two checks under the commitment that the proof names. -/
def replyAt (h : Hash) (C : Commitment) (m : Offer P) : List (List Token) × Bool :=
  bif (test m.1).evaluate h then (promptsAt (P m.1) h C m.2.1 m.2.2.1,
    decide (((P m.1).readOpenings (C, m.2.2.1.2.2.safeguardCommitment) m.2.2.1 [m.2.2.2.opening] false).evaluate h m.2.2.2.slot = some m.2.2.2.bits)) else ([], false)

def RightReply (C : Commitment) (told : List Commitment) (Q : Trace) (m : Offer P) (reply : List (List Token) × Bool) : Prop :=
  ∀ x ∈ reply.1, ∃ w ∈ E m.1 C Q, (P m.1).ValidOutput w x m.2.1.output ∧ (m.2.2.1.2.2.safeguardCommitment ∈ told →
    ∃ g ∈ E' m.1 m.2.2.1.2.2.safeguardCommitment Q, reply.2 → m.2.2.2.slot = slotNumber m.2.2.1.2.2.slotString → m.2.2.2.bits = (P m.1).bits m.2.2.1.1 w g x m.2.1.output)

def SoundUnderLists (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop := ∀ (A : Type) (told : A → List Commitment) l, (∀ a, (told a).length ≤ l) →
  RareMany (fun h (c : Commitment × A) => replyAt test P h c.1) (fun h c Q m => ¬ RightReply P E E' c.1 (told c.2) Q m (replyAt test P h c.1 m)) (ε l)

theorem bothAt_named (P : HolographicProtocol) (h C r) (π : P.Proof) (b) : (P.bothChecks C π.2.2.safeguardCommitment r π b).evaluate h =
    (promptsAt P h C r π, decide ((P.readOpenings (C, π.2.2.safeguardCommitment) π [b.opening] false).evaluate h b.slot = some b.bits)) :=
  (bothChecks_eq ..).trans (Prod.ext (if_pos rfl) rfl)

/-- A game that is lost at one message. -/
theorem hard_of_rare {G : Game} {reply bad ε} (rare : RareMany reply bad ε) (same : ∀ h c m, (G.replyTo c m).evaluate h = reply h c m)
    (wins : ∀ h c Q (l : List G.Message), G.Wins c Q (l.map fun m => (m, reply h c m)) → ∃ m ∈ l, bad h c Q m) : G.Hard ε := by
  intro n n' k S c a x y
  refine le_trans ?_ (rare n n' k S c x a y)
  simp only [prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, same, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  exact MeasureTheory.lintegral_mono fun h => outer_bind_le _ fun x => outer_bind_le _ fun l => by
    simp only [PMF.toOuterMeasure_pure_apply]
    split
    · next won => exact (if_pos (wins _ _ _ _ won)).ge
    · exact zero_le

variable {test P E E'}
theorem SoundUnderLists.any {ε} (s : SoundUnderLists test P E E' ε) : SoundForAnyVerifierDescription test P E E' ε := fun l => by
  refine hard_of_rare (s (Fin l → Commitment) List.ofFn l fun _ => List.length_ofFn.le) ?_ ?_
  · rintro h ⟨C, C'⟩ ⟨F, r, π, b⟩
    refine (DeterministicAlgorithm.evaluate_bind ..).trans ?_
    unfold replyAt
    cases (test F).evaluate h; · rfl
    exact bothAt_named ..
  · rintro h ⟨C, C'⟩ Q l won
    refine by_contra fun no => won fun F r π b prompts passes mem x yes => ?_
    obtain ⟨m, i, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    have k := not_not.1 fun z => no ⟨_, i, z⟩
    rw [e] at k
    obtain ⟨w, a, v, rest⟩ := k x yes
    exact ⟨w, a, v, fun j z => z ▸ rest (List.mem_ofFn.2 ⟨j, z.symm⟩)⟩

end Proofs.Picked
