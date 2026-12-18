-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Algorithms
import Proofs.Earlier.ManyProofs

/-! An adaptive adversary of the page as a party of the implementation. A message with no counterpart in
the implementation is not sent, and gets a fixed reply. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Picked
open Statements
open VerifiableInference (AdaptiveParty DeterministicOracleAlgorithm)
variable {Message Reply Sent Seen : Type} (encode : Message → Option Sent) (decode : Message → Seen → Reply) (empty : Reply)

def party : AdaptiveAdversary Message Reply → AdaptiveParty Sent Seen
  | .stop => .stop
  | .query i next => .query i fun x => party (next x)
  | .sample n next => .sample n fun x => party (next x)
  | .send m next => match encode m with
    | none => party (next empty)
    | some s => .send s fun seen => party (next (decode m seen))

theorem party_bound (a : AdaptiveAdversary Message Reply) {n k k'} (b : a.Bound n k) (le : k ≤ k') :
    (party encode decode empty a).Bound n k' := by
  induction a generalizing n k k' with
  | stop => simp [party, AdaptiveParty.Bound]
  | query i next ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 b.1
    simp only [party, AdaptiveParty.Bound]
    exact fun x => ih x (b.2 x) le
  | sample m next ih =>
    simp only [party, AdaptiveParty.Bound]
    exact fun x => ih x (b x) le
  | send m next ih =>
    have := b.1
    simp only [party]
    split
    · exact ih _ (b.2 _) (by omega)
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.2 (this.trans_le le)
      simp only [AdaptiveParty.Bound]
      exact fun x => ih _ (b.2 _) (by omega)

theorem bind_le {α β γ : Type} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {s t}
    (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t) : (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact le a

theorem bind_pure_measure {α β : Type} (p : PMF α) (f : α → β) (s) :
    (p.bind fun a => PMF.pure (f a)).toOuterMeasure s = p.toOuterMeasure (f ⁻¹' s) := PMF.toOuterMeasure_map_apply f p s

theorem party_le (h : Hash) (replyTo : Message → DeterministicAlgorithm Reply) (answer : Sent → DeterministicOracleAlgorithm Seen)
    (bad : Message × Reply → Prop) (bad' : Sent × Seen → Prop)
    (unsent : ∀ m, encode m = none → (replyTo m).evaluate h = empty ∧ ¬ bad (m, empty))
    (sent : ∀ m s, encode m = some s → (replyTo m).evaluate h = decode m ((answer s).evaluate h) ∧
      (bad (m, (replyTo m).evaluate h) → bad' (s, (answer s).evaluate h)))
    (a : AdaptiveAdversary Message Reply) :
    ((a.run replyTo).run h).toOuterMeasure {run | ∃ x ∈ run, bad x} ≤
      (((party encode decode empty a).interact answer).run h).toOuterMeasure {run | ∃ x ∈ run, bad' x} := by
  induction a with
  | stop => simp [AdaptiveAdversary.run]
  | query i next ih => exact ih _
  | sample n next ih => exact bind_le _ ih
  | send m next ih =>
    simp only [AdaptiveAdversary.run, party, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized,
      PMF.pure_bind, RandomizedAlgorithm.run_pure, bind_pure_measure]
    cases e : encode m with
    | none =>
      obtain ⟨a, b⟩ := unsent m e
      rw [a]
      refine le_trans (MeasureTheory.measure_mono ?_) (ih empty)
      rintro run ⟨x, _ | ⟨_, mem⟩, k⟩
      exacts [absurd k b, ⟨x, mem, k⟩]
    | some s =>
      obtain ⟨a, b⟩ := sent m s e
      have step {α β : Type} (x : VerifiableInference.RandomizedOracleAlgorithm α) (f : α → VerifiableInference.RandomizedOracleAlgorithm β) :
        (x.bind f).run h = (x.run h).bind fun y => (f y).run h := Src.run_bind h x f
      simp only [AdaptiveParty.interact, step, Src.run_step, PMF.pure_bind, VerifiableInference.RandomizedOracleAlgorithm.run,
        bind_pure_measure, ← a]
      by_cases now : bad (m, (replyTo m).evaluate h)
      · refine (MeasureTheory.measure_mono (Set.subset_univ _)).trans (le_of_eq ?_)
        rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), (PMF.toOuterMeasure_apply_eq_one_iff _ _).2]
        exact fun run _ => ⟨_, .head _, b now⟩
      · refine le_trans (MeasureTheory.measure_mono ?_) ((ih _).trans (MeasureTheory.measure_mono ?_))
        · rintro run ⟨x, _ | ⟨_, mem⟩, k⟩
          exacts [absurd k now, ⟨x, mem, k⟩]
        · exact fun run ⟨x, mem, k⟩ => ⟨x, .tail _ mem, k⟩

end Proofs.Picked
