-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Games.RareMany

/-! A reduction between games of many proofs that may use the commitments, and may answer a message itself. -/

noncomputable section
namespace Proofs.Judges
open Statements Proofs.Games
variable {α β C M M' R R' : Type}

def relay (f : M → R ⊕ M' × (R' → R)) : AdaptiveAdversary M R → AdaptiveAdversary M' R'
  | .stop => .stop
  | .query i k => .query i fun x => relay f (k x)
  | .sample n k => .sample n fun x => relay f (k x)
  | .send m k => (f m).elim (fun r => relay f (k r)) fun s => .send s.1 fun r => relay f (k (s.2 r))

theorem relay_bound (f : M → R ⊕ M' × (R' → R)) (a : AdaptiveAdversary M R) {n k k'} (b : a.Bound n k) (le : k ≤ k') : (relay f a).Bound n k' := by
  induction a generalizing n k k' with
  | stop => trivial
  | query i next ih => exact ⟨b.1, fun x => ih x (b.2 x) le⟩
  | sample m next ih => exact fun x => ih x (b x) le
  | send m next ih =>
    have := b.1
    rw [relay]; cases f m
    exacts [ih _ (b.2 _) (by omega), ⟨by omega, fun _ => ih _ (b.2 _) (by omega)⟩]

theorem log_map (f : α → β) (a : RandomizedAlgorithm α) : (f <$> a).withTrace = Prod.map f id <$> a.withTrace := by
  induction a with
  | done => rfl
  | query i next ih =>
    refine congrArg (RandomizedAlgorithm.query i) (funext fun x => ?_)
    change (f <$> next x).withTrace >>= _ = Prod.map f id <$> ((next x).withTrace >>= _)
    rw [ih]; simp
  | sample n next ih => exact congrArg (RandomizedAlgorithm.sample n) (funext ih)

theorem reduce {reply : Hash → C → M → R} {reply' : Hash → C → M' → R'} {bad bad' ε} (rare : RareMany reply' bad' ε)
    (each : ∀ c m, (∃ r, ∀ h, reply h c m = r ∧ ∀ log, ¬(bad : Hash → C → Trace → M → Prop) h c log m) ∨
      ∃ (m' : M') (g : R' → R), ∀ h, reply h c m = g (reply' h c m') ∧ ∀ log, bad h c log m → bad' h c log m') : RareMany reply bad ε := by
  have this (c m) : ∃ s : R ⊕ M' × (R' → R), ∀ h, s.elim (fun r => reply h c m = r ∧ ∀ log, ¬bad h c log m)
      fun s => reply h c m = s.2 (reply' h c s.1) ∧ ∀ log, bad h c log m → bad' h c log s.1 := by
    obtain ⟨r, k⟩ | ⟨m', g, k⟩ := each c m; exacts [⟨.inl r, k⟩, ⟨.inr (m', g), k⟩]
  choose f spec using this
  intro n n' k State committer few adversary bound
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (rare n n' k (C × State) ((fun x => (x.1, x)) <$> committer) ((queryBound_map ..).2 few)
    (fun s => relay (f s.1) (adversary s.2)) fun s => relay_bound _ _ (bound s.2) le_rfl)
  dsimp only; rw [log_map, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine outer_bind_le _ fun ⟨⟨c, s⟩, log⟩ => ?_
  have e {α : Type} (p : PMF α) (q : α → Prop) : (p.bind fun a => PMF.pure (q a)).toOuterMeasure {q | q} = p.toOuterMeasure {a | q a} :=
    PMF.toOuterMeasure_map_apply q p _
  dsimp only [Function.comp, Prod.map, id]; rw [e, e]
  induction adversary s with
  | stop => simp [relay, play]
  | query i next ih => exact ih _
  | sample m next ih => exact outer_bind_le _ ih
  | send m next ih =>
    have k := spec c m h
    rw [relay]; revert k; obtain r | ⟨m', g⟩ := f c m <;> rintro ⟨a, b⟩
    · simpa [play, a, b log] using ih r
    simp only [Sum.elim_inr, play, PMF.toOuterMeasure_map_apply, Set.preimage_setOf_eq, List.exists_mem_cons_iff]
    by_cases y : bad' h c log m'
    · rw [((play ..).toOuterMeasure_apply_eq_one_iff {a : List M' | bad' h c log m' ∨ _}).2 fun _ _ => .inl y]
      exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _)).le
    · simp only [y, mt (b log) y, false_or]; rw [a]; exact ih _

end Proofs.Judges
