-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.FramedSites
import Proofs.Goals.FramedSites
import Proofs.Goals.SiteTheorems
import Proofs.Goals.Staggered
import Proofs.Joint.Bits
import Proofs.Own.Sites
import Proofs.Staggered.Sites
import Proofs.Tied.Late

open scoped Proofs.Conditions

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 400
noncomputable section
open scoped Classical ENNReal Proofs.Own
namespace Proofs.BlindSites
open Statements Proofs.Sites Proofs.Late Proofs.Framing Proofs.Bits
open Proofs.Witnesses (src)

/-- The simulator may start from any sites with this public part that meet the hypotheses. -/
theorem from_any {K} {Sim : Type 1} (some : Nonempty Sim) {Q : Rest K → Sim → Prop}
    (h : ∀ (_ : ∀ i, (K.verifierDescription i).rooms.Places) (r₀ : Rest K) (blank : r₀.sites.Secrets), r₀.sites.Fit → blank.Quiet →
      ∃ S, ∀ r : Rest K, r.sites.Fit → Q r S) :
    ∃ S, ∀ r : Rest K, r.sites.Fit → K.HasQuietSecrets → Q r S := by
  by_cases any : ∃ r : Rest K, r.sites.Fit ∧ ∃ standIn : r.sites.Secrets, standIn.Quiet
  · obtain ⟨r₀, fit, blank, quiet⟩ := any
    exact (h (fun i => (K.verifierDescription i).placementEquiv ((r₀.own i).alone default)) r₀ blank fit quiet).imp fun _ k r fit _ => k r fit
  · refine ⟨some.some, fun r fit ⟨J, y, same, quiet⟩ => (any ?_).elim⟩
    subst same
    exact ⟨rest (Own.totalSites J), fit, Own.liftSites y, quiet⟩

theorem sites_error {m n : ℕ} (few : m ≤ 2 ^ 16) (le : n ≤ (m + 1) * 2 ^ 42) (N : ℕ) (t : StepCount) (b : Bool) :
    (wideError N n t + 1 / 2 ^ 250 + 1 / 2 ^ 250 + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 : ℝ≥0∞) ≤ coServicesError m N t := by
  have a : ((N * N * n * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞) ≤ (m + 1) * N ^ 2 / 2 ^ 160 := by
    calc _ ≤ ((N * N * ((m + 1) * 2 ^ 42) * 2 ^ 54 : ℕ) * (1 / 2 ^ 256) : ℝ≥0∞) := by gcongr
      _ = (m + 1) * N ^ 2 * 2 ^ 96 / (2 ^ 160 * 2 ^ 96) := by push_cast; rw [mul_one_div]; congr 1 <;> ring
      _ = _ := ENNReal.mul_div_mul_right _ _ (by simp) (by simp)
  have b' : (n * (n * (1 / 2 ^ 256)) : ℝ≥0∞) ≤ 1 / 2 ^ 138 := by
    have : (n : ℝ≥0∞) ≤ 2 ^ 59 := by exact_mod_cast (by omega : n ≤ 2 ^ 59)
    calc _ ≤ (2 ^ 59 * (2 ^ 59 * (1 / 2 ^ 256)) : ℝ≥0∞) := by gcongr
      _ = 1 * 2 ^ 118 / (2 ^ 138 * 2 ^ 118) := by rw [← mul_assoc, mul_one_div]; congr 1 <;> ring
      _ = _ := ENNReal.mul_div_mul_right _ _ (by simp) (by simp)
  rw [coServicesError, ENNReal.add_div, wideError]
  grw [a, b']
  suffices (N * (9 * t) / 2 ^ 160 + (1 / 2 ^ 249 + 1 / 2 ^ 138) + 1 / 2 ^ 250 + 1 / 2 ^ 250 + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 : ℝ≥0∞) ≤ 9 * (N + 1) * t / 2 ^ 160 by
    grw [← this]; exact le_of_eq (by ring)
  errors t

variable (K : PublicCoServices)

/-- The error below, with room for late corruptions and bits. -/
abbrev Room (J : CoServices) (t : StepCount) (ε : ℝ≥0∞) : Prop :=
  ∀ b : Bool, ε + (if b then (t.1 : ENNReal) / 2 ^ 162 else 0) + 1 / 2 ^ 192 + (t.1 : ENNReal) / 2 ^ 166 ≤ coServicesError J.count J.copies t

theorem sites_blind : ∃ S : ServiceSimulator (jointInterface fun i => (K.verifierDescription i).iop) _ _, ∀ r : Rest K, r.sites.Fit → K.HasQuietSecrets → UsualBits S ∧
    ∀ t : StepCount, ∃ ε, Room r.sites t ε ∧ ∀ secrets c, ZeroKnowledgeBy S (inner r.sites secrets c) (r.sites.leak secrets) (r.sites.limits secrets t) ε := by
  refine from_any ((some_simulator (I := jointInterface fun i => (K.verifierDescription i).iop) (fun _ => (default, ProofStrings.empty)) none none).map (·.1)) fun places r₀ blank fit₀ quiet₀ =>
    ⟨simulator places blank, fun r fit => ⟨usual places fit₀, fun t => ⟨_, sites_error (n := K.count * 2 ^ 42) (count_le fit) (by show _ ≤ (K.count + 1) * _; omega) _ t, fun secrets c => ?_⟩⟩⟩
  exact byKernel% (Keys.hides_mono (inner_cross places c fit₀ quiet₀ secrets t) (le_self_add (b := 1 / 2 ^ 250)))

theorem framed_blind (first : RandomizedAlgorithm K.Labellings) : ∃ S : ServiceSimulator ((jointInterface fun i => (K.verifierDescription i).iop).also K.Labellings) _ _,
    ∀ r : Rest K, r.sites.Fit → K.HasQuietSecrets → UsualBits S ∧ (first.QueryBound (2 ^ 32) → ∀ t : StepCount, ∃ ε, Room r.sites t ε ∧ ∀ secrets keys,
    ZeroKnowledgeBy S (Service.after first keys (r.sites.serviceWith secrets)) (r.sites.leak secrets) (r.sites.limits secrets t) (ε + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0)) := by
  refine from_any ((some_simulator (I := (jointInterface fun i => (K.verifierDescription i).iop).also K.Labellings)
    (fun _ => (default, ProofStrings.empty), ⟨fun _ => ⟨[], [], [], [], fun _ => [], fun _ => [], fun _ => [], none⟩, fun _ _ g _ => by cases g <;> rfl⟩) none none).map (·.1)) fun places r₀ blank fit₀ quiet₀ =>
    ⟨simulatorAfter places blank first, fun r fit => ⟨after_usual places fit₀, fun short t =>
      ⟨_, sites_error (n := 2 ^ 32 + K.count * 2 ^ 42) (count_le fit) (by show _ ≤ (K.count + 1) * _; omega) _ t, fun secrets keys => ?_⟩⟩⟩
  have z := undrawn (after_keys_at (S := fun _ => simulatorAfter (r₀ := r₀) places blank first) (Z := fun x => innerWith (J := r.sites) x secrets) (leak := r.sites.leak secrets)
    (limits := r.sites.limits secrets t) (e := wideError r.sites.copies (2 ^ 32 + K.count * 2 ^ 42) t + 1 / 2 ^ 250 + 1 / 2 ^ 250) (price_sites t (a := 2 ^ 32 + 2 ^ 70) (b := 5 * 2 ^ 53)) short
    (fun x c => asksAt_of (inner_asks_with x secrets fit c)) (fun c => byKernel% (after_cross places c fit₀ quiet₀ secrets short t)) rfl rfl keys)
  exact byKernel% z

theorem serve_below (J : CoServices) (y keys t asks) : HoldsInEveryRun (J.service y keys) { J.limits y t with asks } (J.ServesBelow y) := by
  rw [Own.sites_service, Own.sites_limits]
  exact Keys.keys_holds (inner_serves (Own.totalSites J) t asks (Own.liftSites y)) keys

/-- Where an ask gets the openings of all slots. -/
theorem hide_below : ∃ S : ∀ K : PublicCoServices, ServiceSimulator (jointInterface fun i => (K.verifierDescription i).iop) _ _, ∀ J : CoServices, J.Fit → J.publicPart.HasQuietSecrets →
    UsualBits (S J.publicPart) ∧ ∀ t : StepCount, ∃ ε, Room J t ε ∧ ∀ y,
      (∀ keys, ZeroKnowledgeBy (S J.publicPart) (J.service y keys) (J.leak y) (J.limits y t) (ε + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0)) ∧
      ∀ keys, ZeroKnowledgeBy (Staggered.simulator (S J.publicPart)) (Service.drawn keys fun c => Service.staggered (J.each y c) J.draw (J.start y c))
        (Staggered.leakOf (J.leak y) ([], [])) (Staggered.limitsOf (J.limits y t)) (ε + if keys.isSome then (t.1 : ENNReal) / 2 ^ 162 else 0) := by
  choose S blind using sites_blind
  refine ⟨S, fun J fit quiet => ?_⟩
  obtain ⟨u, k⟩ := blind J.publicPart (rest (Own.totalSites J)) fit quiet
  refine ⟨u, fun t => (k t).imp fun ε k => ⟨k.1, fun y => ?_⟩⟩
  rw [funext (Own.sites_service y), funext (Own.sites_staggered y), Own.sites_limits]
  let J' := Own.totalSites J; let y' := Own.liftSites y
  have z c : ZeroKnowledgeBy (I := jointInterface J'.iop) (S J.publicPart) (inner J' y' c) (J'.leak y') (J'.limits y' t) ε := byKernel% (k.2 y' c)
  exact ⟨fun keys => byKernel% (undrawn (Keys.keys_hides (S := fun _ => S J.publicPart) z (inner_asks (J := J') fit y') (price_sites t (a := 2 ^ 70) (b := 5 * 2 ^ 53) (r := 32 * (t + 64)) :) rfl rfl keys)),
    fun keys => byKernel% (undrawn (Staggered.hidden J' (S := fun _ => S J.publicPart) (t := t) (e := ε) y' (fun c => byKernel% (z c)) keys))⟩

theorem hide_atOnce : ∃ S : ∀ K : PublicCoServices, ServiceSimulator (jointInterface fun i => (K.verifierDescription i).iop) _ _, ∀ J : CoServices, J.Fit → J.publicPart.HasQuietSecrets →
    ∀ y keys (t : StepCount), ZeroKnowledgeBy (S J.publicPart) (J.service y keys) (J.leak y) (J.limits y t) (coServicesError J.count J.copies t) :=
  hide_below.imp fun _ k J fit quiet y keys t => let ⟨_, room, z⟩ := (k J fit quiet).2 t
    Keys.hides_mono ((z y).1 keys) ((le_self_add.trans le_self_add).trans (room _))

theorem seated_each (J : CoServices) (y c i) : Seated (J.each y c i) (fun m => (J.limits y 0).admits ⟨i, m⟩) (AtSlot (J.iop i)) :=
  seated_renewing (Serves.scored _ _) fun m => few_of_splits (sites_split J y) ⟨i, m⟩

end Proofs.BlindSites
