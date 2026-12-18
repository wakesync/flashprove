-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.HandHides
import Proofs.Core.SharedLabels
import Proofs.Core.SharedNear
import Proofs.Core.SharedServe
import Proofs.Goals.SharedBatches

open scoped Proofs.Conditions

/-! Co-committed services hide together. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
noncomputable section
open scoped Classical ENNReal Proofs.Own
namespace Proofs.Core.Shared
open Statements Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint Proofs.BlindSites Proofs.Core.At Proofs.Core.Hand

def sharedBound (N t : ℕ) : ℝ≥0∞ := N * (9 * t) / 2 ^ 160 + 5 * t / 2 ^ 160

theorem opened_le {n k : ℕ} (t : StepCount) (few : n + k ≤ 2 ^ 72) (le : k ≤ t) :
    opened n k ≤ 5 * t / 2 ^ 160 := by
  unfold opened
  have := t.2.2
  calc _ ≤ ((5 * 2 ^ 70 : ℕ) * ((t * 2 ^ 25 : ℕ) * (1 / 256 ^ 32)) : ℝ≥0∞) := by gcongr <;> omega
    _ ≤ _ := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
      have b : (0 : ℝ) ≤ (t : ℕ) := Nat.cast_nonneg _
      push_cast; linarith

theorem sharedBound_le (N : ℕ) (t : StepCount) : sharedBound N t + (3 : ℕ) / 2 ^ 250 ≤ 9 * (N + 1) * (t : ℕ) / 2 ^ 160 := by
  rw [sharedBound, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have b : (1 : ℝ) ≤ (t : ℕ) := by exact_mod_cast le_trans (by norm_num) t.2.1
  push_cast; linarith

section
variable (K : PublicCoServices) (x : K.Labellings) (files : Fin K.count → VerifierDescription) (spec : Fin K.count → SpecOnTensors) (test : Fin K.count → DeterministicAlgorithm Bool)

abbrev under (i : Fin K.count) : KeyedIOP ProverDescription := interp (files i) (K.verifierDescription i) (x.own i)

/-- The joint service hides, if it is the service of these sites. -/
def Hidden (r : Rest K) (S : StatefulSimulator (∀ i, ((under K x files i).forSpec (spec i) (test i)).Keys) (Fin K.count → Commitment × ProofStrings) (Σ i, OpenTurn (under K x files i).iop) OpenAnswer) : Prop := ∀ (y : r.sites.Secrets) (c) (J : JointProvers fun i => (under K x files i).iop) (own) (m : y.own ∈ own), (∀ i, (J.provers i).scoresToTry = classesOf) →
  J.service K.bound y.own = innerWith (J := r.sites) x y c → (fun m : (jointInterface fun i => (under K x files i).iop).Mode => (J.provers m.1).score (y.own m.1).1) = scores (c := c) y →
  (∀ b, r.sites.leak y b = (J.provers b.mode.1).renewingLeak (y.own _) ⟨b.mode.2, b.members⟩) →
  let Z := openJoint (under K x files) spec test K.bound J own
  (∀ earlier w u, Z.Admits ⟨y.own, m⟩ earlier w u → (r.sites.limits y 0).admits ((jointly _).mode w) (((jointly _).batch w u).members.map (·.1)) ∧ ∀ p shown, w.2 = some (p, shown) → Fair (P := (under K x files w.1).iop) (y.own w.1) p shown u) →
  ∀ (t : StepCount) n k (session : Z.Session n k) keys (Q : Trace), session.secrets = ⟨y.own, m⟩ → n + k + Q.length ≤ 2 ^ 72 → k ≤ t →
    (∀ h i, ((under K x files i).forSpec (spec i) (test i)).index.evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some (keys i)) →
    Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run (sharedBound r.sites.copies t + (3 : ℕ) * stuckAt (Q.lookup ·))

attribute [local irreducible] Stand.Backs Under in
set_option maxHeartbeats 2000000 in
theorem sites_hide : ∃ S, ∀ r : Rest K, r.sites.Fit → K.HasQuietSecrets → Hidden K x files spec test r S := by
  refine from_any ⟨⟨Unit, fun _ => pure (fun _ => (default, .empty), ()), fun _ _ => none, fun _ _ => pure ((.empty, [], []), ())⟩⟩ fun places r₀ blank fit₀ quiet₀ => ?_
  let v := framesOf (J := r₀.sites) x
  let I := under K x files
  let D : Stand (jointInterface fun i => (I i).iop).Mode (jointInterface fun i => (I i).iop).Published fun m => m.2.map (I m.1).iop.maxBatchSize := byKernel% (stand places blank v fit₀)
  refine ⟨(jointly I).simulator _ D, fun r fit y c J own m classes same score leak fair t n k session keys Q e few le made => ?_⟩
  have near : D.Backs (innerWith (J := r.sites) x y c) (scores (c := c) y) (r.sites.limits y 0).admits (r.sites.leak y) (Q.lookup ·) t (n + k) (r.sites.copies * (9 * t) / 2 ^ 160 + (2 + 1) * stuckAt (Q.lookup ·)) :=
    byKernel% (sites_backed places v fit₀ c quiet₀ y t Q (q := n + k) few)
  rw [← same, ← score] at near
  have z := Front.hides (Z := openJoint I spec test K.bound J own) (jointly I) D near session keys le le_rfl
    (fun f => by rw [e]; exact jointly_acts m classes (made f) fun l w u a => (fair l w u a).2) fun l w u a => by
      rw [e] at a
      exact ⟨(fair l w u a).1, _, J.provers w.1, y.own w.1, w.2, classes _, rfl, rfl, Option.map_map .., leak _, (fair l w u a).2⟩
  refine z.mono ?_
  rw [sharedBound, add_right_comm]
  exact add_le_add (add_le_add le_rfl (opened_le t (by omega) le)) (by norm_num)
end

variable [KL.Final.Intake] {z : SharedParameters flashProveChecker flashProveTranslator} {V : Fin (z.last + 1) → ParsedVerifierDescription} (k : Facts z V)

theorem inner_total {J : CoServices} (x : J.Labellings) (y : J.Secrets) (c) : innerWith x y c = innerWith (J := Own.totalSites J) x (Own.liftSites y) c :=
  congrArg₂ (fun (Z : ∀ i, Own.Parts ((J.member i).verifierDescription.iopWith (x.own i)).interface.withRenewals Own.Kept) (A : Fin J.count → Own.Starts) =>
      Service.together (P := fun i => (J.member i).verifierDescription.iopWith (x.own i)) (fun i => Own.ofParts (Z i)) do
        let shared ← J.draw
        inOrder fun i => A i (withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i)))
    (funext fun i => ((Own.site_framed y c i _).renewing (J.member i).bound).symm) (funext fun i => (Own.site_framed y c i _).startWith.symm)

theorem joint_admits {n} {I : Fin n → KeyedIOP ProverDescription} {spec test bound J own x earlier w u y} (a : (openJoint I spec test bound J own).Admits x earlier w u) (e : w.2 = y) :
    ((I w.1).openService (spec w.1) (test w.1) (J.provers w.1) (bound w.1) .univ).Admits ⟨x.1 w.1, trivial⟩ (part w.1 earlier) y u := e ▸ a

def capped (N t q : ℕ) : ℝ≥0∞ := if q ≤ 2 ^ 64 + 2 ^ 71 then sharedBound N t else 1

omit k in
variable (z) in
def Hides (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop := ∃ S, ∀ secrets, ∀ J ∈ joint z (fun i => (I i).iop) secrets, ∀ t : StepCount,
  HidesAfter (batchProverOf z I J secrets) S 3 (indexOf z I) t fun n m _ => capped (∑ i, ((z.member i).chosen.links + 1)) t (n + m)

include k in
set_option maxHeartbeats 2000000 in
theorem hides_at : Hides z (interps z V) := by
  obtain ⟨S, hide⟩ := sites_hide (publicOf z V) (labellings k) (fun i => (z.member i).description) (fun i => (z.member i).onTensors) fun i => (pure true)
  refine ⟨S, fun secrets J m t n u j => ?_⟩
  obtain ⟨tables, alone, levels, rfl, held, -⟩ := joint_gives k m
  suffices main : ∀ (session : (batchProverOf z (interps z V) (jointOf k tables alone fun _ => classesOf) secrets).Session n (min j t)) keys (Q : Trace), Q.length ≤ u →
      (∀ h, (indexOf z (interps z V)).evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some keys) → Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run
        (capped (∑ i, ((z.member i).chosen.links + 1)) t (n + u) + (3 : ℕ) * stuckAt (Q.lookup ·)) from byKernel% main
  intro session keys Q short made
  unfold capped; split; swap; · exact Under.one le_self_add
  let J := coOf k tables alone
  let y := secretsOf k tables alone (held _ session.secrets.2) fun _ => classesOf
  have faithful i : (V i).Faithful := (J.member i).faithful
  have total : (Own.totalSites J).Total := ⟨fun c i => Own.filled_all (J.member i).proverDescription (J.tables · i) c⟩
  have := t.2.2
  refine hide (byKernel% (rest (Own.totalSites J))) (byKernel% (fit k tables alone)) (hasQuiet k tables alone y) (byKernel% (Own.liftSites y)) 0 (jointOf k tables alone fun _ => classesOf) secrets (byKernel% session.secrets.2)
    (fun _ => rfl) (byKernel% (inner_total (labellings k) y 0)) (byKernel% (Eq.refl (scores (c := 0) (Own.liftSites y)))) (fun b => byKernel% (Eq.refl ((Own.totalSites J).leak (Own.liftSites y) b)))
    (fun earlier w u a => ?_) t n _ (byKernel% session) keys Q (byKernel% (Eq.refl session.secrets)) (by omega) (min_le_right ..) fun h => all_each (made h)
  have fine p shown (e : w.2 = some (p, shown)) : Fair (P := (V w.1).iopWith (z.member w.1).separators) (session.secrets.1 w.1) p shown u := by
    exact fair_of (k.tells w.1) (own := .univ) (y := ⟨session.secrets.1 w.1, trivial⟩) (byKernel% (joint_admits a e))
      (x := (z.member w.1).separators) (files := (z.member w.1).description) (test := (pure true)) (H := (jointOf k tables alone fun _ => classesOf).provers w.1) (bound := (z.member w.1).chosen) (l := part w.1 earlier)
  refine ⟨?_, fine⟩
  obtain ⟨i, _ | ⟨p, shown⟩⟩ := w; · exact rfl
  refine ⟨(Front.admitted_iff (V i) _ _ p _).2 ?_, .inr rfl⟩
  exact (congrArg ((V i).iop.Admitted p) members_fst).mpr (fine p shown rfl).admitted

abbrev Shared' := SharedParameters flashProveChecker flashProveTranslator

theorem shared_after (z : Shared') : ∃ S, ∀ secrets, ∀ J ∈ z.provers secrets, ∀ t : StepCount,
    HidesAfter (z.openService J secrets) S 3 z.index t fun n m _ => capped (∑ i, ((z.member i).chosen.links + 1)) t (n + m) := by
  have each : Hides z fun i => (z.member i).translated := by
    obtain ⟨V, k⟩ := facts z
    rw [k.interpret]; exact hides_at k
  exact each.imp fun S k s J m => k s J ((Set.ext_iff.1 (provers_eq _) _).1 m)

theorem shared_row {ι} (z : ι → Shared') {K X Pf : ι → Type} {Z : ∀ a, StatefulProver (∀ i, ((z a).member i).iop.Keys) (K a) (X a) (Pf a)} {S N} (t : StepCount)
    (few : ∀ a, ∑ i, (((z a).member i).chosen.links + 1) ≤ N)
    (each : ∀ a, HidesAfter (Z a) (S a) 3 (z a).index t fun n m _ => capped (∑ i, (((z a).member i).chosen.links + 1)) t (n + m)) :
    StatefulProver.ZeroKnowledge (z · |>.index) Z S (fun _ => t) fun n _ => if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  refine picked 3 (ε := fun n m _ => capped N t (n + m)) (fun a => index_few (z a))
    (fun a n u j session keys Q b c => (each a n u j session keys Q b c).mono (add_le_add ?_ le_rfl)) fun n m _ => ?_
  · dsimp only; unfold capped sharedBound; split; swap; · rfl
    gcongr; exact few a
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [capped, if_pos (by omega)]; exact sharedBound_le N t)

end Proofs.Core.Shared
