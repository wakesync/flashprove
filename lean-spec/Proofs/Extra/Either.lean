-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Without
import Proofs.Earlier.Indexers

/-! Serving and hiding, with the check of labels or without it. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions Proofs.Own
variable (ck : Bool)
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

open Honest Proofs.Keys in
theorem indexers_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) :
    DB (pp.translated.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index (2 ^ 54) Any := by
  obtain ⟨V, is, -⟩ := reads pp
  refine index_few (by cases ck; exacts [trivial, labelsPass_few pp]) ?_ ?_ <;> rw [SeparatedParameters.translated, is.tools]
  exacts [string_short V, light_with V _]

theorem services_either [KL.Final.Intake] (pp : Service') : pp.chosen.links ≤ 2 ^ 15 ∧ ∃ S, ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ N,
    HidesAfter (pp.translated.openService pp.onTensors (if ck then pp.separatorsPass else pure true) y.1 pp.chosen own) S 1 (pp.translated.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index N fun n m k => handBound pp.chosen.links n m (min k N) := by
  obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
  refine ⟨(renews chose.is pp.proverPasses pp.covered.1.1 pp.covered.1.2).2.1.1, ?_⟩
  rw [show pp.translated = _ from chose.interpret _]
  exact interp_hides chose.is pp.proverPasses _ pp.covered.1 meant _

/-- The two errors of the page, for any provers that hide as the services do. -/
theorem either_rows [KL.Final.Intake] {ι} (pp : ι → Service') {K X Pf : ι → Type} {Z : ∀ i, StatefulProver (pp i).iop.Keys (K i) (X i) (Pf i)} {S}
    (each : ∀ i N, HidesAfter (Z i) (S i) 1 ((pp i).indexer ck) N fun n m k => handBound (pp i).chosen.links n m (min k N)) :
    let Hides (turns : ℕ) (ε : ℝ≥0∞) := StatefulProver.ZeroKnowledge (fun i => (pp i).indexer ck) Z S (fun _ => turns) fun n _ => if n ≤ 2 ^ 64 then ε else 1
    (∀ t : StepCount, Hides t (renewalError t + 5 * t ^ 2 / 2 ^ 183)) ∧ ((∀ i, (pp i).chosen.links = 0) → Hides (2 ^ 15) (1 / 2 ^ 146)) := by
  intro Hides
  have all (links N ε) (le : ∀ i, (pp i).chosen.links ≤ links) (small : handBound links (2 ^ 64) (2 ^ 54) N + (1 : ℕ) / 2 ^ 250 ≤ ε) : Hides N ε := by
    refine picked 1 (ε := fun n m _ => handBound links n m N) (fun i => (indexers_few ck _).bound) (fun i => ?_) fun n m _ => ?_
    · exact fun n u k session keys Q a b => (each i N n u k session keys Q a b).mono (add_le_add (handBound_mono (le i) le_rfl le_rfl (min_le_right ..)) le_rfl)
    · split; swap; · exact .inl le_rfl
      exact .inr ((add_le_add (handBound_mono le_rfl (by omega) (by omega) le_rfl) le_rfl).trans small)
  exact ⟨fun t => all _ _ _ (fun i => (services_after _).1) (handBound_links t), fun none => all 0 _ _ (fun i => (none i).le) handBound_copy⟩

open Proofs.Core.Serve in
theorem serves_either [KL.Final.Intake] (pp : Service') : ∀ secrets, ∀ x ∈ pp.translated.provers pp.proverDescription secrets, ∀ hash, ∀ keys ∈ (pp.indexer ck).evaluate hash,
    ∀ n k (session : (pp.translated.openService pp.onTensors (if ck then pp.separatorsPass else pure true) x.1 pp.chosen secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, pp.iop.ServesOpen session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view := by
  obtain ⟨V, chosen, tells⟩ := reads pp.toSeparatedParameters
  obtain ⟨-, -, ⟨n, usable, links⟩, -⟩ := Proofs.Front.plans_give chosen.is pp.proverPasses
  have allows := Proofs.Front.renews chosen.is pp.proverPasses pp.covered.1.1 pp.covered.1.2
  suffices ∀ I, I = interp pp.description V pp.separators → ∀ secrets, ∀ x ∈ I.provers pp.proverDescription secrets, x.1.DrawWithoutQueries ∧
      ∀ hash, ∀ keys ∈ (I.forSpec pp.onTensors (if ck then pp.separatorsPass else pure true)).index.evaluate hash, ∀ n k (session : (I.openService pp.onTensors (if ck then pp.separatorsPass else pure true) x.1 pp.chosen secrets).Session n k),
        ∀ view ∈ ((session.real keys).run hash).support, I.iop.ServesOpen session.secrets.1 hash keys.1 (fun p => (keys.2 p).2.2) view by
    have k := this _ (chosen.interpret pp.separators)
    exact fun s x m => (k s x m).2
  rintro _ rfl
  rintro secrets _ ⟨s, d, rfl⟩
  have linked : KL.Klv.honestLinks (V.contents 0).schedules (s.description 0) := by rw [d]; exact allows.1
  exact ⟨(Proofs.Front.blind s.tables s.description s.alone s.scoresToTry :), service_serves (I := interp pp.description V pp.separators) (H := s.provers.labelled pp.separators)
    (fun p w g r => (tells.valid p w g r).1) (fun p => (KL.Final.Proof.checked (V.rooms.setup p.1).accepted).2.2.le) fun _ own => labelled_pass s pp.separators own linked⟩

end Proofs.Core.Hand
namespace Proofs.Core.Shared
set_option backward.isDefEq.respectTransparency false
set_option linter.ambiguousOpen false
open Statements
abbrev indexBy [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) :=
  allIndexers fun i => ((I i).forSpec (z.member i).onTensors (if ck then (z.member i).separatorsPass else pure true)).index
abbrev serviceBy [KL.Final.Intake] (z : SharedParameters flashProveChecker flashProveTranslator) (I : Fin (z.last + 1) → KeyedIOP ProverDescription) :=
  openJoint I (z.member · |>.onTensors) (fun i => (if ck then (z.member i).separatorsPass else pure true)) (z.member · |>.chosen)

variable [KL.Final.Intake] {z : SharedParameters flashProveChecker flashProveTranslator} {V : Fin (z.last + 1) → ParsedVerifierDescription} (k : Facts z V)

section
open Proofs.Prover Proofs.Sites Proofs.Framing Proofs.Joint Proofs.BlindSites Proofs.Core.At Proofs.Core.Hand
omit k in
variable (z) in
theorem indexers_few : (z.indexer ck).toRandomized.QueryBound (2 ^ 71) := by
  obtain ⟨V, k⟩ := facts z
  have : z.last + 1 ≤ 2 ^ 16 := by
    refine le_trans ?_ k.few
    simpa using Finset.card_nsmul_le_sum Finset.univ (fun i => (z.member i).chosen.links + 1) 1 fun _ _ => Nat.le_add_left ..
  exact Keys.bound_mono (all_few fun i => (Hand.indexers_few ck _).bound) (by omega)

omit k in
variable (z) in
def HidesBy (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop := ∃ S, ∀ secrets, ∀ J ∈ joint z (fun i => (I i).iop) secrets, ∀ t : StepCount,
  HidesAfter (serviceBy ck z I J secrets) S 3 (indexBy ck z I) t fun n m _ => capped (∑ i, ((z.member i).chosen.links + 1)) t (n + m)

include k in
set_option maxHeartbeats 2000000 in
theorem hides_by : HidesBy ck z (interps z V) := by
  obtain ⟨S, hide⟩ := sites_hide (publicOf z V) (labellings k) (fun i => (z.member i).description) (fun i => (z.member i).onTensors) fun i => (if ck then (z.member i).separatorsPass else pure true)
  refine ⟨S, fun secrets J m t n u j => ?_⟩
  obtain ⟨tables, alone, levels, rfl, held, -⟩ := joint_gives k m
  suffices main : ∀ (session : (serviceBy ck z (interps z V) (jointOf k tables alone fun _ => classesOf) secrets).Session n (min j t)) keys (Q : Trace), Q.length ≤ u →
      (∀ h, (indexBy ck z (interps z V)).evaluate (HashCore.ZK.ovr (Q.lookup ·) h) = some keys) → Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run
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
      (x := (z.member w.1).separators) (files := (z.member w.1).description) (test := (if ck then (z.member w.1).separatorsPass else pure true)) (H := (jointOf k tables alone fun _ => classesOf).provers w.1) (bound := (z.member w.1).chosen) (l := part w.1 earlier)
  refine ⟨?_, fine⟩
  obtain ⟨i, _ | ⟨p, shown⟩⟩ := w; · exact rfl
  refine ⟨(Front.admitted_iff (V i) _ _ p _).2 ?_, .inr rfl⟩
  exact (congrArg ((V i).iop.Admitted p) members_fst).mpr (fine p shown rfl).admitted


theorem shared_either (z : Shared') : ∃ S, ∀ secrets, ∀ J ∈ z.provers secrets, ∀ t : StepCount,
    HidesAfter (serviceBy ck z (z.member · |>.translated) J secrets) S 3 (z.indexer ck) t fun n m _ => capped (∑ i, ((z.member i).chosen.links + 1)) t (n + m) := by
  have each : HidesBy ck z fun i => (z.member i).translated := by
    obtain ⟨V, k⟩ := facts z
    rw [k.interpret]; exact hides_by ck k
  exact each.imp fun S k s J m => k s J ((Set.ext_iff.1 (provers_eq _) _).1 m)

theorem either_row {ι} (z : ι → Shared') {K X Pf : ι → Type} {Z : ∀ a, StatefulProver (∀ i, ((z a).member i).iop.Keys) (K a) (X a) (Pf a)} {S N} (t : StepCount)
    (few : ∀ a, ∑ i, (((z a).member i).chosen.links + 1) ≤ N)
    (each : ∀ a, HidesAfter (Z a) (S a) 3 ((z a).indexer ck) t fun n m _ => capped (∑ i, (((z a).member i).chosen.links + 1)) t (n + m)) :
    StatefulProver.ZeroKnowledge (z · |>.indexer ck) Z S (fun _ => t) fun n _ => if n ≤ 2 ^ 64 then 9 * (N + 1) * (t : ℕ) / 2 ^ 160 else 1 := by
  refine picked 3 (ε := fun n m _ => capped N t (n + m)) (fun a => indexers_few ck (z a))
    (fun a n u j session keys Q b c => (each a n u j session keys Q b c).mono (add_le_add ?_ le_rfl)) fun n m _ => ?_
  · dsimp only; unfold capped sharedBound; split; swap; · rfl
    gcongr; exact few a
  · split; swap; · exact .inl le_rfl
    exact .inr (by rw [capped, if_pos (by omega)]; exact sharedBound_le N t)

end
open Proofs.Serves Proofs.Prover Proofs.Front Proofs.Sites Proofs.Core.Serve Proofs.Framing
omit k in
variable (z) in
/-- The first part of the theorem, for any interpretations. -/
def ServesBy (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop := let P i := (I i).iop
  (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧ (joint z P {x | ∀ j, (x j).1 = weights j}).Nonempty) ∧
  ∀ secrets, ∀ J ∈ joint z P secrets, (∀ x ∈ secrets, ∀ i j, (I i).weights (x i).1 = (I j).weights (x j).1) ∧
    J.draw.QueryBound 0 ∧ (∀ i, (J.provers i).DrawWithoutQueries) ∧
    (∀ x ∈ secrets, ∀ i, ∃ y ∈ (I i).provers (z.member i).proverDescription {x i}, y.1 = J.provers i) ∧
    ∀ hash, ∀ keys ∈ (indexBy ck z I).evaluate hash, ∀ n k (session : (serviceBy ck z I J secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i, (view.key i).1 = (view.key 0).1 ∧
        (P i).ServesOpen (session.secrets.1 i) hash (keys i).1 (fun p => ((keys i).2 p).2.2)
          { key := view.key i, proofs := view.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none }

include k in
attribute [local irreducible] drawSalts in
theorem serves_by : ServesBy ck z (interps z V) := by
  refine ⟨fun i w => (extend k i w).imp fun weights e => ⟨e.1, exist k fun x m j => by rw [m j, m 0]; exact e.2 j⟩, fun secrets J m => ?_⟩
  obtain ⟨tables, alone, levels, rfl, held, named⟩ := joint_gives k m
  refine ⟨fun x m => one_model k (held x m), (draw_quiet (coOf k tables alone) :), fun i => (blind (tables i) (plans z V i) (alone i) (levels i) :), named, fun hash keys made n t session view mv => ?_⟩
  have := joint_serves (I := interps z V) (One := fun key => ∀ i, (key i).1 = (key 0).1) (all_each made) (fun i p w g r => ((k.tells i).valid p w g r).1)
    (fun i p => (KL.Final.Proof.checked ((V i).rooms.setup p.1).accepted).2.2.le)
    (fun x m shared a s b => ⟨same_commitment k (held x m) a b, fun i => ?_⟩) session view mv
  · exact fun i => ⟨this.1 i, this.2 i⟩
  obtain ⟨_, ⟨setup, d, rfl⟩, e⟩ := named x m i
  have pass := labelled_pass setup (z.member i).separators rfl (by rw [d]; exact (k.renews i).1)
  dsimp only at e
  rw [e] at pass
  exact ready_start pass.1 pass.2.1 pass.2.2 (fun _ md => withShared_mem (plan := ((coOf k tables alone).member i).offline) _ (fun g => mem_inOrder a (numbers z.last i g)) md) _ (b i)

omit k in
variable (z) in
theorem serves_either : ServesBy ck z fun i => (z.member i).translated := by
  obtain ⟨V, k⟩ := facts z
  rw [k.interpret]; exact serves_by ck k

end Proofs.Core.Shared
