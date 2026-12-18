-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Serve
import Proofs.Core.SharedSites

open scoped Proofs.Conditions Proofs.Own

/-! Co-committed services exist, have one model and one commitment, and serve their clients. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Core.Shared
open Statements Proofs.Serves Proofs.Prover Proofs.Front Proofs.Sites Proofs.Core.Serve Proofs.Framing

attribute [local irreducible] drawSalts withWorkFallback in
theorem start_map {P : HolographicProtocol} (H : HonestProvers P) (x f h) : (H.startBatchProver x f).run h =
    ((H.startWith x f).run h).map fun y => ((y.1, y.2.1), x, (y.2.2.2.ρ, y.2.2.2.salts), y.2.2.2.ρ', y.2.2.2.releases, y.2.2.2.published) := by
  simp only [HonestProvers.startBatchProver, HonestProvers.startWith, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind, PMF.pure_map]

attribute [local irreducible] drawSalts withWorkFallback Served HonestProvers.startBatchProver inOrder in
theorem joint_serves {n} {I : Fin n → KeyedIOP ProverDescription} {spec test bound} {J : JointProvers fun i => (I i).iop} {secrets} {hash} {keys : ∀ i, ((I i).forSpec (spec i) (test i)).Keys}
    (made : ∀ i, keys i ∈ ((I i).forSpec (spec i) (test i)).index.evaluate hash)
    (valid : ∀ i p w g r, (spec i).IsValid ((I i).weights w) ((I i).safeguard g) r ∧ (I i).iop.WellFormed (0 :: r.prompt) r.output → (I i).iop.Allows p (r.score :: r.prompt) ∧
      (I i).iop.ValidOutput w (r.score :: r.prompt) r.output ∧ r.bits = (I i).iop.bits p w g (r.score :: r.prompt) r.output) (slots : ∀ i p, (I i).iop.maxBatchSize p ≤ 2 ^ 32)
    {One : (Fin n → Commitment × ProofStrings) → Prop}
    (start : ∀ x ∈ secrets, ∀ shared ∈ (J.draw.run hash).support, ∀ s : ∀ i, _, (∀ i, s i ∈ (((J.provers i).startBatchProver (x i) (J.use shared i)).run hash).support) →
      One (fun i => (s i).1) ∧ ∀ i, Ready (J.provers i) (x i) hash (s i).1 (s i).2)
    {m k} (session : (openJoint I spec test bound J secrets).Session m k) : ∀ view ∈ ((session.real keys).run hash).support, One view.key ∧ ∀ i,
      (I i).iop.ServesOpen (session.secrets.1 i) hash (keys i).1 (fun p => ((keys i).2 p).2.2)
        { key := view.key i, proofs := view.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none } := by
  intro view mv
  obtain ⟨⟨_, one, inv⟩, each⟩ := real_keeps session (Inv := fun key s => One key ∧ ∀ i, Ready (J.provers i) (session.secrets.1 i) hash (key i) (s i))
    (Good := fun key x a => Served (I x.1).iop hash (keys x.1).1 (fun p => ((keys x.1).2 p).2.2) (key x.1) x.2 a) (fun s ms => by
      obtain ⟨shared, a, ms⟩ := mem_bind.1 ms
      obtain ⟨y, b, ms⟩ := mem_bind.1 ms
      obtain rfl := mem_pure.1 ms
      exact start _ session.secrets.2 shared a y (mem_inOrder b))
    (by
      rintro key earlier ⟨i, turn⟩ u s fair ⟨one, inv⟩ r mr
      obtain ⟨y, my, mr⟩ := mem_bind.1 mr
      obtain rfl := mem_pure.1 mr
      obtain ⟨a, b⟩ := ready_turn (made i) (valid i) (slots i) (secrets := .univ) (x := ⟨session.secrets.1 i, trivial⟩) fair (inv i) y my
      refine ⟨a, one, fun j => ?_⟩
      by_cases e : j = i
      · subst e; dsimp only; rw [Function.update_self]; exact b
      · dsimp only; rw [Function.update_of_ne e]; exact inv j) view mv
  refine ⟨one, fun i => serves (inv i).opens fun turn a m => ?_⟩
  obtain ⟨⟨⟨j, t⟩, b⟩, m, e⟩ := List.mem_filterMap.1 m
  dsimp only at e
  split at e
  · subst j; cases e; exact each _ _ m
  · cases e

set_option maxHeartbeats 1000000 in
theorem one_commitment {J : CoServices} [J.Total] (v : Frames J) (secrets : J.Secrets) (c h) {shared} (a : shared ∈ (J.draw.run h).support) {y : ∀ i, _}
    (b : ∀ i, y i ∈ ((startBy c v secrets shared i).run h).support) : ∃ C : Fin J.commitments → Commitment, ∀ i, (y i).1 = C (J.commitmentOf i false) := by
  let s := staffs secrets c
  obtain ⟨ν, mν, k⟩ := (starts s v secrets h).left a
  choose z mz begun using fun i => (k i).left (b i)
  obtain ⟨C, same⟩ := begins s v secrets (fun i => (v.own i).made h) (ruledHash h) ν mν z mz
  exact ⟨C, fun i => (begun i).commitment.trans (same i).1⟩

variable [KL.Final.Intake] {z : SharedParameters flashProveChecker flashProveTranslator} {V : Fin (z.last + 1) → ParsedVerifierDescription} (k : Facts z V)
include k

theorem one_model {x : ∀ i, (V i).iop.Secrets} {tables} (held : Held (z := z) tables x) (i j) : weightsOf (V i) (x i).1 = weightsOf (V j) (x j).1 :=
  congr (Proofs.Picked.of_reading (k.written i j)).2 ((held i).2.trans (held j).2.symm)

/-- Weights of one member extend to all. -/
theorem extend (i w) : ∃ weights : ∀ j, (V j).iop.Weights, weights i = w ∧ ∀ j, arrayOf (weights j).1 = arrayOf (weights 0).1 := by
  have weights j : Nonempty (V j).iop.Weights := (Proved.witnessesExist _ _ (k.passes j)).2.2.1 (k.unfixed j)
  choose setup described using fun j => (Proved.witnessesExist _ _ (k.passes j)).2.2.2 (weights j)
  let S := coOf k (fun j => (setup j).tables) fun j => (setup j).alone
  have one : Catalog.HasOneLabel ⟨z.last, V⟩ := by
    refine ⟨fun j => ⟨congrArg (·.1.2.2.2) (k.forms j 0), ?_⟩, .inr k.unfixed⟩
    dsimp only
    rw [k.written j 0, Set.pair_eq_singleton]; exact Set.injOn_singleton ..
  obtain ⟨s, e⟩ := (Proved.coServiceSecretsExist S weights (fun _ j s => show (setup j).tables.AreWitnesses (plans z V j) s from described j ▸ (setup j).areWitnesses s trivial) (fun _ => ⟨_, one, fun j _ => ⟨j, rfl⟩⟩)
    fun i j e => by obtain rfl := (numbers_eq (n := z.last) (i := i) (j := j) (g' := true) e).2 rfl; exact ⟨rfl, rfl, fun _ => .rfl⟩).1 i (w, (Proved.witnessesExist _ _ (k.passes i)).2.1.some)
  exact ⟨fun j => (s.own j).1, congrArg (·.1) e, fun j => congrFun (s.tied 0 j 0 false rfl) []⟩

/-- One choice of joint provers serves all secrets with one array of weights. -/
theorem exist {secrets : Set (∀ i, (interps z V i).iop.Secrets)} (tied : ∀ x ∈ secrets, ∀ i, arrayOf (x i).1.1 = arrayOf (x 0).1.1) :
    (joint z (fun i => (interps z V i).iop) secrets).Nonempty := by
  choose setup described using fun j => (Proved.witnessesExist _ _ (k.passes j)).2.2.2 ((Proved.witnessesExist _ _ (k.passes j)).2.2.1 (k.unfixed j))
  exact ⟨_, V, _, setup, fun i => ⟨k.chose i, congrFun (described i)⟩, fun x m => ⟨x, .rfl, fun i => ⟨trivial, tied x m i⟩⟩, .rfl⟩

set_option maxHeartbeats 1000000 in
theorem same_commitment {tables alone levels x} (held : Held (z := z) tables x) {h shared} (a : shared ∈ ((jointOf k tables alone levels).draw.run h).support) {s : ∀ i, _}
    (b : ∀ i, s i ∈ ((((jointOf k tables alone levels).provers i).startBatchProver (x i) ((jointOf k tables alone levels).use shared i)).run h).support) (i) : (s i).1.1 = (s 0).1.1 := by
  let y := secretsOf k tables alone held levels
  simp only [start_map] at b
  choose u mu e using fun i => (PMF.mem_support_map_iff ..).1 (b i)
  have total : (Own.totalSites (coOf k tables alone)).Total := ⟨fun c i => have := ((coOf k tables alone).member i).faithful; Own.filled_all ((coOf k tables alone).member i).proverDescription ((coOf k tables alone).tables · i) c⟩
  obtain ⟨C, same⟩ := @one_commitment (Own.totalSites (coOf k tables alone)) total (framesOf (labellings k)) (Own.liftSites y) 0 h shared a u fun i =>
    byKernel% ((congrArg (fun f => u i ∈ ((f ((jointOf k tables alone levels).use shared i)).run h).support) (Own.site_framed y 0 i (z.member i).separators).startWith).mpr (mu i))
  exact ((congrArg (·.1.1) (e i)).symm.trans (same i)).trans ((congrArg (·.1.1) (e 0)).symm.trans (same 0)).symm

omit k in
variable (z) in
/-- The first part of the theorem, for any interpretations. -/
def Serves (I : Fin (z.last + 1) → KeyedIOP ProverDescription) : Prop := let P i := (I i).iop
  (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧ (joint z P {x | ∀ j, (x j).1 = weights j}).Nonempty) ∧
  ∀ secrets, ∀ J ∈ joint z P secrets, (∀ x ∈ secrets, ∀ i j, (I i).weights (x i).1 = (I j).weights (x j).1) ∧
    J.draw.QueryBound 0 ∧ (∀ i, (J.provers i).DrawWithoutQueries) ∧
    (∀ x ∈ secrets, ∀ i, ∃ y ∈ (I i).provers (z.member i).proverDescription {x i}, y.1 = J.provers i) ∧
    ∀ hash, ∀ keys ∈ (indexOf z I).evaluate hash, ∀ n k (session : (batchProverOf z I J secrets).Session n k),
      ∀ view ∈ ((session.real keys).run hash).support, ∀ i, (view.key i).1 = (view.key 0).1 ∧
        (P i).ServesOpen (session.secrets.1 i) hash (keys i).1 (fun p => ((keys i).2 p).2.2)
          { key := view.key i, proofs := view.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none }

attribute [local irreducible] drawSalts in
theorem serves_at : Serves z (interps z V) := by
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
theorem serves_all : Serves z fun i => (z.member i).translated := by
  obtain ⟨V, k⟩ := facts z
  rw [k.interpret]; exact serves_at k

omit k in
theorem joint_mono {P} {s t : Set (∀ i, HolographicProtocol.Secrets (P i))} (sub : s ⊆ t) : joint z P t ⊆ joint z P s :=
  fun _ ⟨V, own, setup, a, b, c⟩ => ⟨V, own, setup, a, fun x m => b x (sub m), c⟩

omit k in
theorem shared_serves (z : SharedParameters flashProveChecker flashProveTranslator) : let P i := (z.member i).iop
    (∀ i w, ∃ weights : ∀ j, (P j).Weights, weights i = w ∧ (z.provers {x | ∀ j, (x j).1 = weights j}).Nonempty) ∧
    ∀ secrets, ∀ J ∈ z.provers secrets,
      (∀ x ∈ secrets, ∀ i j, (z.member i).translated.weights (x i).1 = (z.member j).translated.weights (x j).1) ∧
      J.draw.QueryBound 0 ∧ (∀ i, (J.provers i).DrawWithoutQueries) ∧
      ∀ hash, ∀ keys ∈ z.index.evaluate hash, ∀ n k (session : (z.openService J secrets).Session n k),
        ∀ view ∈ ((session.real keys).run hash).support, ∀ i, (view.key i).1 = (view.key 0).1 ∧
          (P i).ServesOpen (session.secrets.1 i) hash (keys i).1 (fun p => ((keys i).2 p).2.2)
            { key := view.key i, proofs := view.proofs.filterMap fun (⟨j, turn⟩, answer) => if h : j = i then some (h ▸ turn, answer) else none } :=
  have k := serves_all z
  ⟨fun i w => (k.1 i w).imp fun _ => .imp_right fun ⟨J, m⟩ => ⟨J, (Set.ext_iff.1 (provers_eq _) J).2 m⟩,
    fun s J m => have u := k.2 s J ((Set.ext_iff.1 (provers_eq s) J).1 m); ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.2⟩⟩

end Proofs.Core.Shared
