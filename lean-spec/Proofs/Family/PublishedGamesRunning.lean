-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Family.PublishedBatches
import Proofs.Family.PublishedGamesBridge
import Proofs.Stated.PublishedGamesRunning

/-! The theorems on provers with a state, for errors of separate query bounds. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Games2
open Statements Proofs.Family Proofs.Core.At Proofs.Extra.Lift MeasureTheory
variable {Keys K X Pf C V : Type} {index : DeterministicAlgorithm (Option Keys)} {Z : StatefulProver Keys K X Pf} {S : StatefulSimulator Keys K X Pf} {N : ℕ} {ζ : ℕ → ℕ → ℕ → ℝ≥0∞}

abbrev picked {t} (index : DeterministicAlgorithm (Option Keys)) (a : Keys → Bounded t C) (view : C → Keys → RandomizedAlgorithm V) : RandomizedAlgorithm (Option (Keys × C × V)) :=
  afterIndexer index a >>= fun y => y.elim (pure none) fun x => view x.2 x.1 >>= fun v => pure (some (x.1, x.2, v))
theorem simulated_eq {t k} (s : Z.Session t k) (keys) : s.simulated S keys = ideal S s keys := by
  unfold StatefulProver.Session.simulated ideal
  refine bind_congr fun x => congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _) (funext₂ fun s q => ?_)
  cases S.programmed s q <;> rfl
theorem zk_eq' : Z.IsZeroKnowledge index S N ζ ↔ ∀ t t' k (a : Keys → Bounded t (Z.Session t' (min k N))),
    statisticalDistance (Prob (picked index a (·.real))) (Prob (picked index a (ideal S))) ≤ ζ t t' k := by
  refine forall₄_congr fun n n' k a => iff_of_eq (congrArg₂ (fun a b => statisticalDistance (Prob a) (Prob b) ≤ _) ?_ ?_) <;>
    refine bind_congr fun | none => rfl | some (keys, session) => ?_
  · rfl
  · exact congrArg (· >>= _) (simulated_eq ..)
/-- Each choice above is a play below, in both experiments. -/
theorem plays (zk : Z.IsZeroKnowledge index S N ζ) {t t' k} (a : Keys → Bounded t C) {real sim : C → Keys → RandomizedAlgorithm V}
    (each : ∀ c keys, ∃ play : Play Z V t' (min k N), ∀ h, index.evaluate h = some keys →
      (real c keys).run h = (play.real keys h).map (·.1) ∧ (sim c keys).run h = (play.ideal S keys h).map (·.1)) :
    statisticalDistance (Prob (picked index a real)) (Prob (picked index a sim)) ≤ ζ t t' k := by
  choose play each using each
  refine iSup_le fun E => ?_
  let below (keys : Keys) : Bounded t (Z.Session t' (min k N)) := ⟨(a keys).1 >>= fun c =>
    pure ((play c keys).pad {v | some (keys, c, v) ∈ E}).session, bound_bind (n := 0) (a keys).2 fun _ => trivial⟩
  have z := (le_iSup _ {y | y.elim (none ∈ E) (Odd ·.2.2.randomDraws.length)}).trans (zk_eq'.1 zk t t' k below)
  have event {α : Type} (p : PMF α) (E : Set α) : p.toOuterMeasure E = (p.map (· ∈ E)).toOuterMeasure {won | won} := by rw [PMF.toOuterMeasure_map_apply]; rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) z <;>
    refine lintegral_congr fun h => (event ..).trans (.trans (congrArg (PMF.toOuterMeasure · _) ?_) (event ..).symm) <;>
    rw [run_after, run_after] <;> rcases e : index.evaluate h with _ | keys <;>
    simp only [below, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.map_bind, Option.elim_none, Option.elim_some, PMF.pure_bind, PMF.pure_map, Set.mem_setOf_eq] <;>
    refine congrArg _ (funext fun c => ?_)
  · exact Eq.symm ((Play.real_pad ..).trans (by rw [(each c keys h e).1, PMF.bind_map]; rfl))
  · exact Eq.symm ((Play.ideal_pad ..).trans (by rw [(each c keys h e).2, PMF.bind_map]; rfl))
theorem carried (zk : Z.IsZeroKnowledge index S N ζ) {t t' k} (a : Keys → Bounded t C) (f : C → Z.Session t' (min k N)) :
    statisticalDistance (Prob (picked index a fun c => (f c).real)) (Prob (picked index a fun c => ideal S (f c))) ≤ ζ t t' k :=
  plays zk a fun c _ => ⟨asPlay (f c), fun _ _ => ⟨asPlay_real .., asPlay_ideal ..⟩⟩
abbrev shown {t t' k} (index : DeterministicAlgorithm (Option Keys)) (a : Keys → Bounded t C) (f : C → Z.Session t' k) (view : Z.Session t' k → Keys → RandomizedAlgorithm V) :
    RandomizedAlgorithm (Option (Keys × (K → InstanceVerifier X Pf) × V)) :=
  afterIndexer index a >>= fun y => y.elim (pure none) fun x => view (f x.2) x.1 >>= fun v => pure (some (x.1, (f x.2).verifier, v))
theorem half (zk : Z.IsZeroKnowledge index S N ζ) {t t' k} (a : Keys → Bounded t C) (f : C → Z.Session t' (min k N)) :
    statisticalDistance (Prob (shown index a f (·.real))) (Prob (shown index a f (ideal S))) ≤ ζ t t' k := by
  refine le_trans (le_of_eq ?_) ((distance_map (Option.map fun y => (y.1, (f y.2.1).verifier, y.2.2)) _ _).trans (carried zk a f))
  refine congrArg₂ statisticalDistance (congrArg Prob ?_) (congrArg Prob ?_) <;> rw [map_bind] <;>
    exact bind_congr fun | none => rfl | some _ => Eq.trans (by rfl) (map_bind (m := RandomizedAlgorithm) ..).symm
section
variable {K' X' Pf' : Type} {Z' : StatefulProver Keys K' X' Pf'} {N' : ℕ}
theorem ofPlays {S' : StatefulSimulator Keys K' X' Pf'} (zk : Z.IsZeroKnowledge index S N ζ) (κ extra : ℕ → ℕ)
    (each : ∀ n k (session : Z'.Session n (min k N')) keys, ∃ play : Play Z (InstanceView K' X' Pf') (n + extra k) (min (κ k) N), ∀ h, index.evaluate h = some keys →
      (session.real keys).run h = (play.real keys h).map (·.1) ∧ (ideal S' session keys).run h = (play.ideal S keys h).map (·.1)) :
    Z'.IsZeroKnowledge index S' N' fun t t' k => ζ t (t' + extra k) (κ k) := zk_eq'.2 fun _ _ _ a => plays zk a (each _ _)
theorem behind (L : Layer Keys K X Pf K' X' Pf') (zk : Z.IsZeroKnowledge index S N ζ) (κ : ℕ → ℕ)
    (each : ∀ (x' : Z'.Secrets) keys k, ∃ (x : Z.Secrets), ∃ witness Inv, L.Fair witness keys (Z'.Admits x') (Z.Admits x) (min k N') (min (κ k) N) Inv ∧
      ∀ h, index.evaluate h = some keys → L.Acts witness x' x keys (min k N') h) : Z'.IsZeroKnowledge index (L.simulator S) N' fun t t' k => ζ t t' (κ k) :=
  ofPlays zk κ (fun _ => 0) fun _ k session keys => let ⟨_, _, _, fair, acts⟩ := each session.secrets keys k
    ⟨Layer.play session fair, fun h e => ⟨Layer.play_real session fair (acts h e), Layer.play_ideal session fair _⟩⟩
end
end Proofs.Games2

open Statements Proofs Proofs.Games2 Proofs.Family Proofs.Core.At Proofs.Extra.Lift MeasureTheory

open Proofs.Core.Alike in
theorem Bridged.sameSimulatorGivesIndistinguishability : delta% Stated.sameSimulatorGivesIndistinguishability := by
  intro Keys K X Pf Z Z' index S N ζ δ a b t t' k c
  have u := Games2.half a c fun x => x.1.1
  have v := Games2.half b c fun x => x.1.2
  refine le_of_eq_of_le ?_ (triangle u (le_of_eq_of_le (congrArg _ ?_) v))
  · refine congrArg₂ statisticalDistance (congrArg Prob ?_) (congrArg Prob ?_) <;> exact bind_congr fun | none => rfl | some (_, ⟨(_, _), _⟩) => rfl
  · refine congrArg Prob (bind_congr fun | none => rfl | some (_, ⟨(_, _), x⟩) => ?_)
    simp only [Option.elim_some, ideal, x.1, x.2.1, steps_same x.2.2]

open Proofs.Extra.Seeds in
theorem Bridged.secretSeedsPreserveZeroKnowledge : delta% Stated.secretSeedsPreserveZeroKnowledge := by
  intro Keys K X Pf Z F idle Z'
  refine ⟨(Bridged.secretSeedsKeepGuarantees Z F idle).1, fun index S N ζ a b c T zk i q w => zk_eq'.2 fun n₁ n₂ k picker => ?_⟩
  refine Proofs.Keys.distance_trans ?_ (Games2.carried zk picker bare)
  have short : (afterIndexer index picker).QueryBound (c + (n₁ + 0)) := bound_bind i fun
    | none => trivial | some keys => bound_bind (picker keys).2 fun _ => trivial
  have room : k ≤ (min ↑k T).toNat ∨ T ≤ (min ↑k T).toNat := by
    obtain l | l := le_total ↑k T
    · exact .inl (by rw [min_eq_left l]; rfl)
    · exact .inr (by rw [min_eq_right l, ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top k) l)])
  generalize (min ↑k T).toNat = m at room
  have facts (x : Keys × Z'.Session n₂ (min k N)) := session_facts (R := 1024 + 16 * m) (Q := n₁ + n₂ + c + (a + 2) + m * (b + 2))
    (α := Option (Keys × Z'.Session n₂ (min k N) × InstanceView K X Pf)) x.1 (fun v => some (x.1, x.2, v)) x.2 q w (room.imp_left (min_le_left ..).trans)
  refine near (F := F) (t := Proofs.Keys.tagPlain (fun y => y.elim (.done none) fun x => tagSession x.1 (fun v => some (x.1, x.2, v)) x.2) (afterIndexer index picker))
    ((ok_plain (q := n₂ + (a + 2) + m * (b + 2)) ?_ _ _ short).mono le_rfl le_rfl (by omega)) (fun h => ?_) fun h plain => ?_
  · rintro (_ | x); · exact ok_done _ _ _ _ _
    exact (facts x).1
  · rw [Proofs.Keys.forget_plain, RandomizedAlgorithm.run_bind]
    exact congrArg _ (funext fun | none => rfl | some x => ((facts x).2.1 h).trans (RandomizedAlgorithm.run_map ..).symm)
  · rw [real_plain, RandomizedAlgorithm.run_bind]
    exact congrArg _ (funext fun | none => rfl | some x => ((facts x).2.2 h plain).trans (RandomizedAlgorithm.run_map ..).symm)

theorem Bridged.mixingPreservesZeroKnowledge : delta% Stated.mixingPreservesZeroKnowledge := by
  intro Keys K X Pf m Z
  obtain ⟨a, b, d, -⟩ := Bridged.mixingKeepsGuarantees Z
  refine ⟨a, b, d, fun index S N ζ zk => zk_eq'.2 fun n n' k c => iSup_le fun E => ?_⟩
  let below (i) (keys : Keys) : Bounded n ((Z i).Session n' (min k N)) := ⟨(c keys).1 >>= fun c =>
    pure ((asPlay (moved c (c.secrets i) (fun _ u => u i) fun _ _ _ a => a i)).pad {v | some (keys, c, v) ∈ E}).session, bound_bind (n := 0) (c keys).2 fun _ => trivial⟩
  let out {i} (y : Option (Keys × (Z i).Session n' (min k N) × InstanceView K X Pf)) : Prop := y.elim (none ∈ E) (Odd ·.2.2.randomDraws.length)
  have z i := max_le_iff.1 ((le_iSup _ {won | won}).trans ((distance_map out _ _).trans (zk_eq'.1 (zk i) n n' k (below i))))
  have event {α : Type} (p : RandomizedAlgorithm α) (E : Set α) : Prob p E = Prob ((· ∈ E) <$> p) {won | won} :=
    MeasureTheory.lintegral_congr fun h => by rw [RandomizedAlgorithm.run_map, PMF.toOuterMeasure_map_apply]; rfl
  refine le_of_eq_of_le (congrArg₂ (fun a b => max (a - b) (b - a)) ?_ ?_) (max_le (drawn_le fun i => (z i).1) (drawn_le fun i => (z i).2)) <;>
    refine (event ..).trans (congrFun (prob_congr fun h => ?_) _) <;>
    simp only [RandomizedAlgorithm.run, map_bind, run_after] <;> rcases index.evaluate h with _ | keys <;>
    simp only [below, out, Option.elim_none, Option.elim_some, map_pure, map_bind, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] <;>
    rw [PMF.bind_comm (PMF.uniformOfFintype _)] <;> refine congrArg _ (funext fun c => ?_)
  · rw [drawn_real, PMF.bind_bind]
    exact congrArg _ (funext fun i => Eq.symm ((Play.real_pad ..).trans (by rw [asPlay_real, PMF.bind_map]; rfl)))
  · refine (PMF.bind_const (uniform m) _).symm.trans (congrArg _ (funext fun i => Eq.symm ((Play.ideal_pad ..).trans ?_)))
    rw [moved_ideal c (x := c.secrets i) (ω := fun _ u => u i) (ok := fun _ _ _ a => a i), asPlay_ideal, PMF.bind_map]; rfl

theorem Bridged.abortingAndPrecomputingPreserveZeroKnowledge : delta% Stated.abortingAndPrecomputingPreserveZeroKnowledge := by
  intro Keys K X Pf
  obtain ⟨⟨_, old⟩, r⟩ := @Bridged.abortingAndPrecomputingKeepGuarantees Keys K X Pf
  refine ⟨⟨fun S => (skipping _ _ _ _).simulator S, fun Z N a b => ?_⟩, r⟩
  have all (Z' : StatefulProver Keys K (Option X) (Option Pf)) (own : Z'.Secrets → Z.Secrets) (each : ∀ x, ∃ witness, (∀ keys k h, (skipping _ _ _ _).Acts (Z' := Z') witness x (own x) keys k h) ∧
      ∀ l y u, Z'.Admits x l (some y) u → l.reduceOption.length < N ∧ ∃ w ∈ witness l.reduceOption (some y) u, Z.Admits (own x) l.reduceOption y w)
      (index S ζ turns) (zk : Z.IsZeroKnowledge index S N ζ) : Z'.IsZeroKnowledge index ((skipping _ _ _ _).simulator S) turns fun t t' k => ζ t t' (min k N) :=
    behind (skipping ..) zk (min · N) fun x keys k =>
      let ⟨_, acts, ok⟩ := each x; ⟨_, _, _, skipping_fair (fun j u v => lt_min (lt_min (u.trans_le (min_le_left ..)) v) v) ok, fun h _ => acts ..⟩
  obtain ⟨u, v⟩ := old Z N a b
  refine ⟨⟨u.1, u.2.1, all _ id fun x => ⟨_, tried_acts Z _ _ x, fun l y u ok => ⟨ok.1, _, dif_pos ok.2, ok.2.choose_spec.1⟩⟩⟩, v.1, v.2.1, all _ id fun x => ⟨_, held_acts Z _ x, ?_⟩⟩
  rintro l y (_ | _ | _) ok; exacts [(nomatch ok), (by obtain ⟨⟨⟩, few, ok⟩ := ok; exact ⟨few, _, rfl, ok⟩), (nomatch ok)]

theorem Bridged.onlyRenewalStepsChangeProverStates : delta% Stated.onlyRenewalStepsChangeProverStates := by
  refine ⟨fun P R spec model constraints request H join bound => ?_, Bridged.onlyRenewalStepsChangeTheState.2⟩
  have k := Bridged.onlyRenewalStepsChangeTheState.1 P R spec model constraints request H join bound
  dsimp only at k
  rw [← old_compiled, stateful_old] at k
  exact k

theorem Bridged.publishedBoundEnforcingProversAreZeroKnowledge : delta% Stated.publishedBoundEnforcingProversAreZeroKnowledge := fun files n chosen c =>
  (Bridged.publishedBoundEnforcingProversAreCompleteAndHide files n chosen c).imp fun _ k => ⟨k.1, fun x m => ⟨(k.2 x m).1, batchErrors (k.2 x m).2 fun _ _ u i => zk_upTo (u i)⟩⟩

theorem Bridged.delayedDisclosurePreservesProofs : delta% Stated.delayedDisclosurePreservesProofs := fun Z read split t => by
  obtain ⟨a, b⟩ := Bridged.delayedDisclosureGivesTheSameProofs Z read split t
  refine ⟨a, fun h keys n k s v m => ?_⟩
  obtain ⟨early, e, all, u, x, y, z⟩ := b h keys n k s v m
  exact ⟨early, e, all, u, x, (congrArg (List.filterMap · _) (funext fun | (.inl (_, _), _) => rfl | (.inr _, _) => rfl)).trans y, z⟩

open Proofs.Further.Testing Proofs.Held in
theorem Bridged.refusalsPreserveZeroKnowledge : delta% Stated.refusalsPreserveZeroKnowledge := by
  intro Keys K X Pf Note how c small
  obtain ⟨_, old⟩ := Bridged.refusedInstancesGetNoProof (Keys := Keys) how c small
  refine ⟨simulator how, fun Z N => ?_⟩
  obtain ⟨a, b, d, -⟩ := old Z N
  refine ⟨a, fun h keys x p steps m => ?_, d, fun index S ζ turns zk => ?_⟩
  · have k := b h keys x p steps m
    dsimp only at k ⊢
    convert k using 5 <;> split <;> rfl
  let note a l y : Few c Note := ⟨how a l y, small ..⟩
  have first : (Z.testing N fun a l y => .done (note a l y)).IsZeroKnowledge index ((layer _ note).simulator S) turns fun t t' k => ζ t t' (min k N) :=
    behind (layer _ note) zk (min · N) fun x keys k =>
      ⟨x, _, _, fair note Z N x keys _ fun j u v => lt_min (lt_min (u.trans_le (min_le_left ..)) v) v, fun h _ => acts Z N x keys (fun a l y => .done (note a l y)) _ h⟩
  refine ofPlays first id (c * ·) fun n k session keys =>
      ⟨⟨session.secrets, fun a => tree session.environment (session.verifier a) session.proofs { key := a }, fun a =>
        tree_fine session.fair _ n _ { key := a } _ (session.bounded a) session.few _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (session.few.trans (min_le_left ..))) _)⟩, fun h _ => ⟨?_, ?_⟩⟩
  · rw [run_real, Play.real, PMF.map_bind]
    refine congrArg _ (funext fun y => .trans (congrArg (InstanceVerifier.steps _ _ · _ _ _ _ _) ?_) (tree_seen (fun _ => h) _ _ _ _ _ _ _))
    funext ⟨x, a, m, s⟩ ⟨y, v⟩ u
    simp only [StatefulProver.testing]; split <;>
      simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.map_bind, PMF.pure_map, PMF.pure_bind] <;> rfl
  · rw [run_ideal, Play.ideal, PMF.map_bind]
    refine congrArg _ (funext fun y => .trans (congrArg (InstanceVerifier.steps _ _ · _ _ _ _ _) ?_)
      (tree_seen (State := S.State × K × List (X × Pf)) (fun s q => (S.programmed s.1 q).getD (h q)) _ _ _ _ _ _ _))
    funext s ⟨y, v⟩ u
    cases v <;> simp only [simulator, Layer.simulator, Bool.false_eq_true, if_false, if_true, Option.elim_none, Option.elim_some, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_under,
      PMF.map_bind, PMF.pure_map, PMF.pure_bind] <;> rfl

theorem Bridged.missingProofsAreRejected : delta% Stated.missingProofsAreRejected :=
  ⟨Bridged.requestsCanBeLeftOut.1, fun claim P shapes f IsValid H bound secrets x earlier p kept => by
    rw [List.unzip_eq_map]; exact Bridged.requestsCanBeLeftOut.2 claim P shapes f IsValid H bound secrets x earlier p kept⟩

open Proofs.Extra.Guess in
theorem Bridged.fewInstancesLeakLittle : delta% Stated.fewInstancesLeakLittle := by
  intro Keys K X Pf n Z index S N ζ hides n₁ n₂ k m picker guess game
  let g (y : Option (Keys × (K → InstanceVerifier X Pf) × InstanceView K X Pf)) := y.map fun x => guess x.1 x.2.1 x.2.2
  have near i := tsub_le_iff_left.1 (max_le_iff.1 (iSup_le_iff.1 (Games2.half (hides i) picker fun x => x.1 i) {y | g y = some i})).1
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum fun i _ => le_of_eq_of_le ?_ (near i)).trans ?_)
  · refine lintegral_congr fun h => ?_
    simp only [game, RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun | none => ?_ | some (_, _) => ?_
    · simp [g]
    · simp only [g, Option.elim_some, RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, Option.map_some, Option.some.injEq]
  rw [Finset.sum_add_distrib, add_mul, ENNReal.div_mul_cancel (by simp) (by simp), Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm, Nat.cast_succ]
  refine add_le_add ((sum_lintegral_le ..).trans ((lintegral_mono (g := fun _ => (m : ℝ≥0∞) ^ k) fun h => ?_).trans_eq (by simp))) le_rfl
  refine mass_bind (h := h) (g := g) _ fun | none => ?_ | some (keys, x) => ?_
  · simp [mass, g]
  simp only [Option.elim_some, ideal, bind_assoc, (x.2.1 _).1, (x.2.1 _).2]
  refine mass_bind _ fun y => ?_
  have pos : 1 ≤ m := le_trans ((Set.ncard_pos (Set.finite_range _)).2 (Set.range_nonempty _)) (x.2.2 { key := y.1 })
  refine (mass_steps pos x.2.2 _ g _ _ _ _ _).trans (pow_le_pow_right₀ (by exact_mod_cast pos) ((x.1 0).few.trans (min_le_left ..)))
