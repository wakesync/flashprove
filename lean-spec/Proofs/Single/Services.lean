-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Single.Games
import Proofs.Wrapper.Congruence

/-! Index privacy from zero knowledge of a service that is given one request at a time. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Single
open Statements Proofs.Wrapper
variable {R : RelationOnWeights} {Key Proof : Type}

section Steady
variable (S : IndexSimulator R Key Proof) (Z : InstanceView Key R.Instance Proof → Option (R.Instance × R.Witness))

abbrev ideal := InstanceVerifier.steps (fun _ => PMF.uniformOfFintype _) S.answerQuery (fun s x (_ : R.Witness) => S.simulateProof s x) Z

/-- Repeats its earlier answers. -/
def steady : IndexSimulator R Key Proof where
  State := S.State × Trace
  start p k := (S.start p k).map fun x => (x.1, x.2, [])
  answerQuery s q := (S.answerQuery s.1 q).map fun x => ((s.2.lookup q).getD x.1, x.2, s.2 ++ [(q, (s.2.lookup q).getD x.1)])
  simulateProof s x := (S.simulateProof s.1 x).map fun y => (y.1, y.2, s.2)

theorem mem_of_lookup {l : Trace} {q a} (e : l.lookup q = some a) : (q, a) ∈ l := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp

variable (V : InstanceVerifier R.Instance Proof)

theorem steady_consistent : ∀ k v s, v.trace.Consistent → ∀ u ∈ (ideal (steady S) Z V k v (s, v.trace)).support, u.trace.Consistent := by
  have stop {v u : InstanceView Key R.Instance Proof} (c : v.trace.Consistent) (m : u ∈ (PMF.pure v).support) : u.trace.Consistent :=
    (PMF.mem_support_pure_iff ..).1 m ▸ c
  induction V with
  | stop => intro k v s c u m; rw [ideal, InstanceVerifier.steps] at m; exact stop c m
  | query q next ih =>
    intro k v s c u m; rw [ideal, InstanceVerifier.steps] at m
    obtain ⟨_, y, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 y
    refine ih _ k { v with trace := _ } x.2 ?_ u m
    have old a (w : (q, a) ∈ v.trace) : a = (v.trace.lookup q).getD x.1 := by
      cases e : v.trace.lookup q with
      | none => simpa using List.lookup_eq_none_iff.1 e _ w
      | some b => exact c q a b w (mem_of_lookup e)
    intro i a b
    simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq]
    rintro (x | ⟨rfl, rfl⟩) (y | ⟨y, rfl⟩)
    exacts [c i a b x y, old a (y ▸ x), (old b y).symm, rfl]
  | sample b next ih =>
    intro k v s c u m; rw [ideal, InstanceVerifier.steps] at m
    obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih a k ⟨v.1, v.2, v.3, _⟩ s (by exact c) u m
  | requestProof next ih =>
    rintro (_ | k) v s c u m <;> rw [ideal, InstanceVerifier.steps] at m
    · exact stop c m
    split at m
    · exact stop c m
    obtain ⟨_, y, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 y
    exact ih _ _ k ⟨v.1, _, v.3, v.4⟩ x.2 (by exact c) u m

theorem log_grows : ∀ k v s, ∀ u ∈ (ideal S Z V k v s).support, v.trace ⊆ u.trace := by
  have stop {v u : InstanceView Key R.Instance Proof} (m : u ∈ (PMF.pure v).support) : v.trace ⊆ u.trace :=
    (PMF.mem_support_pure_iff ..).1 m ▸ List.Subset.refl _
  induction V with
  | stop => intro k v s u m; rw [ideal, InstanceVerifier.steps] at m; exact stop m
  | query q next ih =>
    intro k v s u m; rw [ideal, InstanceVerifier.steps] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact List.Subset.trans (List.subset_append_left ..) (ih _ _ _ _ u m)
  | sample b next ih =>
    intro k v s u m; rw [ideal, InstanceVerifier.steps] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih _ _ _ _ u m :)
  | requestProof next ih =>
    rintro (_ | k) v s u m <;> rw [ideal, InstanceVerifier.steps] at m
    · exact stop m
    split at m
    · exact stop m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih _ _ _ _ _ u m :)

theorem steady_eq : ∀ k v s, (∀ u ∈ (ideal S Z V k v s).support, u.trace.Consistent) →
    ideal (steady S) Z V k v (s, v.trace) = ideal S Z V k v s := by
  induction V with
  | stop => intro k v s _; simp only [ideal, InstanceVerifier.steps]
  | query q next ih =>
    intro k v s c; simp only [ideal, InstanceVerifier.steps] at c ⊢
    refine (PMF.bind_map ..).trans (bind_congr_support fun x m => ?_)
    have c u (y : u ∈ (ideal S Z (next x.1) k { v with trace := v.trace ++ [(q, x.1)] } x.2).support) := c u ((PMF.mem_support_bind_iff ..).2 ⟨x, m, y⟩)
    have same : (v.trace.lookup q).getD x.1 = x.1 := by
      cases e : v.trace.lookup q with
      | none => rfl
      | some b =>
        obtain ⟨u, y⟩ := (ideal S Z (next x.1) k { v with trace := v.trace ++ [(q, x.1)] } x.2).support_nonempty
        have sub := log_grows S Z _ _ _ _ u y
        exact c u y q _ _ (sub (List.mem_append_left _ (mem_of_lookup e))) (sub (by simp))
    simp only [Function.comp_apply, same]
    exact ih _ _ _ _ c
  | sample b next ih =>
    intro k v s c; simp only [ideal, InstanceVerifier.steps] at c ⊢
    exact bind_congr_support fun a m => ih a k { v with randomDraws := _ } s fun u y => c u ((PMF.mem_support_bind_iff ..).2 ⟨a, m, y⟩)
  | requestProof next ih =>
    rintro (_ | k) v s c <;> simp only [ideal, InstanceVerifier.steps] at c ⊢
    generalize Z v = z at c ⊢
    rcases z with _ | ⟨x, w⟩
    · rfl
    exact (PMF.bind_map ..).trans (bind_congr_support fun a m => ih x a.1 k { v with proofs := _ } a.2 fun u y => c u ((PMF.mem_support_bind_iff ..).2 ⟨a, m, y⟩))
end Steady

section Worlds
variable {I : Interface} {X W : Type} (key : I.Published → Key) (seen : Shown I → X × Proof)

def asAdversary : InstanceVerifier X Proof → Adversary I
  | .stop => .stop
  | .query q next => .query q fun a => asAdversary (next a)
  | .sample b next => .sample b fun a => asAdversary (next a)
  | .requestProof next => .nextBatch fun s => asAdversary (next (seen s).1 (seen s).2)

theorem bound_asAdversary (V : InstanceVerifier X Proof) : ∀ n j, V.QueryBound n → (asAdversary seen V).Bounded n 0 j := by
  induction V with
  | stop => intros; trivial
  | query q next ih => exact fun _ _ b => ⟨b.1, fun a => ih a _ _ (b.2 a)⟩
  | sample q next ih => exact fun _ _ b a => ih a _ _ (b a)
  | requestProof next ih => exact fun _ _ b s => ih _ _ _ _ (b ..)

def seenView (v : ServiceView I) : InstanceView Key X Proof := ⟨key v.published, v.batches.map seen, v.trace, v.randomSamples⟩

variable (batchOf : X → Batch I.Mode) (Z : InstanceView Key X Proof → Option (X × W))

def scheduler (v : ServiceView I) : Option (Batch I.Mode) := (Z (seenView key seen v)).map fun x => batchOf x.1

theorem steps_world {State : Type} (U : World PMF I) {answer : State → BitString → PMF (Digest × State)} {prove : State → X → W → PMF (Proof × State)}
    (Near : ℕ → U.State → State → Prop) (draw : U.draw = fun _ => PMF.uniformOfFintype _)
    (query : ∀ k s t q, Near k s t → Lift (fun a b => a.1 = b.1 ∧ Near k a.2 b.2) (U.query s q) (answer t q))
    (batch : ∀ k s t v x u, Z v = some (x, u) → Near (k + 1) s t → Lift (fun a b => seen a.1 = (x, b.1) ∧ Near k a.2 b.2) (U.batch s (batchOf x)) (prove t x u))
    (V : InstanceVerifier X Proof) : ∀ k v s t, Near k s t → (U.steps (scheduler key seen batchOf Z) (asAdversary seen V) k v s).map (seenView key seen) =
      V.steps (fun _ => PMF.uniformOfFintype _) answer prove Z k (seenView key seen v) t := by
  induction V with
  | stop => intro k v s t _; simp only [asAdversary, World.steps, InstanceVerifier.steps]; exact PMF.pure_map ..
  | query q next ih =>
    intro k v s t near; simp only [asAdversary, World.steps, InstanceVerifier.steps, bind_is, PMF.map_bind]
    refine query k s t q near _ _ _ ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ ⟨⟨⟩, near⟩
    exact ih _ _ _ _ _ near
  | sample b next ih =>
    intro k v s t near; simp only [asAdversary, World.steps, InstanceVerifier.steps, bind_is, PMF.map_bind, draw]
    exact congrArg _ (funext fun a => ih _ _ _ _ _ near)
  | requestProof next ih =>
    rintro (_ | k) v s t near <;> simp only [asAdversary, World.steps, InstanceVerifier.steps]
    · exact PMF.pure_map ..
    rw [scheduler]
    rcases e : Z (seenView key seen v) with _ | ⟨x, u⟩
    · exact PMF.pure_map ..
    simp only [Option.map_some, bind_is, PMF.map_bind]
    refine batch k s t _ x u e near _ _ _ fun a b ⟨same, near⟩ => (ih _ _ _ _ _ _ near).trans ?_
    simp only [seenView, List.map_append, List.map_singleton, same]
end Worlds

variable {I : Interface} {A B : Type} (key : I.Published → Key) (proofOf : Shown I → Proof) (mode : R.Instance → I.Mode)
  (ask : R.Instance → ClientRequest) (told : R.Instance → A) (sim : ServiceSimulator I A B)

def ofService : IndexSimulator R Key Proof where
  State := sim.State
  start _ k := (sim.start k).map fun x => (key x.2.1, x.2.2)
  answerQuery := sim.query
  simulateProof s x := (sim.batch s (mode x) [ask x] (told x)).map fun y => (proofOf (mode x, y.1, [(ask x, y.2.1 0)]), y.2.2)

/-- Within the limits, a batch has the law that it has at the first state. -/
theorem private_of_service (G : IndexedArgument R Key Proof) (asked : R.Index → Shown I → R.Instance) {Z : R.Index → Service I} {leak : R.Index → Batch I.Mode → PMF (A × B)}
    {limits : R.Index → Limits I.Mode} {ε} {ζ : ℕ → ℕ → ℝ≥0∞} (few : ℕ → ℕ → Prop) (error : ∀ n k, few n k ∧ ζ n k = ε ∨ ζ n k = 1) (kept : ∀ i, (Z i).State → G.ProverKey)
    (zk : ∀ i, ZeroKnowledgeBy sim (Z i) (leak i) (limits i) ε) (within : ∀ i n k, few n k → n ≤ (limits i).queries ∧ k ≤ (limits i).batches)
    (good : ∀ i x u, R.Holds i x u → (limits i).admits (mode x) [ask x] ∧ (∃ later, leak i ⟨mode x, [(ask x, true)]⟩ = PMF.pure (told x, later)) ∧
      ∀ f p, asked i (mode x, f, [(ask x, p)]) = x)
    (commits : ∀ h i, (G.commit i).run h = ((Z i).start.run h).map fun x => (key x.2.1, kept i x.2.2))
    (proves : ∀ h i n k, few n k → ∀ first ∈ ((Z i).start.run h).support, ∃ Near : ℕ → (Z i).State → Prop, Near k first.2.2 ∧ ∀ j s x u, R.Holds i x u → Near (j + 1) s →
      Lift (fun a b => proofOf (mode x, a.1, [(ask x, a.2.1 0)]) = b ∧ Near j a.2.2) (((Z i).batch s (mode x) [ask x]).run h) ((G.prove (kept i first.2.2) x u).run h)) :
    G.Private (steady (ofService key proofOf mode ask told sim)) ζ := by
  intro i E valid n k V bound real simulated
  let seen s := (asked i s, proofOf s)
  let S := ofService key proofOf mode ask told sim
  have outer {α : Type} (μ : PMF α) (T) : μ.toOuterMeasure T ≤ 1 :=
    (MeasureTheory.measure_mono (Set.subset_univ T)).trans_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _))
  have form : simulated = eventProbability ((S.start (R.publicParameters i) k).bind fun x => ideal (steady S) E (V x.1) k { key := x.1 } (x.2, [])) :=
    congrArg eventProbability (PMF.bind_map ..)
  refine ⟨?_, form ▸ (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun u m no => no ?_)⟩
  swap
  · obtain ⟨x, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact steady_consistent S E _ k { key := x.1 } x.2 nofun u m
  obtain ⟨ok, e⟩ | e := error n k <;> rw [e]
  swap
  · refine iSup_le fun T => max_le (tsub_le_self.trans ?_) (tsub_le_self.trans (outer ..))
    exact (MeasureTheory.lintegral_mono fun _ => outer ..).trans (by simp)
  let batchOf x : Batch I.Mode := ⟨mode x, [(ask x, true)]⟩
  obtain ⟨near, consistent⟩ := zk i ⟨scheduler key seen batchOf E, fun _ p => asAdversary seen (V (key p)), k, fun v b m => by
      obtain ⟨x, e, rfl⟩ := Option.map_eq_some_iff.1 m; exact (good i _ _ (valid _ x.1 x.2 e)).1,
    fun _ p => bounded_mono _ (within i n k ok).1 (Nat.zero_le _) (bound_asAdversary seen _ _ _ (bound _)), (within i n k ok).2⟩
  dsimp only at near consistent
  have a : real = fun T => Prob ((Z i).world.experiment (scheduler key seen batchOf E) (fun _ p => asAdversary seen (V (key p))) k) (seenView key seen ⁻¹' T) := by
    refine prob_map _ fun h => (RandomizedAlgorithm.run_bind ..).trans ?_
    rw [run_experiment, commits, PMF.bind_map]
    refine .trans (bind_congr_support fun first m => (run_steps h _ E _ k _).trans (.symm ?_)) (PMF.map_bind ..).symm
    obtain ⟨Near, start, step⟩ := proves h i n k ok first m
    refine steps_world key seen batchOf E (atHash (Z i) h) (fun j s _ => Near j s) rfl (fun _ _ _ _ r => .pure ⟨rfl, r⟩) (fun j s _ v x u e r => ?_) _ k _ _ () start
    exact (step j s x u (valid v x u e) r).bind fun a b y => .pure ⟨Prod.ext ((good i x u (valid v x u e)).2.2 ..) y.1, y.2⟩
  have b : ((sim.world (leak i) k).experiment (scheduler key seen batchOf E) (fun _ p => asAdversary seen (V (key p))) k).map (seenView key seen) =
      (S.start (R.publicParameters i) k).bind fun x => ideal S E (V x.1) k { key := x.1 } x.2 := by
    refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun first => ?_)) (PMF.bind_map ..).symm))
    refine steps_world key seen batchOf E (sim.world (leak i) k) (fun _ s t => s.1 = t) rfl ?_ ?_ _ k _ _ _ rfl
    · rintro _ s _ q rfl γ f g e
      exact (PMF.bind_map ..).trans (congrArg _ (funext fun x => e _ _ ⟨rfl, rfl⟩))
    · rintro _ s _ v x u y rfl
      obtain ⟨-, ⟨later, leaks⟩, back⟩ := good i x u (valid v x u y)
      show Lift _ ((leak i _).bind _) _
      rw [leaks, PMF.pure_bind]
      exact .same fun made => .pure ⟨Prod.ext (back ..) rfl, rfl⟩
  have c : ∀ u ∈ ((S.start (R.publicParameters i) k).bind fun x => ideal S E (V x.1) k { key := x.1 } x.2).support, u.trace.Consistent := by
    rw [← b]
    intro u m
    obtain ⟨v, y, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact not_not.1 (Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff ..).1 consistent) y)
  rw [form, bind_congr_support fun x m => steady_eq S E _ k { key := x.1 } x.2 fun u y => c u ((PMF.mem_support_bind_iff ..).2 ⟨x, m, y⟩), ← b, a]
  refine le_trans (iSup_le fun T => le_iSup_of_le (seenView key seen ⁻¹' T) (le_of_eq ?_)) near
  simp only [eventProbability, PMF.toOuterMeasure_map_apply]

end Proofs.Single
