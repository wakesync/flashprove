-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SixSeeded.lean: hashed coins and drawn provers for arguments with any key, and for the argument of a service with bits. -/
import KL.SixBits
import KL.FinalKeyedSeeded
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open MeasureTheory CommitAndProve
namespace VerifiableInference
open FlashProve FlashProve.Compiler WithLinks KL
variable {X W Ix PP IVK ISK Pf : Type}
/-- **The seeded argument**, as seededArgument‡, for any key. -/
def seededWith (A : Argument 256 Ix X W IVK ISK Pf) (rule : HashRule) (C₀ : Ix → RandomizedOracleAlgorithm (IVK × ISK)) (P₀ : ISK → X → W → RandomizedOracleAlgorithm Pf) (K : SeedPlan (Ix ⊕ X × W)) : Argument 256 Ix X W IVK (ISK × BitString) Pf where
  C i := (((K.job (.inl i) id (C₀ i)).mapResult fun r => (r.1.1, r.1.2, r.2)).underRule rule).toCommitAndProve
  P key x w := (((K.job (.inr (x, w)) (fun _ => key.2) (P₀ key.1 x w)).mapResult (·.1)).underRule rule).toCommitAndProve
  V := A.V
/-- The committer draws one of several arguments with one verifier. -/
def drawnOf {n : ℕ} {K : Fin (n + 1) → Type} (A : ∀ c, Argument 256 Ix X W IVK (K c) Pf) (V : IVK → X → Pf → OracleAlgorithm 256 Bool) : Argument 256 Ix X W IVK (Σ c, K c) Pf :=
  ⟨fun i => .sample n fun c => ((A c).C i).bind fun key => .pure (key.1, ⟨c, key.2⟩), fun key => (A key.1).P key.2, V⟩
namespace Counter
variable {I : Interface} {Y : Type} {n count : ℕ} (D : Counter (I.withBits Y) n X W IVK Pf) (ask : I.Ask) (piece : I.Part → ℕ → Option Y) (seat : I.Package → Option ℕ) (rule : HashRule)
abbrev Key (t : Service (I.withBits Y)) : Type := (Commitment × I.Published) × t.State × (Fin n → List t.State)
def commits (t : Service (I.withBits Y)) : RandomizedOracleAlgorithm (IVK × Key (n := n) t) :=
  t.start.bind fun y => (RandomizedOracleAlgorithm.each fun k => t.chain (D.link k) (D.links k) y.2.2).bind fun stages => .done (D.key (y.1, y.2.1), (y.1, y.2.1), y.2.2, stages)
def proves (t : Service (I.withBits Y)) (key : Key (n := n) t) (x : X) (w : W) : RandomizedOracleAlgorithm Pf :=
  (t.batch ((key.2.2 (D.kit x)).getD (D.copy x) key.2.1) (D.mode x) ((D.members x w).map (·.1))).bind fun y => .done (D.proof key.1 x y.1 (some (y.2.1 (D.place x w))))
variable (s : Fin (count + 1) → Ix → Service I) (V : IVK → X → Pf → OracleAlgorithm 256 Bool)
abbrev ruled (c) := KL.byIndex (fun i => D.argument (((s c i).underRule rule).withBits ask piece seat) V) V
/-- **With hashed coins.** The committer draws one seed, which also picks one of the services, and each proof draws one. All other coins are hashes of these seeds. -/
def seeded (plan : SeedPlan (Ix ⊕ X × W)) := seededWith (drawnOf (D.ruled ask piece seat rule s V) V) rule
  (fun i => .sample count fun c => (D.commits ((s c i).withBits ask piece seat)).bind fun made => .done (made.1, ⟨c, i, made.2⟩)) (fun key => D.proves ((s key.1 key.2.1).withBits ask piece seat) key.2.2) plan
end Counter

/-! ## Proofs -/

namespace Seeded
abbrev jobs (X W IVK Pf : Type) : Interface := ⟨X × W, IVK, Pf, Unit, Unit, Unit⟩
section
variable {I : Interface} (seen : Shown I → X × Pf) (told : I.Published → IVK) (batchOf : X → W → VerifiableInference.Batch I.Mode)
def viewOf (view : ServiceView I) : CommitAndProve.View 256 IVK X Pf := ⟨told view.published, view.batches.map seen, view.queryLog, view.randomSamples⟩
def schedulerOf (Z : ViewEnv 256 IVK X W Pf) (view : ServiceView I) : Option (VerifiableInference.Batch I.Mode) := (Z (viewOf seen told view)).map fun xw => batchOf xw.1 xw.2
end
theorem realSteps {I : Interface} {seen : Shown I → X × Pf} {told : I.Published → IVK} {batchOf : X → W → VerifiableInference.Batch I.Mode} {A : Argument 256 Ix X W IVK ISK Pf} {Z : ViewEnv 256 IVK X W Pf}
    {service : Service I} {key : service.State → ISK} {h : Hash} {Ok : service.State → Prop}
    (proves : ∀ x w state, Ok state → ((service.world.batch state (batchOf x w)).run h).map (fun made => (seen made.1, key made.2, Ok made.2)) = ((A.P (key state) x w).run h).map fun π => ((x, π), key state, True)) :
    ∀ (V : AdvVerifier 256 X Pf) (n : ℕ) (view : ServiceView I) (state : service.State), Ok state →
    ((service.world.steps (schedulerOf seen told batchOf Z) (InBatch.adversaryOf seen V) n view state).run h).map (viewOf seen told) = (realLoop A Z (key state) V n (viewOf seen told view)).run h
  | .halt, _, _, _, _ => by rw [InBatch.adversaryOf, World.steps, realLoop]; exact PMF.pure_map _ _
  | .query q k, n, view, state, ok => by rw [InBatch.adversaryOf, World.steps, realLoop]; exact realSteps proves (k (h q)) n _ state ok
  | .sample m k, n, view, state, ok => by
    rw [InBatch.adversaryOf, World.steps, realLoop]
    exact (PMF.map_bind ..).trans (congrArg _ (funext fun draw => realSteps proves (k draw) n _ state ok))
  | .request _, 0, _, _, _ => by rw [InBatch.adversaryOf, World.steps, realLoop]; exact PMF.pure_map _ _
  | .request k, n + 1, view, state, ok => by
    rw [InBatch.adversaryOf, World.steps, realLoop, schedulerOf]
    cases chosen : Z (viewOf seen told view) with
    | none => exact PMF.pure_map _ _
    | some xw =>
      obtain ⟨x, w⟩ := xw
      show (((service.world.batch state (batchOf x w)).bind _).run h).map _ = ((A.P (key state) x w).bind _).run h
      let after (made : (X × Pf) × ISK × Prop) := (realLoop A Z made.2.1 (k made.1.1 made.1.2) n
        { viewOf seen told view with sessions := (viewOf seen told view).sessions ++ [(made.1.1, made.1.2)] }).run h
      rw [VerifiableInference.run_bind, CommitAndProve.run_bind, PMF.map_bind]
      calc _ = ((service.world.batch state (batchOf x w)).run h).bind (after ∘ fun made => (seen made.1, key made.2, Ok made.2)) :=
            ProofService.bind_congr_support _ fun made m => (realSteps proves _ n _ made.2 (by
              obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 (proves x w state ok ▸ (PMF.mem_support_map_iff ..).2 ⟨made, m, rfl⟩)
              exact of_eq_true (congrArg (·.2.2) e).symm)).trans (by simp [viewOf]; rfl)
        _ = _ := by rw [← PMF.bind_map, proves x w state ok, PMF.bind_map]; rfl

variable {R : IndexedRelation Ix X W PP} {A : Argument 256 Ix X W IVK ISK Pf} {rule : HashRule} {C₀ : Ix → RandomizedOracleAlgorithm (IVK × ISK)} {P₀ : ISK → X → W → RandomizedOracleAlgorithm Pf} {K : SeedPlan (Ix ⊕ X × W)}
theorem made (i h) : ((seededWith A rule C₀ P₀ K).C i).run h = ((K.job (.inl i) id (C₀ i)).run (rule.on h)).map fun r => (r.1.1, r.1.2, r.2) :=
  (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans ((run_underRule ..).trans (RandomizedOracleAlgorithm.run_mapResult ..))
theorem shown (key x w h) : ((seededWith A rule C₀ P₀ K).P key x w).run h = ((K.job (.inr (x, w)) (fun _ => key.2) (P₀ key.1 x w)).run (rule.on h)).map (·.1) :=
  (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans ((run_underRule ..).trans (RandomizedOracleAlgorithm.run_mapResult ..))
section
variable (starts : ∀ i h, (C₀ i).run (rule.on h) = (A.C i).run h) (proves : ∀ key x w h, (P₀ key x w).run (rule.on h) = (A.P key x w).run h)
include starts proves
theorem complete (good : HasCompletenessError R A 0) : HasCompletenessError R (seededWith A rule C₀ P₀ K) 0 := fun i x w rel => by
  have zero := (lintegral_eq_zero_iff (measurable_prob_run ..)).1 (le_zero_iff.1 (good i x w rel))
  refine le_of_eq (lintegral_congr_ae (g := fun _ => 0) (zero.mono fun h e => ?_) |>.trans lintegral_zero)
  simp only [PrCoins, prob, completenessExp, sessionExp, bind_eq, CommitAndProve.run_bind, Pi.zero_apply, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left, PMF.mem_support_bind_iff, made, shown, ← starts, ← proves] at e ⊢
  rintro b ⟨key, m, π, k, l⟩
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain ⟨z, k', rfl⟩ := (PMF.mem_support_map_iff ..).1 k
  exact e ⟨_, SeedPlan.job_support m', _, SeedPlan.job_support k', l⟩
theorem hides {S ζ i Z δ} (good : PrivacyFor R A S ζ i Z) (rare : rule.Rare δ) {start batch : ℕ} {Good : ISK → Prop} (few : (C₀ i).QueryBound start ∧ (C₀ i).Always (Good ·.2)) (few' : ∀ key, Good key → ∀ x w, (P₀ key x w).QueryBound batch) :
    PrivacyFor R (seededWith A rule C₀ P₀ K) S (fun q n => ζ q n + (SeedPlan.price (q + start + n * batch) n + (δ + δ))) i Z := fun q V n bound => by
  refine ⟨?_, (good q V n bound).2⟩
  let service : Service (jobs X W IVK Pf) := ⟨ISK, .sample 0 fun _ => (C₀ i).bind fun c => .done ((default : Commitment), c.1, c.2), fun key m _ => .sample 0 fun _ => (P₀ key m.1 m.2).bind fun π => .done (π, fun _ => (), key), fun key _ _ => .done (none, key)⟩
  let what : Option (jobs X W IVK Pf).Call → Ix ⊕ X × W := fun c => (c.bind (·.getLeft?)).elim (.inl i) fun c => .inr c.1
  let seen (shown : Shown (jobs X W IVK Pf)) : X × Pf := (shown.1.1, shown.2.1)
  let batchOf (x : X) (w : W) : VerifiableInference.Batch (X × W) := ⟨(x, w), []⟩
  let run : Run (jobs X W IVK Pf) ⟨fun _ _ => True, n, q, 0⟩ :=
    ⟨schedulerOf seen id batchOf Z, fun _ c => InBatch.adversaryOf seen (V c), n, fun _ _ _ => trivial, fun _ c => InBatch.bounded seen _ q 0 (bound c), le_rfl⟩
  have asks : service.AsksAtMost start batch 0 :=
    ⟨Good, fun _ => queryBound_map _ _ _ few.1, fun _ => Bits.always_bind (fun _ k => by exact k) few.2, fun _ k => ⟨fun _ _ => ⟨fun _ => queryBound_map _ _ _ (few' _ k ..), fun _ => Bits.always_then _ fun _ => k⟩, fun _ _ => ⟨trivial, k⟩⟩⟩
  have near := (derivedDrawsHide service (K.derivation what) asks (K.costs what ⟨fun _ _ => True, n, q, 0⟩ start batch)).1 run
  have real {ISK'} {B : Argument 256 Ix X W IVK ISK' Pf} (s : Service (jobs X W IVK Pf)) (key : s.State → ISK') (Ok : s.State → Prop) (h)
      (a : (s.start.run h).map (fun started => (started.2.1, key started.2.2, Ok started.2.2)) = ((B.C i).run h).map fun c => (c.1, c.2, True))
      (b : ∀ x w state, Ok state → ((s.world.batch state (batchOf x w)).run h).map (fun made => (seen made.1, key made.2, Ok made.2)) = ((B.P (key state) x w).run h).map fun π => ((x, π), key state, True)) :
      (realExp B V Z i n).run h = ((s.world.experiment run.scheduler run.adversary n).mapResult (viewOf seen id)).toCommitAndProve.run h := by
    rw [RandomizedOracleAlgorithm.run_toCommitAndProve, RandomizedOracleAlgorithm.run_mapResult]
    show ((B.C i).bind _).run h = ((s.start.bind _).run h).map _
    rw [VerifiableInference.run_bind, CommitAndProve.run_bind, PMF.map_bind]
    refine .trans (PMF.bind_map _ (fun c : IVK × ISK' => (c.1, c.2, True)) fun c : IVK × ISK' × Prop => (realLoop B Z c.2.1 (V c.1) n ⟨c.1, [], [], []⟩).run h).symm ?_
    rw [← a, PMF.bind_map]
    refine ProofService.bind_congr_support _ fun started m => (realSteps (told := id) b (V started.2.1) n ⟨started.1, started.2.1, [], [], [], []⟩ started.2.2 ?_).symm
    obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff ..).1 (a ▸ (PMF.mem_support_map_iff ..).2 ⟨started, m, rfl⟩)
    exact of_eq_true (congrArg (·.2.2) e).symm
  have plain h (e : rule.on h = h) := real (B := A) service id (fun _ => True) h
    (by rw [← starts, e]; simp only [service, SeedPlan.run_sample, PMF.bind_const, VerifiableInference.run_bind, run_done, PMF.map_bind, PMF.pure_map]; rfl)
    fun x w state _ => by
      rw [← proves, e]
      simp only [service, Service.world, bind, pure, VerifiableInference.run_bind, run_done, SeedPlan.run_sample, PMF.bind_const, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl
  let fine (m : ℕ × ℕ × ℕ × List (jobs X W IVK Pf).Call) : Prop := m.2.1 = m.1 ∧ 0 < m.1 ∧ m.2.2.1 = m.2.2.2.countP (·.isLeft) + 1
  have derived h (e : rule.on h = h) := real (B := seededWith A rule C₀ P₀ K) (service.derived (K.derivation what)) (fun s => (s.1, s.2.1.headD [])) (fun s => fine (s.2.1.length, SeedPlan.mark s.2.2)) h
    (by
      have j := congrArg (PMF.map fun r => (r.1.2.1, (r.1.2.2, r.2.1), fine r.2.2)) (SeedPlan.jobs (K := K) what h [] ((C₀ i).bind fun c => .done ((default : Commitment), c.1, c.2)) [] rfl rfl)
      rw [PMF.map_comp, PMF.map_comp, SeedPlan.job_map, PMF.map_comp] at j
      rw [made, e, PMF.map_comp]
      refine .trans ?_ (j.trans (congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext rfl (eq_true ⟨rfl, two_pos, rfl⟩)))))
      simp only [Service.derived, VerifiableInference.run_bind, run_done, PMF.map_bind, PMF.pure_map]; rfl)
    fun x w state ok => by
      have j := congrArg (PMF.map fun r => ((x, r.1.1), (r.1.2.2, r.2.1), fine r.2.2)) (SeedPlan.jobs what h state.2.1 ((P₀ state.1 x w).bind fun π => .done (π, fun _ : ℕ => (), state.1)) (.call (.inl ((x, w), [])) :: state.2.2) ok.1
        (ok.2.2.trans (List.countP_cons_of_pos rfl).symm))
      have head (s) : (state.2.1 ++ [s]).headD [] = state.2.1.headD [] := by obtain ⟨-, pos, -⟩ := ok; generalize state.2.1 = l at pos; cases l; exacts [absurd pos (lt_irrefl 0), rfl]
      rw [PMF.map_comp, PMF.map_comp, SeedPlan.job_map, PMF.map_comp, funext head] at j
      rw [shown, e, PMF.map_comp]
      refine .trans ?_ (j.trans (congrArg (PMF.map · _) (funext fun r => Prod.ext rfl (Prod.ext (Prod.ext rfl (head _)) (eq_true ⟨rfl, Nat.succ_pos _, congrArg (· + 1) (ok.2.2.trans (List.countP_cons_of_pos rfl).symm)⟩)))))
      simp only [Service.derived, Service.world, bind, pure, VerifiableInference.run_bind, run_done, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]; rfl
  refine iSup_le fun T => ?_
  have a := max_le_iff.1 ((le_iSup _ (viewOf seen id ⁻¹' T)).trans near)
  simp only [← Prob_mapResult] at a
  simp only [Prob_eq_Pr] at a
  have b := max_le_iff.1 ((le_iSup _ T).trans (good q V n bound).1)
  have c := And.intro (pr_near rare plain T) (pr_near rare (fun h e => (plain h e).symm) T)
  have d := And.intro (pr_near rare derived T) (pr_near rare (fun h e => (derived h e).symm) T)
  simp only [tsub_le_iff_right] at a b
  dsimp only
  refine max_le (tsub_le_iff_right.2 ?_) (tsub_le_iff_right.2 ?_)
  · exact d.1.trans ((add_le_add (a.1.trans (add_le_add le_rfl (c.2.trans (add_le_add b.1 le_rfl)))) le_rfl).trans_eq (by ring))
  · exact b.2.trans ((add_le_add le_rfl (c.1.trans (add_le_add (a.2.trans (add_le_add le_rfl d.2)) le_rfl))).trans_eq (by ring))
end
section
variable {n : ℕ} {K : Fin (n + 1) → Type} {A : ∀ c, Argument 256 Ix X W IVK (K c) Pf} {V : IVK → X → Pf → OracleAlgorithm 256 Bool}
theorem loop (Z c key) : ∀ U m v, realLoop (drawnOf A V) Z ⟨c, key⟩ U m v = realLoop (A c) Z key U m v
  | .halt, _, _ => by simp only [realLoop]
  | .query _ k, _, _ | .sample _ k, _, _ => by simp only [realLoop, loop Z c key (k _)]
  | .request _, 0, _ => by simp only [realLoop]
  | .request k, _ + 1, _ => by simp only [realLoop, loop Z c key (k _ _)]; rfl
theorem one (e : ℝ≥0∞) : ∑ k, PMF.uniformOfFintype (Fin (n + 1)) k * e = e := by rw [← Finset.sum_mul, ← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, one_mul]
theorem drawnComplete (same : ∀ c, (A c).V = V) (each : ∀ c, HasCompletenessError R (A c) 0) : HasCompletenessError R (drawnOf A V) 0 := fun i x w rel => by
  rw [Pr_mean (d := fun k => completenessExp (A k) i x w) fun f => ?_]
  · exact (Finset.sum_le_sum fun k _ => mul_le_mul_right (each k i x w rel) _).trans_eq (one 0)
  simp only [completenessExp, sessionExp, bind_eq, CommitAndProve.run_bind, drawnOf, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, same]
theorem drawnHides {S ζ i Z} (each : ∀ c, PrivacyFor R (A c) S ζ i Z) : PrivacyFor R (drawnOf A V) S ζ i Z := fun q U N few => by
  have real (T) := Pr_mean (c := realExp (drawnOf A V) U Z i N) (d := fun k => realExp (A k) U Z i N) (fun f => by
    simp only [realExp, bind_eq, CommitAndProve.run_bind, show (drawnOf A V).C i = .sample n _ from rfl, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, loop]) T
  refine ⟨iSup_le fun T => ?_, (each 0 q U N few).2⟩
  have k j := max_le_iff.1 ((le_iSup _ T).trans (each j q U N few).1)
  dsimp only at k ⊢
  rw [real]
  refine max_le (tsub_le_iff_right.2 ((Finset.sum_le_sum fun j _ => mul_le_mul_right (tsub_le_iff_right.1 (k j).1) _).trans_eq (one _))) (tsub_le_iff_left.2 ((one _).ge.trans ((Finset.sum_le_sum fun j _ => mul_le_mul_right (tsub_le_iff_left.1 (k j).2) _).trans_eq ?_)))
  simp only [mul_add, Finset.sum_add_distrib, one]
end
theorem costs {α β : Type} {f : α → RandomizedOracleAlgorithm β} {P Q m} (v : ∀ z, P z → (f z).QueryBound m ∧ (f z).Always Q) : ∀ {a : RandomizedOracleAlgorithm α} {n}, a.QueryBound n ∧ a.Always P → (a.bind f).QueryBound (n + m) ∧ (a.bind f).Always Q
  | .done _, _, k => ⟨ManyProofsKit.qb_mono (Nat.le_add_left ..) (v _ k.2).1, (v _ k.2).2⟩
  | .query .., 0, k => k.1.elim
  | .query .., n + 1, k => ⟨by rw [Nat.add_right_comm]; exact fun d => (costs v ⟨k.1 d, k.2 d⟩).1, fun d => (costs v ⟨k.1 d, k.2 d⟩).2⟩
  | .sample .., n, k => ⟨by cases n <;> cases m <;> exact fun d => (costs v ⟨k.1 d, k.2 d⟩).1, fun d => (costs v (n := n) ⟨by cases n <;> exact k.1 d, k.2 d⟩).2⟩
theorem eachCosts : ∀ {n} {α : Fin n → Type} {f : ∀ i, RandomizedOracleAlgorithm (α i)} {c : Fin n → ℕ}, (∀ i, (f i).QueryBound (c i)) → (RandomizedOracleAlgorithm.each f).QueryBound (∑ i, c i)
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, b => by rw [Fin.sum_univ_succ]; exact ManyProofsKit.qb_bind (b 0) fun _ => qb_done (eachCosts fun i => b i.succ) _
variable {I : Interface} {Y : Type} {n count : ℕ} {D : Counter (I.withBits Y) n X W IVK Pf} {ask : I.Ask} {piece : I.Part → ℕ → Option Y} {seat : I.Package → Option ℕ}
section
variable (s : Service I) (h : Hash)
theorem turn (σ m l) : ((s.withBits ask piece seat).batch σ m l).run (rule.on h) = (((s.underRule rule).withBits ask piece seat).batch σ m l).run h := by
  simp only [Service.withBits, Service.underRule, Ride.run_bind, run_underRule, RandomizedOracleAlgorithm.run]
theorem chain (link) : ∀ k σ, ((s.withBits ask piece seat).chain link k σ).run (rule.on h) = (((s.underRule rule).withBits ask piece seat).chain link k σ).run h
  | 0, _ => rfl
  | k + 1, σ => by simp only [Service.chain, Ride.run_bind, chain link k, RandomizedOracleAlgorithm.run]; exact congrArg (PMF.bind · _) (turn ..)
theorem commits : (D.commits (s.withBits ask piece seat)).run (rule.on h) = (D.commits ((s.underRule rule).withBits ask piece seat)).run h := by
  have e σ := (Star.each_map (fun _ => id) fun k => (chain (ask := ask) (piece := piece) (seat := seat) (rule := rule) s h (D.link k) (D.links k) σ).trans (PMF.map_id _).symm).trans (PMF.map_id _)
  simp only [Counter.commits, Ride.run_bind, e, RandomizedOracleAlgorithm.run]
  simp only [Service.withBits, Service.underRule, Ride.run_bind, run_underRule, RandomizedOracleAlgorithm.run]
end
theorem asks {s : Service I} {a b} (k : s.AsksAtMost a b 0) : ∃ Good : Counter.Key (n := n) (s.withBits ask piece seat) → Prop, let t := s.withBits ask piece seat
    ((D.commits t).QueryBound (a + (∑ k, D.links k) * b) ∧ (D.commits t).Always (Good ·.2)) ∧ ∀ key, Good key → ∀ x w, (D.proves t key x w).QueryBound b := by
  obtain ⟨In, u, v, w⟩ := k
  let t := s.withBits ask piece seat
  have step σ (y : In σ.1) m l : (t.batch σ m l).QueryBound b ∧ (t.batch σ m l).Always (In ·.2.2.1) := costs (m := 0) (fun _ y => costs (m := 0) (fun _ y => by exact ⟨trivial, y⟩) ((w _ y).2 ..)) ((w _ y).1 m l)
  have far link k : ∀ σ, In σ.1 → (t.chain link k σ).QueryBound (k * b) ∧ (t.chain link k σ).Always fun l => ∀ τ ∈ l, In τ.1 := by
    induction k with
    | zero => exact fun σ y => ⟨trivial, List.forall_mem_singleton.2 y⟩
    | succ k ih => exact fun σ y => by rw [Nat.succ_mul, Nat.add_comm (k * b)]; exact costs (fun _ z => costs (m := 0) (f := fun l => .done (σ :: l)) (Q := fun l => ∀ τ ∈ l, In τ.1) (fun _ z => ⟨trivial, List.forall_mem_cons.2 ⟨y, z⟩⟩) (ih _ z)) (step σ y link [])
  refine ⟨fun key => In key.2.1.1 ∧ ∀ k, ∀ τ ∈ key.2.2 k, In τ.1, costs (P := (In ·.2.2.1)) (fun z y => ?_) (costs (m := 0) (fun _ y => by exact ⟨trivial, y⟩) ⟨u, v⟩), fun key y x w => queryBound_map _ _ _ (step _ ?_ ..).1⟩
  · rw [Finset.sum_mul]; exact costs (m := 0) (fun _ z => by exact ⟨trivial, y, z⟩) ⟨eachCosts fun k => (far _ _ _ y).1, Bits.always_each fun k => (far _ _ _ y).2⟩
  rw [List.getD_eq_getElem?_getD]; cases e : (key.2.2 (D.kit x))[D.copy x]?; exacts [y.1, y.2 _ _ (List.mem_of_getElem? e)]
variable {s : Fin (count + 1) → Ix → Service I} {V : IVK → X → Pf → OracleAlgorithm 256 Bool} {plan : SeedPlan (Ix ⊕ X × W)}
theorem starts (i h) : (RandomizedOracleAlgorithm.sample count fun c => (D.commits ((s c i).withBits ask piece seat)).bind fun made => .done (made.1, (⟨c, i, made.2⟩ : Σ c i, Counter.Key (n := n) ((s c i).withBits ask piece seat)))).run (rule.on h) =
    ((drawnOf (D.ruled ask piece seat rule s V) V).C i).run h := congrArg (PMF.bind _) (funext fun c => by
  refine .trans ?_ (CommitAndProve.run_bind ..).symm
  erw [CommitAndProve.run_bind, RandomizedOracleAlgorithm.run_toCommitAndProve, Ride.run_bind, commits, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun _ => .symm (by exact PMF.pure_bind ..)))
theorem proved (key x w h) : (D.proves ((s key.1 key.2.1).withBits ask piece seat) key.2.2 x w).run (rule.on h) = ((drawnOf (D.ruled ask piece seat rule s V) V).P key x w).run h :=
  .trans (by simp only [Counter.proves, Ride.run_bind]; exact congrArg (PMF.bind · _) (turn ..)) (RandomizedOracleAlgorithm.run_toCommitAndProve ..).symm
theorem _root_.VerifiableInference.Counter.seeded_complete (each : ∀ c, HasCompletenessError R (D.ruled ask piece seat rule s V c) 0) : HasCompletenessError R (D.seeded ask piece seat rule s V plan) 0 :=
  complete starts proved (drawnComplete (fun _ => rfl) each)
theorem _root_.VerifiableInference.Counter.seeded_priced {S ζ i Z a b start batch δ} (rare : rule.Rare δ) (each : ∀ c, PrivacyFor R (D.ruled ask piece seat rule s V c) S ζ i Z) (few : ∀ c, (s c i).AsksAtMost a b 0)
    (small : a + (∑ k, D.links k) * b ≤ start ∧ b ≤ batch) : PrivacyFor R (D.seeded ask piece seat rule s V plan) S (fun q n => ζ q n + (SeedPlan.price (q + start + n * batch) n + (δ + δ))) i Z := by
  choose Good k using fun c => asks (D := D) (ask := ask) (piece := piece) (seat := seat) (few c)
  exact hides (K := plan) starts proved (drawnHides each) rare (Good := fun key => ∃ e : key.2.1 = i, Good key.1 (e ▸ key.2.2))
    ⟨fun c => queryBound_map _ _ _ (ManyProofsKit.qb_mono small.1 (k c).1.1), fun c => Bits.always_bind (fun _ y => by exact ⟨rfl, y⟩) (k c).1.2⟩
    (by rintro ⟨c, _, key⟩ ⟨⟨⟩, y⟩ x w; exact ManyProofsKit.qb_mono small.2 ((k c).2 key y x w))
theorem _root_.VerifiableInference.Counter.seeded_hides [Lifetime] {S ζ i Z a b} (each : ∀ c, PrivacyFor R (D.ruled ask piece seat endRule s V c) S ζ i Z) (few : ∀ c, (s c i).AsksAtMost a b 0) (small : a + (∑ k, D.links k) * b ≤ 2 ^ 73 ∧ b ≤ 2 ^ 55)
    (short : ∀ q N, ζ q N = 1 ∨ q ≤ 2 ^ 64 ∧ N ≤ Lifetime.turns) : PrivacyFor R (D.seeded ask piece seat endRule s V plan) S (KL.Final.withSeeds ζ) i Z := fun q U N bound => by
  refine (Counter.seeded_priced (plan := plan) endRule_rare each few small q U N bound).imp_left fun le => ?_
  obtain e | ⟨u, v⟩ := short q N; · exact Single.trivially.trans (e.ge.trans le_self_add)
  refine le.trans (add_le_add le_rfl ?_)
  rw [SeedPlan.price]; grw [u, v]; over_turns
end Seeded
end VerifiableInference
