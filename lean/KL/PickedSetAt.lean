-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetAt.lean: services and simulators that are programs (KL/StarLayer), where the hash function has given answers. The steps of KL/PickedAt and PickedMore, with no first answer kept. -/
import KL.PickedSetStep
import KL.PickedMore
import KL.PickedWide
set_option linter.ambiguousOpen false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Given
open FlashProve FlashProve.Compiler Ride Prob Sealed HashCore.Hide.Twin2 CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open FlashProve.Compiler.Star (Program)
open Star.At (stuck)
variable {I : Interface} {X A B A' B' α : Type} {l : QueryLog}
/-- Hidden, but the simulator may change an answer. -/
def Close (l : QueryLog) (sim : ServiceSimulator I A B) (s : Service I) (leak : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, statisticalDistance (ProbWithValues (l.lookup ·) (real s run)) (eventProbability (run.ideal sim leak)) ≤ ε
variable {t : Service I} {s : X → Service I} {T : ServiceSimulator I A B} {S : X → Table → ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
theorem Close.mono {ε'} (k : Close l T t leak limits ε) (le : ε ≤ ε') : Close l T t leak limits ε' := fun run => (k run).trans le
theorem Close.underRule (k : Close l T t leak limits ε) : Close l T (t.underRule endRule) leak limits (ε + stuckAt l) := fun run => by
  refine iSup_le fun E => ?_
  have same h (e : endRule.on h = h) : (real (t.underRule endRule) run).run h = (real t run).run h := by
    simp only [real, World.experiment, bind, through_run_bind]
    rw [show (t.underRule endRule).world.start.run h = t.world.start.run h from (run_underRule ..).trans (by rw [e]; rfl)]
    exact congrArg (PMF.bind _) (funext fun d => steps_same t e _ _ _ _ _)
  have a := rarely (l := l) (fun _ => event_le_one ..) (measurable_eventProbability_run _ E) fun h e => congrArg (eventProbability · E) (same h e)
  have b := rarely (l := l) (fun _ => event_le_one ..) (measurable_eventProbability_run _ E) fun h e => congrArg (eventProbability · E) (same h e).symm
  have c := max_le_iff.1 ((le_iSup _ E).trans (k run))
  refine max_le (tsub_le_iff_right.2 (le_trans a ?_)) (tsub_le_iff_right.2 ?_)
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 c.1) le_rfl
  · exact (tsub_le_iff_right.1 c.2).trans ((add_le_add le_rfl b).trans_eq (by rw [add_assoc, add_comm (stuckAt l)]; rfl))
variable {first : RandomizedOracleAlgorithm X} {n : ℕ}
theorem Close.behind {c} (few : first.QueryBound n) (a : Mix.Real first t s) (b : Mix.Ideal (first.withValues (l.lookup ·)) T fun x L => S x (joined l L))
    (each : ∀ x (l' : QueryLog), l'.length ≤ l.length + n → Close l' (S x (l'.lookup ·)) (s x) leak limits (ε + c * stuckAt l')) : Close l T t leak limits (ε + c * stuckAt l) := fun run => by
  let ρ (T : Table) := ∫⁻ h, stuck.indicator (1 : Hash → ℝ≥0∞) (HashCore.ZK.ovr T h) ∂uniformRandomOracle
  have all z (m : z ∈ (tabled first (l.lookup ·)).support) : statisticalDistance (ProbWithValues z.2 (real (s z.1) run)) (eventProbability (run.ideal (S z.1 z.2) leak)) ≤ ε + c * ρ z.2 := let ⟨l', le, e⟩ := short first n l few z m; e ▸ each z.1 l' le run
  have e : ProbWithValues (l.lookup ·) (real t run) = ProbWithValues (l.lookup ·) (first.bind fun x => real (s x) run) := funext fun E => by simp only [ProbWithValues, a _ run]
  have e' : run.ideal T leak = (tabled first (l.lookup ·)).bind fun z => run.ideal (S z.1 z.2) leak := by
    rw [b, show (l.lookup ·) = joined l fun _ => none from funext fun y => by simp [joined], ← tabled_values, PMF.bind_map]; congr; funext y; simp [joined]
  rw [e']
  erw [e, Twin2.AtStart.values_lrun, lrun_tabled, tabled_bind, PMF.map_bind]
  refine (Star.mixedAt _ (ε := fun z => ε + c * ρ z.2) fun z m => ?_).trans ?_
  · rw [← lrun_tabled]; have := all z m; rwa [Twin2.AtStart.values_lrun] at this
  · rw [expect_add, Prob.expect_const, Prob.expect_const_mul]; exact add_le_add le_rfl (mul_le_mul_right (After.anew measurable_stuck first _).le _)
open OwnSlot in
theorem Close.trimmed {T' : ServiceSimulator I A' B'} {S' : X → Table → ServiceSimulator I A' B'} {leak' Y} {p : PMF Y} {Hit δ all} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (cut) (b : Mix.Ideal first T S) (b' : Mix.Ideal first T' S')
    (zk : Close l T t leak limits ε) (shut : ∀ x L, ∀ n ≤ limits.batches, Shut (cutWorld cut ((S x L).world leak n)) ((S' x L).world leak' n) p Hit n all) :
    Close l T' (t.trimming cut) leak' limits (ε + limits.queries * (all * δ)) := fun run => by
  rw [b']
  refine (Extending.triangle _ (eventProbability (cutView cut <$> (cutRun cut run).ideal T leak)) _).trans (add_le_add ?_ ?_)
  · rw [real, show (t.trimming cut).world = cutWorld cut t.world from rfl, cut_experiment]
    exact near_mapAt _ (zk (cutRun cut run))
  · rw [b, show ∀ p : PMF _, cutView cut <$> p = p.map (cutView cut) from fun _ => rfl, PMF.map_bind]
    exact mixed _ fun z _ => by have := near (shut z.1 z.2 _ run.few) rare run.scheduler run.bounded; rw [cut_experiment] at this; exact this
open HashCore HashCore.ZK in
theorem Close.drawn {n} {sim : ServiceSimulator I A B} {services : Fin (n + 1) → Service I} (each : ∀ i, Close l sim (services i) leak limits ε) : Close l sim (KL.drawnService services) leak limits ε := fun run => by
  have e : ProbWithValues (l.lookup ·) (Sealed.real (KL.drawnService services) run) = ProbWithValues (l.lookup ·) (.sample n fun i => Sealed.real (services i) run) := funext fun E => by simp only [ProbWithValues, Sealed.real, KL.drawn_real]; rfl
  erw [e, Twin2.AtStart.values_lrun, lrun, ← PMF.bind_const (unif (Fin (n + 1))) (Run.ideal ..)]
  exact Sealed.mixed _ fun i _ => by have := each i run; rwa [Twin2.AtStart.values_lrun] at this
open Derived HashCore HashCore.ZK in
theorem Close.derived {S : Service I} (D : Derivation I.Call) {start batch part : ℕ} (few : S.AsksAtMost start batch part) {price} (costs : D.Costs { limits with queries := limits.queries + l.length } start batch part price)
    {sim : ServiceSimulator I A B} (k : Close l sim S leak limits ε) : Close l sim (S.derived D) leak limits (ε + price) := fun R => by
  have near {q Apart y δ} (keeps : D.Keeps { limits with queries := limits.queries + l.length } Apart q y) (cost : ∀ ns (xs : List BitString), ParentsFirst ns → Apart ns → xs.length ≤ Limits.allQueries { limits with queries := limits.queries + l.length } start batch part q → pr (law D ns) {z | ¬ Clean z.2 xs} ≤ δ) :
      statisticalDistance (ProbWithValues (l.lookup ·) (Sealed.real (S.derived D) R)) (ProbWithValues (l.lookup ·) (Sealed.real S R)) ≤ δ + y := by
    rw [Sealed.real, Sealed.real, ← whole_real, ← whole_forget S]
    obtain ⟨K, c, r, each⟩ := few
    have := Nat.mul_le_mul_right batch R.few
    have w : (whole S R).Few (limits.queries + R.batchCount * batch + limits.parts * part + start) R.batchCount limits.parts :=
      few_after (fun x i m le => steps_few S _ each _ _ _ _ _ _ _ i (R.bounded ..) m le) _ _ _ c r le_rfl
    refine near_derived D _ ((last_of_few D _ [] l.length _ _ _ w .start le_rfl ((Nat.zero_add _).trans_le R.few) (Nat.zero_add _).le).mono fun n c h => ?_)
    obtain ⟨k1, k2, k3, k4⟩ := keeps n h.1 h.2.2.1 h.2.2.2
    have := h.2.1
    exact ⟨fun xs e => cost _ xs k1 k2 (by simp only [Limits.allQueries]; omega), k4⟩
  refine (Extending.triangle _ _ _).trans ((add_le_add ?_ (k R)).trans_eq (add_comm ..))
  obtain ⟨_, _, ⟨keeps, le⟩ | ⟨_, _, keeps, le⟩⟩ := costs
  exacts [(near keeps fun _ _ => apart_le D).trans le, (near keeps fun _ _ => shared_le D).trans le]
theorem experiment_map (W W' : World PMF I) (φ : W.State → W'.State) (start : W'.start = W.start.map fun y => (y.1, y.2.1, φ y.2.2)) (draw : W'.draw = W.draw) (query : ∀ σ x, W'.query (φ σ) x = (W.query σ x).map fun s => (s.1, φ s.2))
    (batch : ∀ σ b, W'.batch (φ σ) b = (W.batch σ b).map fun s => (s.1, φ s.2)) (part : ∀ σ k a, W'.part (φ σ) k a = (W.part σ k a).map fun s => (s.1, φ s.2)) (sched D n) : W'.experiment sched D n = W.experiment sched D n := by
  simp only [World.experiment, bind, start, PMF.bind_map]; exact congrArg _ (funext fun y => Links.steps_map W W' φ draw query batch part ..)
/-- The program at one hash function. -/
def _root_.FlashProve.Compiler.Star.Program.at (P : Program I A B) (h : Hash) : ServiceSimulator I A B :=
  ⟨P.State, fun _ => P.start.run h, fun σ y => .pure ((P.laid σ y).getD (h y), σ), fun σ m l a => (P.batch σ m l a).run h, fun σ i x b => (P.part σ i x b).run h⟩
/-- From a service's distance to the notion's. -/
theorem Close.below {P : Program I A B} {a : CommitAndProve.OracleAlgorithm 256 α} (k : Close l (P.simulatorFrom (l.lookup ·)) t leak limits ε) (sure : ∀ b, ∃ x, leak b = .pure x) (run : Run I limits) (F : ServiceView I → α) (same : ∀ h, a.run h = ((real t run).run h).map F) :
    Below l a (fun h => (run.ideal (P.at h) leak).map F) ε := fun E => by
  choose told e using sure; obtain rfl : leak = _ := funext e
  let _ : Star.At.Given := ⟨l⟩
  have at' h : ((P.world told).experiment run.scheduler run.adversary run.batchCount).run h = run.ideal (P.at h) fun b => .pure (told b) := by
    rw [World.experiment_at]
    refine experiment_map ((P.at h).world (fun b => .pure (told b)) run.batchCount) ((P.world told).at h) id ((Ride.run_map ..).trans (Eq.symm (PMF.map_id _))) (funext fun _ => PMF.bind_pure _) (fun _ _ => (Star.run_ask ..).trans (Eq.symm ((PMF.map_comp ..).trans (PMF.pure_map ..)))) (fun σ b => ?_) (fun σ i x => ?_) ..
    · exact (Ride.run_map ..).trans (Eq.symm ((PMF.map_id _).trans (PMF.pure_bind ..)))
    · simp only [World.at, Star.Layer.world, Program.layer, ServiceSimulator.world, id]; cases σ.2[i]?; exacts [Eq.symm (PMF.pure_map ..), (Ride.run_map ..).trans (Eq.symm (PMF.map_id _))]
  have := tsub_le_iff_left.1 ((le_max_left ..).trans ((le_iSup _ (F ⁻¹' E)).trans (k run)))
  rw [show eventProbability (run.ideal (P.simulatorFrom (l.lookup ·)) _) = _ from (Star.At.Program.lazy P told run).symm, Star.At.chance_eq] at this
  simp only [CommitAndProve.PrCoins, same, Proof.prob_map, ← at']; exact this
variable (first) in
/-- A first step, and then the program at its value. -/
def _root_.FlashProve.Compiler.Star.Program.behind (P : X → Program I A B) : Program I A B where
  State := Σ x, (P x).State
  laid σ := (P σ.1).laid σ.2
  start := first.bind fun x => (P x).start.bind fun y => .done (y.1, y.2.1, ⟨x, y.2.2⟩)
  batch σ m r a := ((P σ.1).batch σ.2 m r a).bind fun y => .done (y.1, y.2.1, ⟨σ.1, y.2.2⟩)
  part σ i x b := ((P σ.1).part σ.2 i x b).bind fun y => .done (y.1, ⟨σ.1, y.2⟩)
theorem ideal_behind (P : X → Program I A B) : Mix.Ideal (first.withValues (l.lookup ·)) ((Program.behind first P).simulatorFrom (l.lookup ·)) fun x L => (P x).simulatorFrom (joined l L) := by
  refine Mix.ideal_of (fun z σ => (⟨z.1, σ.1⟩, σ.2)) (fun _ => ?_) (fun z σ y => ?_) (fun z σ m r a => (congrArg (PMF.map _) (answeredBy_map' ..)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))))
    fun z σ i x b => (congrArg (PMF.map _) (answeredBy_map' ..)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
  · have e : first.answeredBy Table.answer (l.lookup ·) = (tabled (first.withValues (l.lookup ·)) fun _ => none).map (Prod.map id (joined l)) := by
      rw [tabled_values]; exact congrArg (tabled first) (funext fun y => by simp [joined])
    refine (congrArg (PMF.map _) ((answeredBy_bind ..).trans ((congrArg (PMF.bind · _) e).trans (PMF.bind_map ..)))).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun z => ?_)))
    exact (congrArg (PMF.map _) (answeredBy_map' ..)).trans ((PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..)))
  · simp only [Program.simulatorFrom, Program.simulator, Program.behind]
    cases (P z.1).laid σ.1 y <;> simp only [Star.ask, Option.elim, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.map_bind, PMF.pure_map, Prod.map, id]
/-- Extension.remembering, which keeps nothing. -/
def _root_.VerifiableInference.Extension.forgetting {J} (extension : Extension I J) : Extension I J :=
  { extension.remembering with query := fun (log, state) input => (extension.query state input).bind fun made => .done (made.1, log, made.2) }
theorem unextended [Inhabited I.Package] (T : ServiceSimulator I A B) (leak n sched D) : ((T.extend (Star.same I).forgetting).world leak n).experiment sched D n = (T.world leak n).experiment sched D n := by
  have e : ((T.extend (Star.same I).forgetting).world leak n).start = (T.world leak n).start.map fun y => (y.1, y.2.1, (([], ()), y.2.2.1), y.2.2.2) := by
    simp only [ServiceSimulator.world, ServiceSimulator.extend, Star.same, Extension.forgetting, Extension.remembering, RandomizedOracleAlgorithm.bind, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.map_comp]; rfl
  refine experiment_map (T.world leak n) ((T.extend (Star.same I).forgetting).world leak n) (fun σ => ((([], ()), σ.1), σ.2)) e rfl (fun σ y => ?_) (fun σ b => ?_) (fun σ i x => ?_) ..
  · simp only [ServiceSimulator.world, ServiceSimulator.extend, Star.same, Extension.forgetting, Extension.remembering, RandomizedOracleAlgorithm.bind, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.bind_bind, PMF.pure_bind, map_eq_pure_bind, PMF.map_bind, PMF.pure_map, PMF.map_comp]; rfl
  · simp only [ServiceSimulator.world, ServiceSimulator.extend, Star.same, Extension.forgetting, Extension.remembering, RandomizedOracleAlgorithm.bind, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, id]
    refine congrArg _ (funext fun told => congrArg _ (funext fun y => congrArg (fun m => PMF.pure ((_, _, m), _)) (List.map_congr_left fun m k => ?_)))
    simp [List.mem_zipIdx_iff_getElem?.1 k]
  · simp only [ServiceSimulator.world, ServiceSimulator.extend, Star.same, Extension.forgetting, Extension.remembering]; cases σ.2[i]?; · exact Eq.symm (PMF.pure_map ..)
    simp only [bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, PMF.map_comp, Option.elim]; rfl
theorem ideal_same [Inhabited I.Package] {first : RandomizedOracleAlgorithm X} (b : Mix.Ideal first T S) : Mix.Ideal first T fun x L => (S x L).extend (Star.same I).forgetting := fun leak limits run =>
  (b leak limits run).trans (congrArg _ (funext fun z => (unextended ..).symm))
end VerifiableInference.Given
namespace FlashProve.Compiler.OwnSlot
open VerifiableInference Prob Later Star Function Posting Sealed
open Given (Close joined)
local notation "RA" => RandomizedOracleAlgorithm
section
variable {I : Interface} {X A B A' B' Ask Y : Type} {l : QueryLog}
theorem fewerClose {S : ServiceSimulator I A B} {s leak ε} {limits limits' : Limits I.Mode} (zk : Close l S s leak limits ε) (admits : ∀ m l, limits'.admits m l → limits.admits m l)
    (batches : limits'.batches ≤ limits.batches) (queries : limits'.queries ≤ limits.queries) (parts : limits'.parts ≤ limits.parts) : Close l S s leak limits' ε := fun run =>
  zk ⟨run.scheduler, run.adversary, run.batchCount, fun v b m => admits _ _ (run.fits v b m), fun c p => (run.bounded c p).mono queries parts, run.few.trans batches⟩
theorem treeClose {S : ServiceSimulator I A B} {s : Service I} {leak limits ε} (zk : Close l S s leak limits ε) (root : Commitment → I.Published → Posting.Tree I X) {n} (few : n ≤ limits.batches)
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) :
    statisticalDistance (ProbWithValues (l.lookup ·) (s.world.start >>= fun y => (root y.1 y.2.1).out s.world n y.2.2)) (eventProbability ((S.world leak n).start >>= fun y => (root y.1 y.2.1).out (S.world leak n) n y.2.2)) ≤ ε := by
  have near := (zk ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩)
  rw [← Extending.experiment_back, ← Extending.experiment_back]
  simp only [real, Run.ideal, statisticalDistance, ProbWithValues, Extending.run_map, eventProbability, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back root ⁻¹' event) le_rfl).trans near
theorem askedClose {first : RandomizedOracleAlgorithm X} {T : ServiceSimulator I A B} {S : X → VerifiableInference.Table → ServiceSimulator I A B} {T' : ServiceSimulator (I.asking Ask) A' B'} {S' : X → VerifiableInference.Table → ServiceSimulator (I.asking Ask) A' B'}
    {p : PMF Y} {d Hit most δ} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (single : ∀ a, eventProbability p {a} ≤ δ) {s : Service I} {leak leak' parts ε} {limits : Limits I.Mode} (ask cut) (still : s.Still) (b : Mix.Ideal first T S) (b' : Mix.Ideal first T' S')
    (zk : Close l T s leak { limits with parts := parts + limits.batches } ε) (ajar : ∀ x L n, Ajar (eagerWorld ask cut ((S x L).world leak n)) ((S' x L).world leak' n) p d Hit n most) :
    Close l T' (s.asking ask cut) leak' { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * δ)) := fun run => by
  have few : run.batchCount ≤ limits.batches := run.few
  rw [b']
  let root c u := eager ask cut run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u }
  have ok c u : (root c u).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c u).erase.Bounded limits.queries (parts + limits.batches) 0 :=
    (eager_ok ask cut run.fits _ _ { commitment := c, published := u } _ _ (run.bounded c u)).imp_right (·.mono le_rfl (Nat.add_le_add_left few _))
  let below : Run I { limits with parts := parts + limits.batches } := ⟨scheduler root, fun c p => (root c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩
  have eager' (U : ServiceSimulator I A B) : (below.ideal U leak).map (back root) = (eagerWorld ask cut (U.world leak run.batchCount)).experiment run.scheduler run.adversary run.batchCount := by
    refine (Extending.experiment_back (U.world leak run.batchCount) root run.batchCount).trans ?_
    simp only [root, eager_ideal]; exact Eq.symm ((PMF.bind_map ..).trans rfl)
  refine (Extending.triangle _ (eventProbability ((below.ideal T leak).map (back root))) _).trans (add_le_add ?_ ?_)
  · have k := treeClose zk root few ok
    rw [eager', real]
    simp only [root, eager_real ask cut still, eager_ideal] at k
    exact Eq.mp (congrArg (fun x => statisticalDistance _ (eventProbability x) ≤ ε) (PMF.bind_map ..).symm) k
  · rw [b, PMF.map_bind]
    exact mixed _ fun z _ => by rw [eager']; exact ((ajar z.1 z.2 _).near rare single _ run.bounded).trans (by gcongr)
end
section
variable {I : Interface} {A B : Type} {cut : I.Part → I.Part} {less : B → B} {most : ℕ}
def Trim.bare [Inhabited I.Package] {P : Program I A B} {part} (g : Trim P part cut less most) (fresh : Ends P.start fun y => g.Ahead [] y.2.2 y.2.2 ∧ g.shut y.2.2 = 0) (T₀ leak count all) (room : count * most ≤ all) :
    Shut (cutWorld cut (((P.simulatorFrom T₀).extend (same I).forgetting).world leak count)) (((({ P with part } : Program I A B).simulatorFrom T₀).extend (same I).forgetting).world (trimmedLeak less leak) count) (lawOf (drawBytes 32)) Hit count all where
  Ahead n z σ τ := σ.1.1 = τ.1.1 ∧ σ.1.2.2 = τ.1.2.2 ∧ τ.2 = σ.2.map less ∧ g.Ahead z σ.1.2.1 τ.1.2.1 ∧ z.length + (g.shut σ.1.2.1 + n) * most ≤ all
  few _ _ _ _ r := le_self_add.trans r.2.2.2.2
  start := by
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
    refine (supported _).bind ?_
    rintro y _ ⟨rfl, m⟩
    exact .pure ⟨rfl, rfl, rfl, rfl, rfl, (fresh _ y m).1, by simpa [(fresh _ y m).2] using room⟩
  draw := rfl
  query := by
    rintro n z ⟨⟨⟨log, _⟩, σ, T⟩, kept⟩ ⟨⟨_, τ, _⟩, _⟩ y ⟨⟨⟩, ⟨⟩, ⟨⟩, r, v⟩ u
    have e := g.laid _ _ _ y r u
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering] at e ⊢
    simp only [e, Option.elim, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, comp_def]
    obtain _ | d := P.laid τ y <;> simp only [Star.ask, Option.elim, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.bind_bind]
    exacts [.both fun _ => .pure ⟨rfl, rfl, rfl, rfl, r, v⟩, .pure ⟨rfl, rfl, rfl, rfl, r, v⟩]
  batch := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, _⟩ b
    refine ⟨0, ?_⟩
    rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, r, v⟩
    refine undrawn ?_; simp only [List.append_nil]
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, trimmedLeak, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def]
    refine .both fun told => (g.batch z σ τ b.mode b.corrupted told.1 T r).bind fun x y k => .pure ?_
    exact ⟨by rw [k.1, k.2.1], rfl, k.2.2.1, by simp, k.2.2.2.1, le_trans (by have := k.2.2.2.2; dsimp only at this ⊢; gcongr _ + ?_ * _; omega) v⟩
  part := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ i ask
    rcases e : kept'[i]? with _ | b'
    · refine ⟨0, ?_⟩
      rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, rfl, r, v⟩
      have e' : kept[i]? = none := by simpa using e
      simp only [cutWorld, ServiceSimulator.world, e, e', bind, pure, PMF.pure_bind]
      exact .of (.pure (by exact ⟨rfl, rfl, rfl, rfl, by simpa using r, by simpa using v⟩)) rfl (PMF.pure_map ..)
    obtain ⟨k, lies⟩ := g.part τ i ask b'
    refine ⟨k, ?_⟩
    rintro n z ⟨⟨_, σ, _⟩, kept⟩ ⟨⟨⟩, ⟨⟩, rfl, r, v⟩
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ e)
    simp only [cutWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, trimmedLeak, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def, e, e', Option.elim_some]
    refine .of (drawn_map (lies z σ b T rfl r) (f := fun a => (a.1.1.map cut, ((log, ()), a.1.2, a.2), kept)) (g := fun a => (a.1.1, ((log, ()), a.1.2, a.2), kept.map less)) fun x y k => ?_) rfl (by rw [PMF.bind_map]; rfl)
    exact ⟨k.1, rfl, k.2.1, rfl, k.2.2.1, by have := k.2.2.2; simp only [List.length_append, add_mul] at v ⊢; omega⟩
end
section
variable {I : Interface} {A B B' Ask : Type} {less : B → B'} {ok : A → B → Prop} {most : ℕ}
def Lazy.bare [Inhabited I.Package] {ask : I.Ask} {cut : Ask → I.Part → I.Part} {P : Program I A B} {Q} (g : Lazy P Q ask cut less ok most) {T₀}
    (fresh : Over (lazily P.start T₀) (lazily Q.start T₀) fun x y => x.1.1 = y.1.1 ∧ x.1.2.1 = y.1.2.1 ∧ x.2 = y.2 ∧ g.Ahead [] x.1.2.2 y.1.2.2)
    (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1 told.2) (count) :
    Ajar (eagerWorld ask cut (((P.simulatorFrom T₀).extend (same I).forgetting).world leak count)) (((Q.simulatorFrom T₀).extend (same (I.asking Ask)).forgetting).world (fun b => (leak b).map (Prod.map id less)) count) (lawOf (drawBytes 32)) [] Hit count most where
  Ahead n z σ τ := (σ.1.1.1 = τ.1.1 ∧ σ.1.1.2.2 = τ.1.2.2 ∧ σ.2 = σ.1.2.length ∧ τ.2 = σ.1.2.map less) ∧ (z.length = σ.2 * most ∧ σ.2 + n = count) ∧ g.Ahead (blocks most z σ.1.2) σ.1.1.2.1 τ.1.2.1
  made τ := τ.2.length * most
  long _ _ _ _ r := ⟨by rw [r.2.1.1, r.1.2.2.2, List.length_map, r.1.2.2.1], by rw [r.2.1.1, ← add_mul, r.2.1.2]⟩
  start := by
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.map_bind, PMF.pure_map, comp_def]
    exact fresh.bind fun x y k => .pure ⟨k.1, k.2.1, ⟨rfl, k.2.2.1, rfl, rfl⟩, by simp, k.2.2.2⟩
  draw := rfl
  query := by
    rintro n z ⟨⟨⟨⟨log, _⟩, σ, T⟩, kept⟩, t⟩ ⟨⟨_, τ, _⟩, _⟩ y ⟨⟨⟨⟩, ⟨⟩, w⟩, v, r⟩ u
    have e := g.laid _ _ _ y r fun h m x k => u x (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact List.mem_of_mem_drop (List.mem_of_mem_take k))
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering] at e ⊢
    simp only [e, Option.elim, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, comp_def]
    obtain _ | d := Q.laid τ y <;> simp only [Star.ask, Option.elim, bind, pure, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.bind_bind]
    exacts [.both fun _ => .pure ⟨rfl, ⟨rfl, rfl, w⟩, v, r⟩, .pure ⟨rfl, ⟨rfl, rfl, w⟩, v, r⟩]
  batch := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ b n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ ⟨⟨⟨⟩, ⟨⟩, w, w'⟩, v, r⟩
    dsimp only at w w' v r; subst w w'
    simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, PMF.bind_bind, comp_def,
      List.getElem?_concat_length, Option.elim_some, PMF.map_bind, PMF.pure_map]
    refine (supported _).bind ?_
    rintro told _ ⟨rfl, m⟩
    simp only [reread]
    have k := g.turns _ σ τ b.mode b.corrupted told.1 told.2 T (fine _ _ m) r
    rw [show (blocks most z kept).length = kept.length by simp [blocks]] at k
    refine .of (k.map (f := fun x => ((b.mode, x.1, b.corrupted.zipIdx.map fun m => (m.1, x.2.1 m.2)), (((log, ()), x.2.2.1, x.2.2.2), kept ++ [told.2]), kept.length + 1))
      (g := fun y => (((b.mode, y.1.1.1, b.corrupted.zipIdx.map fun m => (m.1, y.1.1.2.1 m.2)), ((log, ()), y.1.1.2.2, y.1.2), kept.map less ++ [less told.2]), y.2)) fun x y k new => ?_)
      (by simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl) (by simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl)
    have u := k.2 ⟨new.1, fun h m s a c => new.2 s a (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact List.mem_of_mem_drop (List.mem_of_mem_take c))⟩
    have e : blocks most (z ++ y.2) (kept ++ [told.2]) = blocks most z kept ++ [(y.2, told.2)] := by
      simp only [blocks, List.zipIdx_append, List.map_append, List.zipIdx_singleton, List.map_cons, List.map_nil, zero_add, ← v.1, List.drop_left, List.take_of_length_le k.1.le]
      refine congrArg (· ++ _) (List.map_congr_left fun x m => ?_)
      have := Nat.mul_le_mul_right most (Nat.succ_le_of_lt (List.snd_lt_of_mem_zipIdx m)); rw [Nat.succ_mul, add_zero] at this
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    exact ⟨by rw [u.1, u.2.1], ⟨rfl, u.2.2.1, by simp, by simp⟩, ⟨by rw [List.length_append, v.1, k.1, add_one_mul], by have := v.2; dsimp only; omega⟩, e ▸ u.2.2.2⟩
  part := by
    rintro ⟨⟨⟨log, _⟩, τ, T⟩, kept'⟩ i a
    rcases e : kept'[i]? with _ | b'
    · refine ⟨fun _ => False, fun _ => (none, ((log, ()), τ, T), kept'), by simp only [ServiceSimulator.world, e]; exact undrawn' .., ?_⟩
      rintro n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ y w ⟨⟨⟨⟩, ⟨⟩, c, rfl⟩, v, r⟩ lw same'
      obtain rfl : w = z := List.ext_getElem lw fun j u u' => by simpa [List.getD_eq_getElem?_getD, u, u'] using (same' j).symm
      have e' : kept[i]? = none := by simpa using e
      exact ⟨_, by simp only [eagerWorld, ServiceSimulator.world, e']; exact PMF.pure_map .., ⟨rfl, rfl, c, rfl⟩, v, r⟩
    obtain ⟨R, K, law, lies⟩ := g.part τ i a b'
    have lt := Nat.mul_le_mul_right most (Nat.succ_le_of_lt (List.getElem?_eq_some_iff.1 e).1); rw [Nat.succ_mul] at lt
    let at' (y : List Bytes) := (y.drop (i * most)).take most
    refine ⟨fun j => i * most ≤ j ∧ j < i * most + most ∧ R (j - i * most), fun y => ((K (at' y)).1, ((log, ()), (K (at' y)).2, T), kept'), ?_, ?_⟩
    · simp only [ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_map, PMF.pure_bind, comp_def, e, Option.elim_some, law T, PMF.map_comp, PMF.map_bind, PMF.pure_map]
      exact draws_block _ (show _ = i * most + (most + (kept'.length * most - (i * most + most))) by omega) fun y => ((K y).1, ((log, ()), (K y).2, T), kept')
    rintro n z ⟨⟨⟨_, σ, _⟩, kept⟩, t⟩ y w ⟨⟨⟨⟩, ⟨⟩, c, rfl⟩, v, r⟩ lw same'
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map .. ▸ e)
    dsimp only at c v r; rw [List.length_map] at lt; dsimp only at lt
    obtain ⟨p, k, d, f⟩ := lies _ σ (at' y) (at' w) (at' z) b r (blocks_get.trans (by rw [e']; rfl)) rfl (by simp only [at', List.length_take, List.length_drop]; rw [lw, v.1, c]; omega) fun j u => by
      simp only [at', block_get u, same' (i * most + j), Nat.le_add_right, Nat.add_lt_add_iff_left, u, true_and, Nat.add_sub_cancel_left]
    refine ⟨_, ?_, ⟨rfl, rfl, c, rfl⟩, ⟨lw.trans v.1, v.2⟩, Eq.mp (congrArg (g.Ahead · _ _) ?_) f⟩
    · simp only [eagerWorld, ServiceSimulator.world, ServiceSimulator.extend, Program.simulatorFrom, Program.simulator, same, Extension.forgetting, Extension.remembering, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, PMF.pure_map, e', Option.elim_some, k, d]; rfl
    refine List.ext_getElem? fun j => ?_
    by_cases u : i = j
    · subst u; rw [List.getElem?_set_self (by simpa [blocks] using (List.getElem?_eq_some_iff.1 e').1), blocks_get, e']; rfl
    rw [List.getElem?_set_ne u, blocks_get, blocks_get]
    refine congrArg (fun x => Option.map (x, ·) _) (List.ext_getElem (by simp [lw]) fun x a a' => ?_)
    have lx : x < most := by simp at a; omega
    have := same' (j * most + x)
    rw [if_neg (by rintro ⟨h₁, h₂, -⟩; exact u (by have := Nat.div_add_mod' (j * most + x) most; nlinarith [Nat.lt_of_mul_lt_mul_right (show i * most < (j + 1) * most by rw [add_one_mul]; omega), Nat.lt_of_mul_lt_mul_right (show j * most < (i + 1) * most by rw [add_one_mul]; omega)])), ← block_get lx, ← block_get lx] at this
    rwa [List.getD_eq_getElem _ _ a, List.getD_eq_getElem _ _ a'] at this
end
variable {I : Interface} [Inhabited I.Package] {X A B B' Ask : Type} {first : RA X} {l : QueryLog} {most : ℕ} {P : X → Program I A B} {s : Service I} {leak ε} {limits : Limits I.Mode}
/-- **Parts that tell less**, behind a first step. -/
theorem trimClose {part : ∀ x, (P x).State → ℕ → I.Ask → B → RA (Option I.Part × (P x).State)} {cut less} (g : ∀ x, Trim (P x) (part x) cut less most) (fresh : ∀ x, Ends (P x).start fun y => (g x).Ahead [] y.2.2 y.2.2 ∧ (g x).shut y.2.2 = 0) (zk : Close l ((Program.behind first P).simulatorFrom (l.lookup ·)) s leak limits ε) :
    Close l ((Program.behind first fun x => { P x with part := part x }).simulatorFrom (l.lookup ·)) (s.trimming cut) (trimmedLeak less leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  Given.Close.trimmed hit_rare _ (Given.ideal_same (Given.ideal_behind _)) (Given.ideal_same (Given.ideal_behind _)) zk fun x L n le => (g x).bare (fresh x) _ leak n _ (Nat.mul_le_mul_right _ le)
/-- **Parts at their ask**, behind a first step. -/
theorem lazyClose {ask : I.Ask} {cut : Ask → I.Part → I.Part} {less : B → Ask → B'} {ok parts} {Q : X → Program (I.asking Ask) A (Ask → B')} (g : ∀ x, Lazy (P x) (Q x) ask cut less ok most) (fresh : ∀ x, (g x).Starts) (still : s.Still) (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1 told.2)
    (zk : Close l ((Program.behind first P).simulatorFrom (l.lookup ·)) s leak { limits with parts := parts + limits.batches } ε) :
    Close l ((Program.behind first Q).simulatorFrom (l.lookup ·)) (s.asking ask cut) (fun b => (leak b).map (Prod.map id less)) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  haveI : Inhabited (I.asking Ask).Package := ‹_›
  askedClose hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) ask cut still (Given.ideal_same (Given.ideal_behind _)) (Given.ideal_same (Given.ideal_behind _)) zk fun x L n => (g x).bare (fresh x _) leak fine n
end FlashProve.Compiler.OwnSlot
