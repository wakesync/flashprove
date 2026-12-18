-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BitsCores
import KL.PickedSetAt

/-! Services that are simulated by programs where the hash function has given answers: steps from one service to the next. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler Ride Prob Sealed HashCore.Hide.Twin2
open FlashProve.Compiler.Star (Program)
open Star.At (stuck)
open HashCore.ZK (ovr measurable_ovr)
variable {I : Interface} {X A B M P F α β : Type} {T : Table} {ε : ℝ≥0∞}

def mean (T : Table) (g : Hash → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ h, g (ovr T h) ∂uniformRandomOracle
/-- No event is likelier in the first run than in the second, up to the error. -/
def Under (T : Table) (a p : Hash → PMF α) (ε : ℝ≥0∞) : Prop := ∀ E, mean T (fun h => (a h).toOuterMeasure E) ≤ mean T (fun h => (p h).toOuterMeasure E) + ε
def stuckAt (T : Table) : ℝ≥0∞ := mean T (stuck.indicator 1)
theorem measurable_stuck : Measurable (stuck.indicator (1 : Hash → ℝ≥0∞)) := Given.measurable_stuck
theorem stuck_le : stuckAt (fun _ => none) ≤ 1 / 2 ^ 250 := Given.stuck_le
theorem mean_const (T c) : mean T (fun _ => c) = c := by simp [mean]
theorem mean_add {T g g'} (m : Measurable g') : mean T (fun f => g f + g' f) = mean T g + mean T g' := MeasureTheory.lintegral_add_right _ (m.comp (measurable_ovr _))

theorem Under.mono {a : Hash → PMF α} {p ε'} (k : Under T a p ε) (le : ε ≤ ε') : Under T a p ε' := fun E => (k E).trans (add_le_add le_rfl le)
theorem Under.map {a p : Hash → PMF α} {b q : Hash → PMF β} (f : α → β) (k : Under T a p ε) (real : ∀ h, b h = (a h).map f) (ideal : ∀ h, q h = (p h).map f) : Under T b q ε := fun E => by
  simpa only [real, ideal, PMF.toOuterMeasure_map_apply] using k (f ⁻¹' E)
theorem Under.ruled {a b : Hash → PMF α} {p} (same : ∀ h, endRule.on h = h → a h = b h) (k : Under T b p ε) : Under T a p (ε + stuckAt T) := fun E => by
  rw [← add_assoc]; refine le_trans ?_ (add_le_add (k E) le_rfl)
  refine le_of_le_of_eq (MeasureTheory.lintegral_mono fun h => ?_) (mean_add measurable_stuck)
  by_cases u : ovr T h ∈ stuck
  · exact le_add_left ((event_le_one ..).trans_eq (Set.indicator_of_mem u 1).symm)
  · dsimp only; rw [same _ (endRule_rare.choose_spec.2.2 _ u)]; exact le_self_add
theorem Under.near {a p q : Hash → PMF α} {δ} (k : Under T a p ε) (near : ∀ h, statisticalDistance (eventProbability (p h)) (eventProbability (q h)) ≤ δ) : Under T a q (ε + δ) := fun E => by
  rw [add_comm ε, ← add_assoc, ← mean_const T δ, ← mean_add measurable_const]
  exact (k E).trans (add_le_add (MeasureTheory.lintegral_mono fun h => tsub_le_iff_left.1 ((le_max_left ..).trans ((le_iSup _ E).trans (near _)))) le_rfl)
/-- An error of 1 says nothing. -/
theorem Under.one {a p : Hash → PMF α} (le : 1 ≤ ε) : Under T a p ε := fun E =>
  ((MeasureTheory.lintegral_mono fun h => event_le_one ..).trans (mean_const T 1).le).trans (le.trans le_add_self)

/-- A first step on both sides. -/
theorem Under.first {first : RandomizedOracleAlgorithm X} {a b : X → RandomizedOracleAlgorithm α} {n c} {l : QueryLog} (brief : first.QueryBound n)
    (each : ∀ x (l' : QueryLog), l'.length ≤ l.length + n → Under (l'.lookup ·) (a x).run (b x).run (ε + c * stuckAt (l'.lookup ·))) :
    Under (l.lookup ·) (first.bind a).run (first.bind b).run (ε + c * stuckAt (l.lookup ·)) := fun E => by
  have values (T) (a : RandomizedOracleAlgorithm α) : mean T (fun h => (a.run h).toOuterMeasure E) = eventProbability ((tabled a T).map Prod.fst) E := by
    rw [← lrun_tabled]; exact congrFun (AtStart.values_lrun T a) E
  have anew : expect (tabled first (l.lookup ·)) (fun z => ε + c * stuckAt z.2) = ε + c * stuckAt (l.lookup ·) := by
    rw [expect_add, expect_const, expect_const_mul, show expect (tabled first (l.lookup ·)) (fun z => stuckAt z.2) = stuckAt (l.lookup ·) from After.anew measurable_stuck first _]
  rw [values, values, tabled_bind, tabled_bind, PMF.map_bind, PMF.map_bind, event_bind, event_bind, ← anew, ← expect_add]
  refine expect_mono_support _ fun z m => ?_
  obtain ⟨l', le, e⟩ := short first n l brief z m
  rw [← values, ← values, e]
  exact each z.1 l' le E

def Near (T : Table) (W : World RandomizedOracleAlgorithm I) (sim : Hash → ServiceSimulator I A B) (leak : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, Under T (fun h => (W.experiment run.scheduler run.adversary run.batchCount).run h) (fun h => run.ideal (sim h) leak) ε

variable {s : Service I} {sim : Hash → ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode}

theorem Near.mono {W ε'} (k : Near T W sim leak limits ε) (le : ε ≤ ε') : Near T W sim leak limits ε' := fun run => (k run).mono le

theorem of_close {G : Program I A B} {l : QueryLog} (k : Given.Close l (G.simulatorFrom (l.lookup ·)) s leak limits ε) (sure : ∀ b, ∃ x, leak b = .pure x) :
    Near (l.lookup ·) s.world G.at leak limits ε := fun run E => by
  have := k.below (a := (real s run).toCommitAndProve) sure run id (fun _ => (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (PMF.map_id _).symm) E
  simp only [CommitAndProve.PrCoins, RandomizedOracleAlgorithm.run_toCommitAndProve, PMF.map_id] at this
  exact this

theorem Near.alike {V W : World RandomizedOracleAlgorithm I} (k : Near T W sim leak limits ε)
    (e : ∀ hash, ∃ R, Drawn.Alike (V.at hash) (W.at hash) R fun batch => limits.admits batch.mode (batch.members.map (·.1))) : Near T V sim leak limits ε := fun run => by
  refine (k run).map id (fun hash => ?_) fun _ => (PMF.map_id _).symm
  obtain ⟨R, h⟩ := e hash
  rw [PMF.map_id, World.experiment_at, World.experiment_at]
  exact h.start _ _ fun c p a b r => h.steps run.fits _ _ _ a b r

theorem Near.ruled (k : Near T s.world sim leak limits ε) : Near T (s.underRule endRule).world sim leak limits (ε + stuckAt T) := fun run => by
  refine Under.ruled (fun h e => ?_) (k run)
  simp only [Ride.run_bind, World.experiment, bind, steps_same _ e]
  rw [show (s.underRule endRule).world.start.run h = s.world.start.run h from (run_underRule ..).trans (by rw [e]; rfl)]; rfl

open Posting in
theorem Near.viaTree (zk : Near T s.world sim leak limits ε) (root : Commitment → I.Published → Posting.Tree I X) {n} (few : n ≤ limits.batches)
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) :
    Under T (fun h => (s.world.start >>= fun y => (root y.1 y.2.1).out s.world n y.2.2).run h) (fun h => ((sim h).world leak n).start >>= fun y => (root y.1 y.2.1).out ((sim h).world leak n) n y.2.2) ε := by
  simp only [← Extending.experiment_back]
  exact (zk ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩).map (back root)
    (fun _ => Extending.run_map ..) fun _ => PMF.monad_map_eq_map ..

section
open Recast
attribute [local instance] Grading.lawful
open FlashProve.Posting Extending in
theorem extended {J : Interface} (e : Extension I J) {a b c : ℕ} (few : e.AsksAtMost c) (start : ∀ c p, (e.start c p).QueryBound a) (batch : ∀ σ y, (e.batch σ y).QueryBound b)
    (part : ∀ σ i a p, (e.part σ i a p).QueryBound 0) (hides : Near T s.world sim leak { limits with queries := limits.queries + limits.batches * b + a } ε) :
    Near T (s.world.extend e) (fun h => (sim h).extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) ε := by
  intro run
  have bounded (A : Adversary J) : ∀ n v own q p s, A.Bounded q p s → (Extending.build e run.scheduler A n v own).erase.Bounded (q + n * b) p s := by
    induction A with
    | stop => exact fun _ _ _ _ _ _ _ => trivial
    | query x next ih => intro n v own q p s h; rw [Extending.build]; exact (lift_bounded (fun r : Digest × e.State => ih r.1 n _ r.2 _ _ _ (h.2 _)) _ 1 (few.query own x)).mono (q' := q + n * b) (by have := h.1; omega) le_rfl
    | sample b next ih => exact fun n v own q p s h d => ih d n _ own _ _ _ (h d)
    | nextBatch next ih =>
      rintro (_ | n) v own q p s h; · trivial
      rw [Extending.build]
      cases run.scheduler v; exacts [trivial, fun shown => (lift_bounded (fun r => ih _ n _ r.2.2 _ _ _ (h _)) _ b (batch own shown)).mono (by rw [Nat.succ_mul n]; omega) le_rfl]
    | askPart i a next ih =>
      intro n v own q p s h
      have rest y := lift_bounded (fun r => ih r.1 n { v with parts := v.parts ++ [(i, a, r.1)] } r.2 _ _ _ (h.2.2 _)) _ 0 (part own i a y)
      rw [Extending.build]
      cases e.asks own i a; exacts [(rest none).mono le_rfl (Nat.sub_le _ _), ⟨h.1, h.2.1, rest⟩]
  have near := hides { below few part run with bounded c p := (lift_bounded (fun r : J.Published × e.State => bounded _ run.batchCount { commitment := c, published := r.1 } r.2 _ _ _ (run.bounded c r.1)) _ a (start c p)).mono (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right b run.few) _) _) le_rfl }
  rw [Extending.real]
  exact near.map _ (fun _ => Extending.run_map ..) fun h => Extending.ideal (sim h) leak run.batchCount run.adversary run.bounded ..

variable {R : Recast I M P F} [Inhabited I.Package] {a b : ℕ} {admits : M → List ClientRequest → Prop}

theorem opened (few : R.Asks a b) (zk : Near T s.world sim leak { limits with queries := limits.queries + limits.batches * b + a } ε) :
    Near T (s.recast R.opened).world (fun h => (sim h).extend R.extension) leak limits ε := by
  have most : R.extension.AsksAtMost (a + b) := ⟨fun _ _ => qb_done (ManyProofsKit.qb_mono (Nat.le_add_right ..) (few.1 ..)) _, fun _ _ _ => trivial, fun _ _ => qb_done (ManyProofsKit.qb_mono (Nat.le_add_left ..) (few.2 ..)) _, fun _ _ _ _ => trivial⟩
  refine Near.alike (W := s.world.extend R.extension) (extended R.extension most (fun _ _ => qb_done (few.1 ..) _) (fun _ _ => qb_done (few.2 ..) _) (fun _ _ _ _ => trivial) zk)
    fun h => ⟨fun x (y : (R.Known × _) × s.State) => x = (y.1.1, y.1.2, y.2), fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [World.at, Service.world, Service.recast, World.extend, extension, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    exact congrArg _ (funext fun x => next _ _ _ _ rfl)
  · rintro _ ⟨σ, y⟩ x U G rfl next
    exact (PMF.pure_bind ..).trans ((next _ _ (σ, y) rfl).trans (PMF.pure_bind ..).symm)
  · rintro _ ⟨σ, y⟩ ⟨m, members⟩ U G - rfl next
    simp only [World.at, Service.world, Service.recast, World.extend, extension, bind, pure, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => .trans (congrArg (fun l => U ((m, _, l), _)) ?_) (next _ _ (_, _) rfl))
    rw [corrupted_eq ⟨m, members⟩ z.2.1]
    refine List.ext_getElem (by simp) fun j u v => ?_
    simp only [List.length_map] at u
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_map, List.getElem?_eq_getElem u]
    rfl
  · rintro _ ⟨σ, y⟩ i x U G rfl next
    simp only [World.at, Service.world, Service.recast, World.extend, extension, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, Option.elim]
    exact congrArg _ (funext fun z => next _ _ (_, _) rfl)

variable (R) in
/-- Recast.simulator, which keeps no first answers. -/
def bare (below : ServiceSimulator I A B) : ServiceSimulator (I.as M P F) A B := let S := below.extend R.extension
  { State := R.Known × S.State
    start n := (S.start n).map fun x => (x.1, R.shows x.2.1.1 x.2.1.2, x.2.1.2, x.2.2)
    query σ x := (S.query σ.2 x).map fun y => (y.1, σ.1, y.2)
    batch σ m requests told := (S.batch σ.2 (R.mode σ.1 m) requests told).map fun y => (y.1, y.2.1, σ.1, y.2.2)
    part σ i ask told := (S.part σ.2 i ask told).map fun y => (y.1, σ.1, y.2) }

theorem near_bare {told} (keeps : ∀ k m l, admits m l → limits.admits (R.mode k m) l) (blind : ∀ k (x : Batch M), leak ⟨R.mode k x.mode, x.members⟩ = told x) (few : R.Asks a b)
    (zk : Near T s.world sim leak { limits with queries := limits.queries + limits.batches * b + a } ε) :
    Near T (s.recast R).world (fun h => bare R (sim h)) told { limits with admits } ε := fun run => by
  let L (_ : Commitment) (p : I.Published × R.Known) : Lens (I.as I.Mode (I.Published × R.Known) F) M P F := ⟨R.shows p.1 p.2, R.mode p.2, fun y => (R.back y.1, y.2), fun _ x => x⟩
  have keeps' c p := show ∀ m l, admits m l → limits.admits ((L c p).mode m) l from keeps p.2
  have near := opened few zk (inner (I := I.as I.Mode (I.Published × R.Known) F) L keeps' run)
  have real := lifting (I := I.as I.Mode (I.Published × R.Known) F) L keeps' (s.recast R.opened).world (s.recast R).world (fun _ p _ τ σ => τ = σ ∧ σ.1 = p.2) (fun U G next => ?_) rfl
    (by rintro _ _ _ _ σ x U G ⟨rfl, e⟩ next; exact congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => next _ _ _ ⟨rfl, e⟩)) ?_ ?_ run
  · refine near.map _ (fun _ => by rw [real]; exact Extending.run_map ..) fun h => lifting (I := I.as I.Mode (I.Published × R.Known) F) L keeps' (((sim h).extend R.extension).world leak run.batchCount) ((bare R (sim h)).world told run.batchCount) (fun _ p _ τ σ => τ = ((p.2, σ.1), σ.2)) (fun U G next => ?_) rfl ?_ ?_ ?_ run
    · simp only [ServiceSimulator.world, bare, bind, PMF.bind_map]
      exact congrArg _ (funext fun _ => next _ _ _ _ rfl)
    · rintro _ _ _ _ _ _ U G rfl next
      simp only [ServiceSimulator.world, bare, bind, PMF.bind_map]
      exact congrArg _ (funext fun _ => next _ _ _ rfl)
    · rintro _ _ _ _ _ _ U G rfl next
      simp only [ServiceSimulator.world, bare, bind, pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, L, blind, Function.comp_def]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => .trans (by simp only [L, R.back_mode]; rfl) (next _ _ _ rfl)))
    · rintro _ _ _ _ ⟨σ, l⟩ i _ U G rfl next
      simp only [ServiceSimulator.world, bare, bind]
      cases l[i]?
      · exact (PMF.pure_bind ..).trans ((next none _ (σ, l) rfl).trans (PMF.pure_bind ..).symm)
      · simp only [PMF.bind_map]; exact congrArg _ (funext fun _ => next _ _ _ rfl)
  · simp only [Service.world, Service.recast, bind, Ride.assoc]
    exact congrArg _ (funext fun x => congrArg _ (funext fun k => next x.1 (x.2.1, k) _ (k, [], x.2.2) ⟨rfl, rfl⟩))
  · rintro _ ⟨_, _⟩ _ _ ⟨_, _⟩ _ U G ⟨rfl, rfl⟩ next
    simp only [Service.world, Service.recast, bind, pure, Ride.assoc]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => .trans (by simp only [L, R.back_mode]; rfl) (next _ _ _ ⟨rfl, rfl⟩)))
  · rintro _ _ _ _ _ _ _ U G ⟨rfl, e⟩ next
    simp only [Service.world, Service.recast, bind, Ride.assoc]
    exact congrArg _ (funext fun _ => next _ _ _ ⟨rfl, e⟩)

variable (R) in
/-- The same over a program. -/
def recasting (G : Program I A B) : Program (I.as M P F) A B where
  State := R.Known × R.extension.State × G.State
  laid σ := G.laid σ.2.2
  start := G.start.bind fun x => ((R.extension.start x.1 x.2.1).withValues (G.laid x.2.2)).bind fun y => .done (x.1, R.shows y.1.1 y.1.2, y.1.2, y.2, x.2.2)
  batch σ m requests told := (G.batch σ.2.2 (R.mode σ.1 m) requests told).bind fun x =>
    ((R.extension.batch σ.2.1 (R.mode σ.1 m, x.1, requests.zipIdx.map fun r => (r.1, x.2.1 r.2))).withValues (G.laid x.2.2)).bind fun y => .done (y.1, y.2.1, σ.1, y.2.2, x.2.2)
  part σ i ask told := (G.part σ.2.2 i ask told).bind fun x => .done (σ.2.1.2[i]?.bind fun f => x.1.map (R.part f), σ.1, σ.2.1, x.2)

omit [Inhabited I.Package] in
theorem answered_at (G : Program I A B) (h σ) : ∀ a : RandomizedOracleAlgorithm α, a.answeredBy (G.at h).query σ = ((a.withValues (G.laid σ)).run h).map (·, σ) := fun a => by
  rw [Ride.run_withValues]
  induction a with
  | done => exact Eq.symm (PMF.pure_map ..)
  | query q k ih => exact (PMF.pure_bind ..).trans (ih _)
  | sample _ k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm

omit [Inhabited I.Package] in
theorem at_eq (G : Program I A B) {h start query batch part} (a : ∀ n, G.start.run h = start n) (b : ∀ σ y, PMF.pure ((G.laid σ y).getD (h y), σ) = query σ y)
    (c : ∀ σ m l x, (G.batch σ m l x).run h = batch σ m l x) (d : ∀ σ i x y, (G.part σ i x y).run h = part σ i x y) : G.at h = ⟨G.State, start, query, batch, part⟩ := by
  rw [← funext a, ← funext₂ b, ← funext fun σ => funext₃ (c σ), ← funext fun σ => funext₃ (d σ)]; rfl

theorem recast_at (G : Program I A B) (h) : (recasting R G).at h = bare R (G.at h) := by
  refine at_eq _ (fun _ => ?_) (fun _ _ => ?_) (fun _ _ _ _ => ?_) fun _ _ _ _ => ?_ <;>
    simp only [recasting, ServiceSimulator.extend, answered_at, bind, pure, Ride.run_bind, PMF.map_bind, PMF.bind_map, PMF.pure_map, RandomizedOracleAlgorithm.run, Function.comp_def]
  exacts [rfl, by rw [Ride.run_withValues]; exact Eq.symm (PMF.pure_bind ..), rfl, congrArg _ (funext fun _ => Eq.symm (PMF.pure_bind ..))]

theorem Near.recast {G : Program I A B} {told} (keeps : ∀ k m l, admits m l → limits.admits (R.mode k m) l) (blind : ∀ k (x : Batch M), leak ⟨R.mode k x.mode, x.members⟩ = told x) (few : R.Asks a b)
    (zk : Near T s.world G.at leak { limits with queries := limits.queries + limits.batches * b + a } ε) :
    Near T (s.recast R).world (recasting R G).at told { limits with admits } ε := funext (recast_at (R := R) G) ▸ near_bare keeps blind few zk
end

/-- A first step, whose value is shown, and then the program at this value. -/
def behind (first : RandomizedOracleAlgorithm X) (G : X → Program I A B) : Program (I.also X) A B :=
  { Program.behind first G with start := first.bind fun x => (G x).start.bind fun y => .done (y.1, (y.2.1, x), ⟨x, y.2.2⟩) }

variable {first : RandomizedOracleAlgorithm X} {G : X → Program I A B} {t : X → Service I}

theorem ideal_at (G : Program I A B) (told) (run : Run I limits) (h) :
    ((G.world told).experiment run.scheduler run.adversary run.batchCount).run h = run.ideal (G.at h) fun b => .pure (told b) := by
  rw [World.experiment_at]
  refine Given.experiment_map ((G.at h).world (fun b => .pure (told b)) run.batchCount) ((G.world told).at h) id ((Ride.run_map ..).trans (Eq.symm (PMF.map_id _))) (funext fun _ => PMF.bind_pure _) (fun _ _ => (Star.run_ask ..).trans (Eq.symm ((PMF.map_comp ..).trans (PMF.pure_map ..)))) (fun σ b => ?_) (fun σ i x => ?_) ..
  · exact (Ride.run_map ..).trans (Eq.symm ((PMF.map_id _).trans (PMF.pure_bind ..)))
  · simp only [World.at, Star.Program.world, Star.Layer.world, Star.Program.layer, ServiceSimulator.world, id]; cases σ.2[i]?; exacts [Eq.symm (PMF.pure_map ..), (Ride.run_map ..).trans (Eq.symm (PMF.map_id _))]

def afterAt (first : RandomizedOracleAlgorithm X) (G : X → Program I A B) (h : Hash) : ServiceSimulator (I.also X) A B :=
  ⟨Σ c, ((G c).at h).State, fun n => (first.run h).bind fun x => (((G x).at h).start n).map fun y => (y.1, (y.2.1, x), ⟨x, y.2.2⟩), fun σ y => (((G _).at h).query σ.2 y).map fun y => (y.1, ⟨σ.1, y.2⟩),
    fun σ m l a => (((G _).at h).batch σ.2 m l a).map fun y => (y.1, y.2.1, ⟨σ.1, y.2.2⟩), fun σ k a b => (((G _).at h).part σ.2 k a b).map fun y => (y.1, ⟨σ.1, y.2⟩)⟩

theorem after_at (h) : (behind first G).at h = afterAt first G h :=
  at_eq _ (fun _ => (Ride.run_bind ..).trans (congrArg _ (funext fun _ => Ride.run_map ..))) (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ _ _ => Ride.run_map ..) fun _ _ _ _ => Ride.run_map ..

theorem ideal_after (run : Run (I.also X) limits) (h) :
    run.ideal ((behind first G).at h) leak = (first.run h).bind fun x => ((given run x).ideal ((G x).at h) leak).map (beside x) := by
  rw [after_at]
  simp only [Run.ideal, World.experiment, ServiceSimulator.world, afterAt, bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
  refine steps (W := ((G z).at h).world leak run.batchCount) (W' := (afterAt first G h).world leak run.batchCount) (Prod.map (⟨z, ·⟩) id) rfl (fun _ _ => ?_) (fun _ _ => ?_) (fun σ t _ => ?_) _ z _ _ { commitment := _, published := _ } (_, [])
  · exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
  · simp only [ServiceSimulator.world, afterAt, bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
  · obtain ⟨σ, l⟩ := σ; simp only [ServiceSimulator.world, Prod.map_apply, id]; cases l[t]?
    exacts [Eq.symm (PMF.pure_map ..), (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))]

theorem Near.after {n c} {l : QueryLog} (brief : first.QueryBound n) (sure : ∀ b, ∃ x, leak b = .pure x)
    (each : ∀ x (l' : QueryLog), l'.length ≤ l.length + n → Near (l'.lookup ·) (t x).world (G x).at leak limits (ε + c * stuckAt (l'.lookup ·))) :
    Near (I := I.also X) (l.lookup ·) (Service.after first t).world (behind first G).at leak limits (ε + c * stuckAt (l.lookup ·)) := fun run => by
  choose told e using sure; obtain rfl : leak = _ := funext e
  refine (Under.first (a := fun x => (real (t x) (given run x)).bind fun v => .done (beside x v))
    (b := fun x => (((G x).world told).experiment (given run x).scheduler (given run x).adversary (given run x).batchCount).bind fun v => .done (beside x v)) brief fun x l' le =>
    (each x l' le (given run x)).map (beside x) (fun _ => Ride.run_map ..) fun h => (Ride.run_map ..).trans (congrArg _ (ideal_at ..))).map id
    (fun h => (real_eq (first := first) (s := t) run h).trans (PMF.map_id _).symm) fun h => ?_
  rw [PMF.map_id, ideal_after, Ride.run_bind]
  exact congrArg _ (funext fun x => Eq.symm ((Ride.run_map ..).trans (congrArg _ (ideal_at ..))))

section
open FlashProve.Compiler.Bits Later OwnSlot
variable {Y C : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option Y} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}

variable (ask piece bit most) in
abbrev Shut (S : ServiceSimulator I A B) := Bits.Sealed S ask piece (fun _ => none) (fun _ => True) (fun _ => []) bit most
variable (ask piece bit most) in
/-- The program can open slot by slot, in one way at all hash functions. -/
structure Opener (G : Program I A B) where
  opens : G.State → ℕ → ℕ → C → Option (Bytes → Y × (G.State → G.State))
  sealed : ∀ h, ∃ g : Shut ask piece bit most (G.at h), g.opens = opens

theorem moved {S S' : ServiceSimulator I A B} (e : S' = S) (g : Bits.Sealed S ask piece seat ok served bit most) : ∃ g' : Bits.Sealed S' ask piece seat ok served bit most, g'.opens ≍ g.opens := by
  subst e; exact ⟨g, .rfl⟩

theorem lazily_full (h : Hash) (a : RandomizedOracleAlgorithm α) : lazily a (some <| h ·) = (a.run h).map (·, (some <| h ·)) := by
  induction a with
  | done => exact Eq.symm (PMF.pure_map ..)
  | query q k ih => exact (PMF.bind_map ..).trans ((PMF.bind_const _ (lazily (k (h q)) (some <| h ·))).trans (ih _))
  | sample _ k ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.map_bind ..).symm
theorem run_full (h : Hash) (a : RandomizedOracleAlgorithm α) : a.run h = (lazily a (some <| h ·)).map (·.1) := by rw [lazily_full, PMF.map_comp]; exact (PMF.map_id _).symm
theorem always_run {h : Hash} {a : RandomizedOracleAlgorithm α} {Q} (k : a.Always Q) : ∀ x ∈ (a.run h).support, Q x := fun x m => by
  rw [run_full] at m; obtain ⟨y, u, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact Bits.always_answered k y u

def Opener.ofLaid {G : Program I A B} (g : Laid G ask piece seat ok served bit most) (starts : g.Starts) : Opener ask piece bit most G :=
  ⟨g.opens, fun h => ⟨{ g with
    start n := (supported _).mono fun _ _ ⟨e, m⟩ => e ▸ ⟨rfl, rfl, always_run starts _ m⟩
    query y r n := .pure ⟨congrArg (Option.getD · _) (g.laid y r n), r⟩
    batch m l a r := .of ((g.batch m l a _ r).map fun _ _ k => by exact ⟨k.1, k.2.1, k.2.2.2⟩) (run_full ..) (run_full ..)
    seats _ _ _ _ _ _ _ _ := nofun
    part k b r n := .of ((g.part k b _ r n).map (g := id) fun _ _ k => by exact k.2) (run_full ..) (PMF.map_id _).symm }, rfl⟩⟩

theorem Opener.after (g : ∀ x, Opener ask piece bit most (G x)) : Nonempty (Opener (I := I.also X) ask piece bit most (behind first G)) := by
  choose u e using fun x => (g x).sealed
  let all h : Shut (I := I.also X) ask piece bit most (afterAt first G h) := Bits.Sealed.among (S := fun x => (G x).at h) (fun x => u x h) fun n =>
    .both fun z => ((u _ _).start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], z, _, _, rfl, rfl, k.2.2⟩
  refine ⟨(all default).opens, fun h => (moved (after_at h) (all h)).imp fun _ k => (eq_of_heq k).trans ?_⟩
  simp only [all, Bits.Sealed.among, e]; rfl

variable {R : Recast I M P F} [Inhabited I.Package]
def sealedBare {S : ServiceSimulator I A B} (g : Bits.Sealed S ask piece seat ok served bit most) (leaves : R.Leaves piece seat) (blank : seat default = none) :
    Bits.Sealed (bare R S) ask piece seat ok served bit most :=
  let u : Bits.Sealed (S.extend R.extension) ask piece seat ok served bit most := g.extend _ (fun σ k => k < σ.2.length) (fun _ _ => ⟨rfl, fun _ => trivial⟩)
    (fun _ _ => ⟨Star.asks_map _ (leaves.file ..).1, always_bind (fun _ k => by exact Sealed.reseated blank k) (leaves.file ..).2⟩) fun σ k => ⟨rfl, fun p => ⟨_, rfl, fun s => by
      split; exacts [by rw [List.getElem?_eq_getElem ‹_›]; cases p; exacts [rfl, congrFun (leaves.part ..) s], by rw [List.getElem?_eq_none (by omega)]; rfl]⟩⟩
  let up (m : (S.extend R.extension).State → _) (σ : (bare R S).State) : (bare R S).State := (σ.1, m σ.2)
  { opens τ k s c := raise up (u.opens τ.2 k s c)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ u.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), u.mono r x y .rfl⟩
    start n := (u.start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], by rw [k.2.1], ∅, nofun, k.2.2⟩
    query := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, H₀, v, r⟩ n; exact (u.query y r n).map fun _ _ k => ⟨k.1, rfl, H₀, v, k.2⟩
    batch := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a ⟨⟨⟩, H₀, v, r⟩; exact (u.batch _ l a r).map fun _ _ k => ⟨k.1, k.2.1, rfl, H₀, v, k.2.2⟩
    seats τ m l a fine v w := let ⟨y, w, e⟩ := (PMF.mem_support_map_iff ..).1 w; e ▸ u.seats _ _ _ _ fine y w
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b ⟨⟨⟩, H₀, v, r⟩ n
      refine .of ((u.part k b r n).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k a).1 s).trans (raise_fst ..).symm, rfl, _, v.more fun _ => .inl rfl, (k a).2⟩
    few τ k s c v := u.few τ.2 k s c (by simpa using v)
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, u.lay r w⟩ }

theorem Opener.recast {G : Program I A B} (g : Opener ask piece bit most G) (leaves : R.Leaves piece fun _ => none) :
    Nonempty (Opener (I := I.as M P F) ask piece bit most (recasting R G)) := by
  choose u e using g.sealed
  refine ⟨(sealedBare (u default) leaves rfl).opens, fun h => (moved (I := I.as M P F) (recast_at (R := R) G h) (sealedBare (u h) leaves rfl)).imp fun _ k => (eq_of_heq k).trans ?_⟩
  simp only [sealedBare, Bits.Sealed.extend, e]; rfl
end

end Proofs.Core.At
