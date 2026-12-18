-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Ahead.lean: a service that runs at the IDs and samples of public indexes hides, if it does at all fixed ones: the simulator draws them ahead and lays them. -/
import KL.AheadShift
import KL.AheadShy
import KL.Sealed
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
variable {I : Interface} {X A B : Type}
/-- The first step makes a value, which is kept; then the service at this value runs. -/
def Service.behind (first : RandomizedOracleAlgorithm X) (service : X → Service I) : Service I where
  State := Σ x, (service x).State
  start := first.bind fun x => (service x).start.bind fun y => .done (y.1, y.2.1, ⟨x, y.2.2⟩)
  batch state mode requests := ((service state.1).batch state.2 mode requests).bind fun y => .done (y.1, y.2.1, ⟨state.1, y.2.2⟩)
  part state batch ask := ((service state.1).part state.2 batch ask).bind fun y => .done (y.1, ⟨state.1, y.2⟩)
/-- It draws which simulator it is. -/
def ServiceSimulator.mixed (law : PMF X) (simulator : X → ServiceSimulator I A B) : ServiceSimulator I A B where
  State := Σ x, (simulator x).State
  start count := law.bind fun x => ((simulator x).start count).map fun y => (y.1, y.2.1, ⟨x, y.2.2⟩)
  query s input := ((simulator s.1).query s.2 input).map fun y => (y.1, ⟨s.1, y.2⟩)
  batch s mode requests told := ((simulator s.1).batch s.2 mode requests told).map fun y => (y.1, y.2.1, ⟨s.1, y.2.2⟩)
  part s batch ask told := ((simulator s.1).part s.2 batch ask told).map fun y => (y.1, ⟨s.1, y.2⟩)
end VerifiableInference
namespace FlashProve.Compiler.Ahead
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK Star
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
/-- An indexer: it grows a tree, and has answers for each sample. -/
structure Job (W : Type) where
  frame : Bytes
  grow : DA W
  root : W → Bytes
  answers : W → Bytes → Bytes
/-- ID and sample. -/
abbrev Mark : Type := Digest × Digest
abbrev Labels : Type := ℕ × ℕ → Digest
variable {W γ : Type}
def asked (x : BitString) : DA Digest := .query x .done
namespace Job
variable (J : Job W)
def sealed (w : W) (s : Digest) : Bytes := J.root w ++ digestBytes s ++ J.answers w (digestBytes s)
def stateAt (w : W) : BitString := chainInput zeros "sample3" (J.root w ++ J.frame)
def idAt (e : Digest) : BitString := hashInput 7 (J.frame ++ digestBytes e)
def run : DA (W × Mark) := do
  let w ← J.grow
  let s ← asked (cellInput (digestBytes (← asked (J.stateAt w))) (.coin 0))
  pure (w, ← asked (J.idAt (← asked (hashInput 9 (J.sealed w s)))), s)
structure Good (asks : ℕ) : Prop where
  few : J.grow.asExperimentStep.QueryBound asks
  off : ∀ h, Only h (¬ HasUse [2, 3, 7] ·) J.grow
  root : ∀ h, (J.root (J.grow.evaluate h)).length = 32
end Job
variable (L : Labels)
/-- **The indexers with states, samples and IDs that were drawn ahead**: results, digests of seals, and the answers to lay. -/
def lay : List (Job W) → ℕ → Entries → DA (List (W × Mark) × List Digest × Entries)
  | [], _, es => pure ([], [], es)
  | J :: l, k, es => do
    let w ← J.grow
    let e ← asked (hashInput 9 (J.sealed w (L (k, 1))))
    let r ← lay l (k + 1) ((J.idAt e, L (k, 2)) :: (cellInput (digestBytes (L (k, 0))) (.coin 0), L (k, 1)) :: (J.stateAt w, L (k, 0)) :: es)
    pure ((w, L (k, 2), L (k, 1)) :: r.1, e :: r.2.1, r.2.2)
def marks (k n : ℕ) : List Mark := (List.range' k n).map fun i => (L (i, 2), L (i, 1))
def box (n : ℕ) : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range 3
variable {I : Interface} {D X Ω A B : Type} [Inhabited I.Package] (jobs : D → List (Job W)) (made : D → List (W × Mark) → X) (read : I.Published → D)
def laying : Extension I (I.also X) :=
  ⟨Entries, id, fun _ p => (lay L (jobs (read p)) 0 []).asExperimentStep.bind fun r => .done ((p, made (read p) r.1), r.2.2), fun es x => ask (es.lookup x) x es,
    fun es y => .done (y.2.1, fun j => y.2.2[j]?.elim default (·.2), es), fun _ _ => some, fun es _ _ p => .done (p, es)⟩
/-- **The simulator** draws all labels, and lays them over the simulator for these. -/
def simulator (n : ℕ) (sim : Labels → ServiceSimulator I A B) : ServiceSimulator (I.also X) A B :=
  (ServiceSimulator.mixed (labLaw (box n)) fun L => (sim L).extend (laying L jobs made read)).extend (same _).remembering
variable (draw : RA Ω) (ids : Ω → DA D) (T : Ω → D → List Mark → Service I)
/-- **The service** draws, picks, makes the indexes and shows them, and runs at their IDs and samples. -/
def service : Service (I.also X) := .behind (draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => ((jobs d).mapM Job.run).asExperimentStep.bind fun r => .done (ω, d, r))
  fun z => (T z.1 z.2.1 (z.2.2.map (·.2))).also fun _ => .done (made z.2.1 z.2.2)
/-- The same at fixed ones. -/
def fixed : Service I := .behind (draw.bind fun ω => (ids ω).asExperimentStep.bind fun d => .done (ω, d)) fun z => T z.1 z.2 (marks L 0 (jobs z.2).length)

/-! ## Proofs -/

theorem no_use {l t x} (lt : t < 128) (off : ∀ u ∈ l, u < 128 ∧ u ≠ t) : ¬HasUse l (hashInput t x) := fun ⟨u, m, _, e⟩ => (off u m).2 (hashInput_inj lt (off u m).1 e).1.symm
def keyed : List (Job W) → ℕ → (List (W × Mark) → Keyed (ℕ × ℕ) γ) → Keyed (ℕ × ℕ) γ
  | [], _, κ => κ []
  | J :: l, k, κ => .lift J.grow.asExperimentStep fun w => .mark (k, 0) (J.stateAt w) fun t => .mark (k, 1) (cellInput (digestBytes t) (.coin 0)) fun s =>
    .lift (asked (hashInput 9 (J.sealed w s))).asExperimentStep fun e => .mark (k, 2) (J.idAt e) fun d => keyed l (k + 1) fun r => κ ((w, d, s) :: r)
variable {L jobs made read draw ids T} {h : Hash}
theorem keyed_plain : ∀ (l : List (Job W)) k (κ : _ → Keyed (ℕ × ℕ) γ), (keyed l k κ).plain.run h = (κ ((l.mapM Job.run).evaluate h)).plain.run h
  | [], _, _ => rfl
  | J :: l, k, κ => by
    simp only [keyed, Keyed.plain_lift, Ride.run_bind, Ride.run_step, PMF.pure_bind, Keyed.plain, RandomizedOracleAlgorithm.run, keyed_plain l, List.mapM_cons, Job.run, evaluate_bind, evaluate_pure]; rfl
theorem keyed_few {g q} : ∀ (l : List (Job W)) k (κ : _ → Keyed (ℕ × ℕ) γ), (∀ J ∈ l, J.Good g) → (∀ r, (κ r).plain.QueryBound q) → (keyed l k κ).plain.QueryBound (l.length * (g + 4) + q)
  | [], _, _, _, u => qb_mono _ (u _) (Nat.le_add_left ..)
  | J :: l, k, κ, good, u => by
    rw [keyed, Keyed.plain_lift]
    exact qb_mono _ (ManyProofsKit.qb_bind (n := l.length * (g + 4) + q + 4) (good J (.head _)).few fun _ => by intro _ _ _ _; exact keyed_few l _ _ (fun J m => good J (.tail _ m)) fun _ => u _) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem lay_few {g} : ∀ (l : List (Job W)) k es, (∀ J ∈ l, J.Good g) → (lay L l k es).asExperimentStep.QueryBound (l.length * (g + 1))
  | [], _, _, _ => trivial
  | J :: l, k, es, good => by
    refine qb_mono _ (Ride.qb_bind (q := l.length * (g + 1) + 1) (fun _ => ?_) J.grow _ (good J (.head _)).few) (by rw [List.length_cons, Nat.succ_mul]; omega)
    intro _; exact Ride.qb_bind (q := 0) (fun _ => by exact trivial) (lay L l _ _) _ (lay_few l _ _ fun J m => good J (.tail _ m))
theorem lay_facts : ∀ (l : List (Job W)) k es, let r := (lay L l k es).evaluate h
    r.1.map (·.2) = marks L k l.length ∧ r.2.1.length = l.length ∧ ∀ e ∈ r.2.1, ∃ y ∈ (lay L l k es).inputs h, ¬ HasUse [1] y ∧ h y = e
  | [], _, _ => ⟨rfl, rfl, nofun⟩
  | J :: l, k, es => by
    have inputs {α β} (x : DA α) (f : α → DA β) y : y ∈ (f (x.evaluate h)).inputs h ∨ y ∈ x.inputs h → y ∈ (x >>= f).inputs h := fun m =>
      have k := (only_bind (h := h) (ok := (· ∈ (x >>= f).inputs h)) (x := x) (f := f)).1 fun _ => id; m.elim (k.2 y) (k.1 y)
    simp only [lay, evaluate_bind, evaluate_pure, List.map_cons, List.length_cons, List.forall_mem_cons]
    obtain ⟨a, b, c⟩ := lay_facts l (k + 1) _
    refine ⟨congrArg _ a, congrArg (· + 1) b, ⟨_, inputs _ _ _ (.inl (inputs _ _ _ (.inr (.head _)))), no_use (by decide) (by decide), rfl⟩, fun e m => ?_⟩
    obtain ⟨y, u, v⟩ := c e m
    exact ⟨y, inputs _ _ _ (.inl (inputs _ _ _ (.inl (inputs _ _ _ (.inr u))))), v⟩
/-- The inputs at which an indexer with this number is answered ahead. -/
def Marked (L : Labels) (J : Job W) (k : ℕ) (y : BitString) : Prop := (∃ r, List.length r = 32 ∧ y = chainInput zeros "sample3" (r ++ J.frame)) ∨ y = cellInput (digestBytes (L (k, 0))) (.coin 0) ∨ ∃ e, y = J.idAt e
theorem three (a b c d e) : chainInput a b c ≠ cellInput d (.coin 0) ∧ cellInput d (.coin 0) ≠ hashInput 7 e ∧ chainInput a b c ≠ hashInput 7 e :=
  ⟨chain_cell _, fun v => absurd (hashInput_inj (u := 3) (by decide) (by decide) v).1 (by decide), fun v => absurd (hashInput_inj (u := 2) (by decide) (by decide) v).1 (by decide)⟩
theorem Marked.apart {J J' : Job W} {k k' y} (a : Marked L J k y) (b : Marked L J' k' y) : J.frame = J'.frame ∨ L (k, 0) = L (k', 0) := by
  have fit : Ride.Fit "sample3" := by simp [Ride.Fit]; decide
  obtain ⟨r, u, rfl⟩ | rfl | ⟨e, rfl⟩ := a <;> obtain ⟨r', u', v⟩ | v | ⟨e', v⟩ := b
  exacts [.inl (List.append_inj (chainInput_inj length_zeros length_zeros fit fit v).2.2 (u.trans u'.symm)).2, absurd v (three _ _ _ _ []).1, absurd v (three _ _ _ [] _).2.2, absurd v.symm (three _ _ _ _ []).1,
    .inr ((at_cell _ (.coin 0)).eq (by rw [v]; exact at_cell ..)), absurd v (three [] "" [] _ _).2.1, absurd v.symm (three _ _ _ [] _).2.2, absurd v.symm (three [] "" [] _ _).2.1,
    .inl (List.append_inj' (hashInput_inj (u := 7) (v := 7) (by decide) (by decide) v).2 (by simp only [length_digestBytes])).1]
attribute [local irreducible] chainInput Star.cellInput digestBytes low hashInput in
theorem low_keyed {n g ok} {f : γ → ℝ≥0∞} (lets : ∀ y, ¬ HasUse [2, 3, 7] y → ok y) (state : ∀ d, ¬ ok (chainInput zeros "sample3" d)) (cell : ∀ k < n, ¬ ok (cellInput (digestBytes (L (k, 0))) (.coin 0)))
    (apart : ∀ k < n, ∀ k' < n, L (k, 0) = L (k', 0) → k = k') : ∀ (l : List (Job W)) k es (κ : _ → Keyed (ℕ × ℕ) γ), k + l.length ≤ n → (l.map (·.frame)).Nodup → (∀ J ∈ l, J.Good g) → let r := (lay L l k es).evaluate h
    (∀ e ∈ r.2.1, ∀ x, ¬ ok (hashInput 7 (x ++ digestBytes e))) → (∀ z ∈ es, ¬ ok z.1 ∧ ∀ J ∈ l, ∀ j < n, k ≤ j → ¬ Marked L J j z.1) →
    (∀ z ∈ r.2.2, ¬ ok z.1) ∧ low (box n) L h ok f (κ r.1) r.2.2 (fun _ => True) ≤ low (box n) L h ok f (keyed l k κ) es (·.1 < k)
  | [], _, _, _, _, _, _ => fun _ old => ⟨fun z m => (old z m).1, low_mono fun _ _ => trivial⟩
  | J :: l, k, es, κ, room, nodup, good => by
    simp only [lay, evaluate_bind, evaluate_pure, List.forall_mem_cons]
    rintro ⟨id, ids⟩ old
    rw [List.length_cons] at room; rw [List.map_cons, List.nodup_cons] at nodup
    have lt : k < n := by omega
    have G := good J (.head _)
    generalize e₀ : J.grow.evaluate h = w at *
    generalize e₁ : (asked (hashInput 9 (J.sealed w (L (k, 1))))).evaluate h = e at *
    have m₀ : Marked L J k (J.stateAt w) := .inl ⟨_, e₀ ▸ G.root h, rfl⟩
    have m₁ : Marked L J k (cellInput (digestBytes (L (k, 0))) (.coin 0)) := .inr (.inl rfl)
    have m₂ : Marked L J k (J.idAt e) := .inr (.inr ⟨_, rfl⟩)
    have new {y} (m : Marked L J k y) (o : ¬ ok y) : ¬ ok y ∧ ∀ J ∈ l, ∀ j < n, k + 1 ≤ j → ¬ Marked L J j y :=
      ⟨o, fun J' u j v le m' => (m.apart m').elim (fun c => nodup.1 (c ▸ List.mem_map_of_mem u)) fun c => by have := apart _ lt _ v c; omega⟩
    have rest := low_keyed (f := f) lets state cell apart l (k + 1) _ (fun r => κ ((w, L (k, 2), L (k, 1)) :: r)) (by omega) nodup.2 (fun J m => good J (.tail _ m)) ids
      (List.forall_mem_cons.2 ⟨new m₂ (id _), List.forall_mem_cons.2 ⟨new m₁ (cell k lt), List.forall_mem_cons.2 ⟨new m₀ (state _), fun z m => ⟨(old z m).1, fun J' u j v le => (old z m).2.2 J' u j v (by omega)⟩⟩⟩⟩)
    have fresh {y} (m : Marked L J k y) z (u : z ∈ es) : z.1 ≠ y := fun c => (old z u).2.1 k lt le_rfl (c ▸ m)
    have inBox i (u : i < 3) : (k, i) ∈ box n := by simp [box, lt, u]
    refine ⟨rest.1, rest.2.trans (le_trans ?_ (low_step (fun z m => (old z m).1) _ fun y m => lets y (G.off h y m)))⟩
    rw [e₀]
    refine le_trans ?_ (low_mark (U' := fun a => a.1 < k ∨ a = (k, 0)) (inBox 0 (by decide)) (lt_irrefl _) (state _) (fresh m₀) fun _ => _root_.id)
    refine le_trans ?_ (low_mark (U' := fun a => a.1 < k ∨ a = (k, 0) ∨ a = (k, 1)) (inBox 1 (by decide)) (by simp) (cell k lt) (List.forall_mem_cons.2 ⟨(three _ _ _ _ []).1, fresh m₁⟩) (by tauto))
    refine le_trans ?_ (low_step (List.forall_mem_cons.2 ⟨cell k lt, List.forall_mem_cons.2 ⟨state _, fun z m => (old z m).1⟩⟩) _ fun y m => List.mem_singleton.1 m ▸ lets _ (no_use (by decide) (by decide)))
    rw [e₁]
    exact low_mark (inBox 2 (by decide)) (by simp) (id _) (List.forall_mem_cons.2 ⟨(three [] "" [] _ _).2.1, List.forall_mem_cons.2 ⟨(three _ _ _ [] _).2.2, fresh m₂⟩⟩)
      (by rintro _ ((c | rfl | rfl) | rfl) <;> simp; omega)
section
omit [Inhabited I.Package]
variable {first : RA X} {s : X → Service I}
theorem behind_real (sched D n) : ((Service.behind first s).world.experiment sched D n).run h = (first.bind fun x => (s x).world.experiment sched D n).run h := by
  simp only [Ride.run_bind, World.experiment_at]
  simp only [World.experiment, World.at, Service.world, Service.behind, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun i => congrArg _ (funext fun y => ?_))
  refine Links.steps_map ((s i).world.at h) ((Service.behind first s).world.at h) (⟨i, ·⟩) rfl (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun σ b => ?_) (fun _ _ _ => Ride.run_map ..) _ _ _ _ y.2.2
  simp only [World.at, Service.world, Service.behind, bind, pure, Ride.run_map, PMF.map_comp]; rfl
theorem behind_extended {J} (e : Extension I J) (sched D n) : (((Service.behind first s).world.extend e).experiment sched D n).run h = (first.bind fun x => ((s x).world.extend e).experiment sched D n).run h := by
  simp only [Ride.run_bind, World.experiment_at]
  simp only [World.experiment, World.at, World.extend, Service.world, Service.behind, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun i => congrArg _ (funext fun y => congrArg _ (funext fun z => ?_)))
  refine Links.steps_map (((s i).world.extend e).at h) (((Service.behind first s).world.extend e).at h) (fun σ => (σ.1, ⟨i, σ.2⟩)) rfl (fun _ _ => ?_) (fun σ b => ?_) (fun σ t a => ?_) _ _ _ _ (z.2, y.2.2) <;>
    simp only [World.at, World.extend, Service.world, Service.behind, bind, pure, Ride.run_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  cases e.asks σ.1 t a <;> simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
theorem mixed_ideal {law : PMF X} {sim : X → ServiceSimulator I A B} (leak sched D n) : ((ServiceSimulator.mixed law sim).world leak n).experiment sched D n = law.bind fun x => ((sim x).world leak n).experiment sched D n := by
  refine (PMF.bind_map ..).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun i => (PMF.bind_map ..).trans (.trans (congrArg _ (funext fun s => ?_)) (PMF.bind_map ..).symm))))
  refine Links.steps_map ((sim i).world leak n) ((ServiceSimulator.mixed law sim).world leak n) (fun σ => (⟨i, σ.1⟩, σ.2)) rfl (fun _ _ => (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))) (fun σ b => ?_) (fun σ k a => ?_) _ _ _ _ (s.2.2, [])
  · refine Eq.trans (congrArg (PMF.bind (leak b)) (funext fun l => ?_)) (Eq.symm (PMF.map_bind ..))
    refine Eq.trans ?_ (Eq.symm (PMF.map_bind ..))
    exact Links.bm rfl fun _ => Eq.symm (PMF.pure_map ..)
  · simp only [ServiceSimulator.world]
    cases σ.2[k]?
    exacts [Eq.symm (PMF.pure_map ..), (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))]
end
theorem laid_run {t : Service I} {ok d} (shy : Shy h ok) (timid : Timid t) (reads : ∀ y ∈ (t.start.run h).support, read y.2.1 = d) (sched D n) : let r := (lay L (jobs d) 0 []).evaluate h; (∀ z ∈ r.2.2, ¬ ok z.1) →
    ((t.world.extend (laying L jobs made read)).experiment sched D n).run h = ((t.also fun _ => .done (made d r.1)).world.experiment sched D n).run (hashWithValues (r.2.2.lookup ·) h) := by
  intro r off
  obtain ⟨start, turns⟩ := timid h ok shy
  have same {α} {a : RA α} (u : Avoids h ok a) := u.values (v := (r.2.2.lookup ·)) fun y o => lookup_none fun z m e => off z m (e ▸ o)
  simp only [World.experiment_at]
  simp only [World.experiment, World.at, World.extend, Service.world, Service.also, laying, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Ride.run_step, same start]
  refine bind_on fun y m => ?_
  rw [reads y m]
  refine Links.steps_map ((t.also fun _ => .done (made d r.1)).world.at (hashWithValues (r.2.2.lookup ·) h)) ((t.world.extend (laying L jobs made read)).at h) (fun σ => (r.2.2, σ)) rfl (fun _ _ => (Ride.run_map ..).trans ((congrArg _ (run_ask ..)).trans ((PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))))) (fun σ b => ?_) (fun σ k a => ?_) _ _ _ _ y.2.2 <;>
    simp only [World.at, World.extend, Service.world, Service.also, laying, bind, pure, Ride.run_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Option.elim, same ((turns σ).1 ..), same ((turns σ).2 ..), id]
  · refine congrArg _ (funext fun z => congrArg (fun l => PMF.pure ((b.mode, z.1, l), _)) ?_)
    rw [corrupted_eq b z.2.1]
    refine List.ext_getElem (by simp) fun j u v => ?_
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_eq_getElem v]
  · rfl
/-- What is asked of picks, indexers and services. -/
structure Fit (jobs : D → List (Job W)) (read : I.Published → D) (draw : RA Ω) (ids : Ω → DA D) (T : Ω → D → List Mark → Service I) (n g a s b : ℕ) : Prop where
  indexes : ∀ d, (jobs d).length ≤ n ∧ ((jobs d).map (·.frame)).Nodup ∧ ∀ J ∈ jobs d, J.Good g
  quiet : draw.QueryBound 0
  picks : ∀ ω, (ids ω).asExperimentStep.QueryBound a ∧ ∀ h ok, Shy h ok → Only h ok (ids ω)
  timid : ∀ ω d x, Timid (T ω d x)
  few : ∀ ω d x, (T ω d x).start.QueryBound s ∧ ∀ σ, (∀ m l, ((T ω d x).batch σ m l).QueryBound b) ∧ ∀ t y, ((T ω d x).part σ t y).QueryBound 0
  reads : ∀ h x, ∀ ω ∈ (lawOf draw).support, ∀ y ∈ ((T ω ((ids ω).evaluate h) x).start.run h).support, read y.2.1 = (ids ω).evaluate h
def error (n g a s b q turns : ℕ) : ℝ≥0∞ := let m := a + n * (g + 1); (n * n + (m * m + m * n + 4 * (a + n * (g + 4) + (s + (q + turns * b))) * n) : ℕ) * (1 / 2 ^ 256)
variable {n g a s b : ℕ} (fit : Fit jobs read draw ids T n g a s b) (small : n ≤ 2 ^ 100) {limits : Limits I.Mode}
include fit small
theorem fixed_le (run : Run (I.also X) limits) (E) : expect (labLaw (box n)) (fun L => Pr (((fixed L jobs draw ids T).world.extend (laying L jobs made read)).experiment run.scheduler run.adversary run.batchCount) E) ≤
    Pr ((service jobs made draw ids T).world.experiment run.scheduler run.adversary run.batchCount) E + error n g a s b limits.queries limits.batches := by
  let Y (V : World RA (I.also X)) := V.experiment run.scheduler run.adversary run.batchCount
  let u L ω := (ids ω).asExperimentStep.bind fun d => Y ((T ω d (marks L 0 (jobs d).length)).world.extend (laying L jobs made read))
  let rest ω d (r : List (W × Mark)) := Y ((T ω d (r.map (·.2))).also fun _ => .done (made d r)).world
  let p ω : Keyed (ℕ × ℕ) _ := .lift (ids ω).asExperimentStep fun d => keyed (jobs d) 0 fun r => .lift (rest ω d r) fun v => .done (some v)
  have left L : Pr (Y ((fixed L jobs draw ids T).world.extend (laying L jobs made read))) E = expect (lawOf draw) fun ω => Pr (u L ω) E :=
    (MeasureTheory.lintegral_congr fun h => by rw [fixed, behind_extended]; simp only [Ride.assoc]; rfl).trans (prob_quiet fit.quiet ..)
  have right : Pr (Y (service jobs made draw ids T).world) E = expect (lawOf draw) fun ω => Pr (p ω).plain (Keyed.Gives E) := by
    refine (MeasureTheory.lintegral_congr fun h => ?_).trans (prob_quiet fit.quiet (fun ω => (p ω).plain) _)
    rw [service, behind_real]
    simp only [p, Keyed.plain_lift, Ride.run_bind, Ride.run_step, PMF.pure_bind, keyed_plain, RandomizedOracleAlgorithm.run, PMF.bind_bind, Keyed.plain, event_bind]
    refine expect_congr _ fun ω => (event_eq ..).trans (expect_congr _ fun v => ?_)
    rw [event_eq, expect_pure, Keyed.gives]; rfl
  have steps {V : World RA (I.also X)} {c} (x : V.start.QueryBound c) (y : ∀ k, (V.draw k).QueryBound 0) (z : ∀ σ k, (V.query σ k).QueryBound 1) (w : ∀ σ k, (V.batch σ k).QueryBound b) (t : ∀ σ i k, (V.part σ i k).QueryBound 0) :
      (Y V).QueryBound (c + (limits.queries + limits.batches * b)) :=
    ManyProofsKit.qb_bind x fun _ => qb_mono _ (steps_bound y z w t _ _ _ _ _ _ _ (run.bounded ..)) (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.few) _)
  let Z : List (ℕ × ℕ) := (List.range n).map (·, 0)
  have len : Z.length = n := by simp [Z]
  have bad := labels_apart (B := box n) Z (by simp [Z, box]) fun _ => false
  rw [event_eq, len] at bad
  rw [funext left, right, expect_comm, ← expect_const (lawOf draw) (error ..), ← expect_add]
  refine expect_mono_support _ fun ω drawn => le_trans ?_ ((add_le_add (add_le_add (Keyed.ahead_le (B := box n) (p ω) E) le_rfl) bad).trans_eq (by rw [error, Nat.cast_add, add_mul, add_assoc, add_comm (_ * _)]))
  rw [← expect_const (labLaw (box n)) (_ * _), ← expect_add, ← expect_add]
  refine expect_mono _ fun L => ?_
  by_cases apart : ∀ x ∈ Z, (L x ≠ fun _ => false) ∧ ∀ y ∈ Z, L x = L y → x = y
  swap; · exact (FlashProve.Proof.prob_le_one ..).trans (by rw [Set.indicator_of_mem (by exact apart)]; exact le_add_self)
  have inZ k (lt : k < n) : (k, 0) ∈ Z := List.mem_map_of_mem (List.mem_range.2 lt)
  have room d c : (jobs d).length * c ≤ n * c := Nat.mul_le_mul_right _ (fit.indexes d).1
  let pre : DA (List Digest) := do pure (← lay L (jobs (← ids ω)) 0 []).2.1
  have found h : pre.evaluate h = ((lay L (jobs ((ids ω).evaluate h)) 0 []).evaluate h).2.1 := by simp only [pre, evaluate_bind, evaluate_pure]
  refine le_trans (shifted (P := HasUse [1]) (Z := Z.map L) (pre := pre) ?_ (Keyed.run_bound _ _ _ _ _ ?_) ?_ ⟨by simp [len], fun h => by rw [found, (lay_facts ..).2.1]; exact (fit.indexes _).1, small⟩ (fun h e m => ?_) fun h off off' => ?_) le_self_add
  · refine qb_mono _ (ManyProofsKit.qb_bind (n := s + n * (g + 1) + (limits.queries + limits.batches * b)) (fit.picks ω).1 fun d => steps (V := (T ω d _).world.extend (laying L jobs made read)) (ManyProofsKit.qb_bind (fit.few ..).1 fun _ => qb_done (qb_done (qb_mono _ (lay_few _ _ _ (fit.indexes _).2.2) (room ..)) _) _)
      (fun _ _ => trivial) (fun σ k => qb_done (by show (ask _ _ _).QueryBound 1; cases List.lookup k σ.1; exacts [fun _ => trivial, trivial]) _) (fun _ _ => qb_done (qb_done (((fit.few ..).2 _).1 ..) _) _) fun _ _ _ => qb_done (((fit.few ..).2 _).2 ..) _) (by simp only [mul_add]; omega)
  · rw [Keyed.plain_lift]
    refine qb_mono _ (ManyProofsKit.qb_bind (n := n * (g + 4) + (s + (limits.queries + limits.batches * b))) (fit.picks ω).1 fun d => qb_mono _ (keyed_few _ _ _ (fit.indexes d).2.2 fun r => ?_) (Nat.add_le_add_right (room ..) _)) (by omega)
    rw [Keyed.plain_lift]
    exact qb_done (steps (V := ((T ω d _).also fun _ => .done (made d r)).world) (qb_done (fit.few ..).1 _) (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => qb_done (((fit.few ..).2 _).1 ..) _) fun _ _ _ => ((fit.few ..).2 _).2 ..) _
  · exact Ride.qb_bind (fun d => Ride.qb_bind (q := 0) (fun _ => by exact trivial) (lay L (jobs d) 0 []) _ (qb_mono _ (lay_few _ _ _ (fit.indexes d).2.2) (room ..))) _ _ (fit.picks ω).1
  · obtain ⟨y, v, w⟩ := (lay_facts ..).2.2 e (found h ▸ m)
    have k := (only_bind (h := h) (ok := (· ∈ pre.inputs h)) (x := ids ω)).1 fun _ => id
    exact ⟨y, (only_bind.1 k.2).1 y v, w⟩
  rw [found] at off'
  generalize e : (ids ω).evaluate h = d at off'
  let r := (lay L (jobs d) 0 []).evaluate h
  let ok y := ¬ ((∃ x, y = chainInput zeros "sample3" x) ∨ (∃ k < n, y = cellInput (digestBytes (L (k, 0))) (.coin 0)) ∨ ∃ c ∈ r.2.1, ∃ x, y = hashInput 7 (x ++ digestBytes c))
  have lets y (o : ¬ HasUse [2, 3, 7] y) : ok y := by rintro (⟨_, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, _, rfl⟩) <;> exact o ⟨_, by decide, _, rfl⟩
  have chains {t l x} (v : List.length t = 32) (m : l ∈ innerLabels ++ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"]) : ok (chainInput t l x) := by
    have fit : ∀ a ∈ "sample3" :: (innerLabels ++ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"]), Ride.Fit a := by simp [Ride.Fit, innerLabels]; decide
    rintro (⟨_, c⟩ | ⟨_, -, c⟩ | ⟨_, -, _, c⟩); swap; exact chain_cell _ c; swap; exact (three _ _ _ [] _).2.2 c
    obtain rfl := (chainInput_inj v length_zeros (fit _ (.tail _ m)) (fit _ (.head _)) c).2.1; simp [innerLabels] at m
  have shy : Shy h ok := by
    refine ⟨fun x even => lets _ fun ⟨_, _, _, c⟩ => HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective c).symm, fun v m x => lets _ (no_use (by revert v; decide) (by revert v; decide)),
      fun _ _ m _ => chains (length_digestBytes _) (List.mem_append_left _ m), fun y v m x => ?_, fun _ m _ => chains length_zeros (List.mem_append_right _ m), fun y x => ?_, lets⟩
    · have lt : v < 128 ∧ v ≠ 2 ∧ v ≠ 7 := by revert v; decide
      rintro (⟨_, c⟩ | ⟨k, w, c⟩ | ⟨_, -, _, c⟩); exact lt.2.1 (hashInput_inj lt.1 (by decide) c).1; swap; exact lt.2.2 (hashInput_inj lt.1 (by decide) c).1
      exact off y (List.mem_map.2 ⟨_, inZ k w, CodeToy.digestBytes_injective (List.append_inj (hashInput_inj lt.1 (v := 3) (by decide) c).2 (by simp only [length_digestBytes])).1.symm⟩)
    · rintro (⟨_, c⟩ | ⟨k, w, c⟩ | ⟨z, w, _, c⟩); exact (three _ _ _ [] _).2.2 c.symm; exact (three [] "" [] _ _).2.1 c.symm
      exact off' _ ⟨1, .head _, y, rfl⟩ (CodeToy.digestBytes_injective (List.append_inj' (hashInput_inj (u := 7) (by decide) (by decide) c).2 (by simp only [length_digestBytes])).2 ▸ w)
  obtain ⟨laid, under⟩ := low_keyed (L := L) (h := h) (f := E.indicator 1) lets (fun x o => o (.inl ⟨x, rfl⟩)) (fun k lt o => o (.inr (.inl ⟨k, lt, rfl⟩))) (fun k x j y c => congrArg Prod.fst ((apart _ (inZ k x)).2 _ (inZ j y) c)) (jobs d) 0 []
    (fun r => .lift (rest ω d r) fun v => .done (some v)) (by rw [Nat.zero_add]; exact (fit.indexes d).1) (fit.indexes d).2.1 (fit.indexes d).2.2 (fun c m x o => o (.inr (.inr ⟨c, m, x, rfl⟩))) nofun
  rw [event_eq (E := Keyed.Gives E), Keyed.gives]
  refine le_trans ?_ ((low_step (es := []) (U := (·.1 < 0)) nofun _ ((fit.picks ω).2 h ok shy)).trans (low_le _ nofun nofun))
  rw [e]
  refine le_trans (le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => le_of_eq ?_) under
  simp only [u, Y, Ride.run_bind, Ride.run_step, PMF.pure_bind, e]
  rw [Keyed.run_last, expect_map, laid_run shy (fit.timid _ _ _) (e ▸ fit.reads h _ ω drawn) _ _ _ laid, event_eq, ← (lay_facts (L := L) (h := h) (jobs d) 0 []).1]; rfl
/-- **Zero knowledge at the indexes' own IDs and samples**, from that at all fixed ones. -/
theorem hides {sim : Labels → ServiceSimulator I A B} {leak ε} (zk : ∀ L, (fixed L jobs draw ids T).world.SimulatedBy (sim L) leak { limits with queries := limits.queries + (n * (g + 1) + 1) } ε) :
    ZeroKnowledgeBy (simulator jobs made read n sim) (service jobs made draw ids T) leak limits (ε + error n g a s b limits.queries limits.batches) := by
  refine remembered fun run => ?_
  have each L := extendedOnce (laying L jobs made read) (bound := n * (g + 1) + 1) ⟨fun _ _ => qb_done (qb_mono _ (lay_few _ _ _ (fit.indexes _).2.2) ((Nat.mul_le_mul_right _ (fit.indexes _).1).trans (Nat.le_succ _))) _,
    fun σ k => by show (ask _ _ _).QueryBound 1; cases List.lookup k σ; exacts [fun _ => trivial, trivial], fun _ _ => trivial, fun _ _ _ _ => trivial⟩ (fun _ _ => trivial) (fun _ _ _ _ => trivial) limits (zk L) run
  have one E : eventProbability (run.ideal (ServiceSimulator.mixed (labLaw (box n)) fun L => (sim L).extend (laying L jobs made read)) leak) E ≤
      Pr ((service jobs made draw ids T).world.experiment run.scheduler run.adversary run.batchCount) E + (ε + error n g a s b limits.queries limits.batches) := by
    rw [Run.ideal, mixed_ideal, event_bind, add_comm ε, ← add_assoc]
    refine le_trans ?_ (add_le_add (fixed_le fit small run E) le_rfl)
    rw [← expect_const (labLaw (box n)) ε, ← expect_add]
    exact expect_mono _ fun L => tsub_le_iff_left.1 ((le_max_right ..).trans ((le_iSup _ E).trans (each L)))
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 (one E))
  have whole {μ : PMF (ServiceView (I.also X))} : eventProbability μ E + eventProbability μ Eᶜ = 1 := by
    rw [event_eq, event_eq, ← expect_add]; exact (expect_congr _ fun x => by by_cases c : x ∈ E <;> simp [c]).trans (expect_const _ 1)
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (FlashProve.Proof.prob_le_one ((service jobs made draw ids T).world.experiment run.scheduler run.adversary run.batchCount) Eᶜ))).1 ?_
  rw [prob_compl, ← whole, add_assoc, add_comm (ε + _)]; exact add_le_add le_rfl (one _)
omit fit
/-- The same where nothing is picked: the first step makes the indexes, and shows them. -/
theorem hidesAfter {jobs : List (Job W)} {made : List (W × Mark) → X} {T : List Mark → Service I} {first : DA X} {t : X → Service I} (makes : ∀ h, let r := (jobs.mapM Job.run).evaluate h; first.evaluate h = made r ∧ t (made r) = T (r.map (·.2)))
    (indexes : jobs.length ≤ n ∧ (jobs.map (·.frame)).Nodup ∧ ∀ J ∈ jobs, J.Good g) (timid : ∀ x, Timid (T x))
    (few : ∀ x, (T x).start.QueryBound s ∧ ∀ σ, (∀ m l, ((T x).batch σ m l).QueryBound b) ∧ ∀ i y, ((T x).part σ i y).QueryBound 0) {sim : List Mark → ServiceSimulator I A B} {leak ε}
    (zk : ∀ x, (T x).world.SimulatedBy (sim x) leak { limits with queries := limits.queries + (n * (g + 1) + 1) } ε) :
    ZeroKnowledgeBy (simulator (fun _ : Unit => jobs) (fun _ => made) (fun _ => ()) n fun L => sim (marks L 0 jobs.length)) (Service.after first.asExperimentStep t) leak limits (ε + error n g 0 s b limits.queries limits.batches) := fun run => by
  have k := hides (a := 0) (made := fun _ => made) (draw := .done ()) (ids := fun _ => .done ()) (T := fun _ _ => T) (read := fun _ => ()) ⟨fun _ => indexes, trivial, fun _ => ⟨trivial, fun _ _ _ => nofun⟩, fun _ _ => timid, fun _ _ => few, fun _ _ _ _ _ _ => rfl⟩ small
    (sim := fun L => sim (marks L 0 jobs.length)) (fun L run => by have := zk (marks L 0 jobs.length) run; unfold VerifiableInference.Prob at this ⊢; simp only [fixed, behind_real]; exact this) run
  have e h : ((Service.after first.asExperimentStep t).world.experiment run.scheduler run.adversary run.batchCount).run h = ((service (fun _ : Unit => jobs) (fun _ => made) (.done ()) (fun _ => .done ()) fun _ _ => T).world.experiment run.scheduler run.adversary run.batchCount).run h := by
    refine Eq.trans (b := ((Service.behind first.asExperimentStep fun x => (t x).also fun _ => .done x).world.experiment run.scheduler run.adversary run.batchCount).run h) (by simp only [Service.after, Service.behind, Service.also, Ride.assoc]; rfl) ?_
    rw [service, behind_real, behind_real]
    simp only [Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, DeterministicOracleAlgorithm.evaluate, (makes h).1]
    erw [(makes h).2]
  unfold VerifiableInference.Prob at k ⊢; simp only [e]; exact k
omit small
/-- Results by indexer, of a list without repeats. -/
def spread {α : Type} (l : List (Job W)) (r : List α) (J : Job W) : Option α := r[l.dedup.idxOf J]?
theorem spread_run {l : List (Job W)} {J} (m : J ∈ l) : spread l ((l.dedup.mapM Job.run).evaluate h) J = some (J.run.evaluate h) := by
  rw [spread, evaluate_mapM, List.getElem?_map, List.getElem?_idxOf (List.mem_dedup.2 m)]; rfl
theorem spread_map {α β : Type} (l : List (Job W)) (r : List α) (f : α → β) : spread l (r.map f) = fun J => (spread l r J).map f := funext fun _ => List.getElem?_map
theorem dedup_good {l : List (Job W)} (few : l.length ≤ n) (alike : ∀ J ∈ l, ∀ J' ∈ l, J.frame = J'.frame → J = J') (good : ∀ J ∈ l, J.Good g) : l.dedup.length ≤ n ∧ (l.dedup.map (·.frame)).Nodup ∧ ∀ J ∈ l.dedup, J.Good g :=
  ⟨(List.dedup_sublist l).length_le.trans few, (List.nodup_dedup l).map_on fun J a J' b => alike J (List.mem_dedup.1 a) J' (List.mem_dedup.1 b), fun J m => good J (List.mem_dedup.1 m)⟩
theorem error_le {q turns : ℕ} (u : n ≤ 2 ^ 8) (v : a + n * (g + 4) ≤ 2 ^ 56) (w : s + (q + turns * b) ≤ 2 ^ 90) : error n g a s b q turns ≤ 1 / 2 ^ 143 := by
  have m : a + n * (g + 1) ≤ 2 ^ 56 := le_trans (by gcongr; omega) v
  refine (mul_le_mul_left (Nat.cast_le.2 (show _ ≤ 2 ^ 113 from ?_)) _).trans_eq ?_
  · grw [m, v, w, u]; norm_num
  · rw [show (2 : ℝ≥0∞) ^ 256 = 2 ^ 113 * 2 ^ 143 by rw [← pow_add], one_div, one_div, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
end FlashProve.Compiler.Ahead
