-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Wrapper.Congruence

/-! A page service that is a public post-processing of a source service inherits its zero
knowledge. The post-processing may make one hash query a batch. The implementation's adversary runs the
page's adversary and the wrapper, and the page's view is replayed from the implementation's. -/

set_option linter.dupNamespace false
noncomputable section
open scoped ENNReal
namespace Proofs.Wrapper
open Statements
variable {I : Interface} {J : VerifiableInference.Interface}

def srcRequest (r : ClientRequest) : VerifiableInference.ClientRequest := ⟨r.nonce, r.prompt, r.output⟩

structure Wrapper (J : VerifiableInference.Interface) (I : Interface) where
  State : Type
  mode : I.Mode → J.Mode
  ask : I.Ask → J.Ask
  start : J.Published → I.Published × State
  /-- What to hash. For `none`, `batch` gets the digest `fun _ => false`. -/
  input : J.BatchFile → Option BitString
  batch : State → I.Mode → J.BatchFile → Digest → I.BatchString × (J.Package → I.Package) × State
  part : State → I.Ask → J.Part → I.Answer

/-- A source service at one hash function. -/
@[reducible] def srcAtHash (T : VerifiableInference.Service J) (h : Hash) : VerifiableInference.World PMF J where
  State := T.State
  start := T.start.run h
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query s input := PMF.pure (h input, s)
  batch s b := ((T.batch s b.mode (b.members.map (·.1))).run h).map fun x =>
    ((b.mode, x.1, (b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, x.2.1 m.2)), x.2.2)
  part s k ask := (T.part s k ask).run h

theorem src_run_experiment (T : VerifiableInference.Service J) (h : Hash) (sched adv n) :
    (T.world.experiment sched adv n).run h = (srcAtHash T h).experiment sched adv n := by
  have steps (a : VerifiableInference.Adversary J) : ∀ n u (s : T.State),
      (T.world.steps sched a n u s).run h = (srcAtHash T h).steps sched a n u s := by
    induction a with
    | stop => intros; rfl
    | query i next ih =>
      intro n u s
      exact (ih _ _ _ _).trans (by simp only [VerifiableInference.World.steps, bind_is, PMF.pure_bind])
    | sample b next ih => exact fun n u s => congrArg (PMF.bind _) (funext fun x => ih x _ _ _)
    | nextBatch next ih =>
      rintro (_ | n) u s
      · rfl
      simp only [VerifiableInference.World.steps]
      cases sched u with
      | none => rfl
      | some b =>
        refine (Src.run_bind _ _ _).trans ?_
        exact congr (congrArg PMF.bind (Src.run_bind _ _ _)) (funext fun x => ih _ _ _ _)
    | askPart k ask next ih =>
      exact fun n u s => (Src.run_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun x => ih _ _ _ _))
  exact (Src.run_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => steps _ _ _ _))

namespace Wrapper
variable (W : Wrapper J I)

def srcBatch (b : Batch I.Mode) : VerifiableInference.Batch J.Mode := ⟨W.mode b.mode, b.members.map fun m => (srcRequest m.1, m.2)⟩

@[simp] theorem srcBatch_mode (b) : (W.srcBatch b).mode = W.mode b.mode := rfl
theorem srcBatch_requests (b) : (W.srcBatch b).members.map (·.1) = (b.members.map (·.1)).map srcRequest := by
  simp [srcBatch]
@[simp] theorem srcBatch_corrupted (b) : (W.srcBatch b).corrupted = b.corrupted.map srcRequest := by
  simp [srcBatch, Batch.corrupted, VerifiableInference.Batch.corrupted, List.filter_map, Function.comp_def]

/-- The digest that `batch` gets under the hash function `h`. -/
def digest (h : Hash) (file : J.BatchFile) : Digest := (W.input file).elim (fun _ => false) h

@[reducible] def service (T : VerifiableInference.Service J) : Service I where
  State := T.State × W.State
  start := (fun x => (x.1, (W.start x.2.1).1, x.2.2, (W.start x.2.1).2)) <$> .ofSrc T.start
  batch s mode requests := RandomizedAlgorithm.ofSrc (T.batch s.1 (W.mode mode) (requests.map srcRequest)) >>= fun x =>
    (fun d => let y := W.batch s.2 mode x.1 d; (y.1, fun i => y.2.1 (x.2.1 i), x.2.2, y.2.2)) <$>
      (W.input x.1).elim (.done fun _ => false) (.query · .done)
  ask s k a := (fun x => (x.1.map (W.part s.2 a), x.2, s.2)) <$> .ofSrc (T.part s.1 k (W.ask a))

theorem run_start (T h) : (W.service T).start.run h =
    (T.start.run h).map fun x => (x.1, (W.start x.2.1).1, x.2.2, (W.start x.2.1).2) := by simp

theorem run_batch (T h s mode requests) : ((W.service T).batch s mode requests).run h =
    ((T.batch s.1 (W.mode mode) (requests.map srcRequest)).run h).map fun x =>
      let y := W.batch s.2 mode x.1 (W.digest h x.1); (y.1, fun i => y.2.1 (x.2.1 i), x.2.2, y.2.2) := by
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_ofSrc, digest]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  dsimp only [Function.comp]
  cases W.input x.1 <;> rfl

theorem run_bitCheck (T h s k a) : ((W.service T).ask s k a).run h =
    ((T.part s.1 k (W.ask a)).run h).map fun x => (x.1.map (W.part s.2 a), x.2, s.2) := by simp

/-- `f` and `g` compute the implementation's leak from the page's. The state keeps each batch's mode. -/
@[reducible] def simulator {A B A' B' : Type} (sim : VerifiableInference.ServiceSimulator J A' B')
    (f : I.Mode → List ClientRequest → A → A') (g : I.Mode → B → B') : ServiceSimulator I A B where
  State := sim.State × W.State × List I.Mode
  start n := (sim.start n).map fun x => (x.1, (W.start x.2.1).1, x.2.2, (W.start x.2.1).2, [])
  query s i := (sim.query s.1 i).map fun x => (x.1, x.2, s.2)
  batch s mode requests a := (sim.batch s.1 (W.mode mode) (requests.map srcRequest) (f mode requests a)).bind fun x =>
    ((W.input x.1).elim (PMF.pure (fun _ => false, x.2.2)) (sim.query x.2.2)).map fun d =>
      let y := W.batch s.2.1 mode x.1 d.1; (y.1, fun i => y.2.1 (x.2.1 i), d.2, y.2.2, s.2.2 ++ [mode])
  ask s k a b := s.2.2[k]?.elim (PMF.pure (none, s)) fun mode =>
    (sim.part s.1 k (W.ask a) (g mode b)).map fun x => (x.1.map (W.part s.2.1 a), x.2, s.2)

/-- The implementation's limits leave room for the page's and for the wrapper's queries. -/
structure Fits (limits : Limits I.Mode) (limits' : VerifiableInference.Limits J.Mode) : Prop where
  admits : ∀ mode requests, limits.admits mode requests → limits'.admits (W.mode mode) (requests.map srcRequest)
  batches : limits.batches ≤ limits'.batches
  bitChecks : limits.asks ≤ limits'.parts
  queries : limits.queries + limits.batches ≤ limits'.queries ∨
    (∀ file, W.input file = none) ∧ limits.queries ≤ limits'.queries

def shown (s : W.State) (mode : I.Mode) (x : VerifiableInference.Shown J) (d : Digest) : Shown I × W.State :=
  let y := W.batch s mode x.2.1 d
  ((mode, y.1, x.2.2.map fun own => (⟨own.1.prompt, own.1.output, own.1.nonce⟩, y.2.1 own.2)), y.2.2)

@[reducible] def world (V : VerifiableInference.World PMF J) : World PMF I where
  State := V.State × W.State
  start := V.start.map fun x => (x.1, (W.start x.2.1).1, x.2.2, (W.start x.2.1).2)
  draw := V.draw
  query s i := (V.query s.1 i).map fun x => (x.1, x.2, s.2)
  batch s b := (V.batch s.1 (W.srcBatch b)).bind fun x =>
    ((W.input x.1.2.1).elim (PMF.pure (fun _ => false, x.2)) (V.query x.2)).map fun d =>
      ((W.shown s.2 b.mode x.1 d.1).1, d.2, (W.shown s.2 b.mode x.1 d.1).2)
  ask s k a := (V.part s.1 k (W.ask a)).map fun x => (x.1.map (W.part s.2 a), x.2, s.2)

variable (sched : ServiceView I → Option (Batch I.Mode))

def adversary : Adversary I → ℕ → ServiceView I → W.State → VerifiableInference.Adversary J
  | .stop, _, _, _ => .stop
  | .query i next, n, u, s => .query i fun x => adversary (next x) n { u with trace := u.trace ++ [(i, x)] } s
  | .sample b next, n, u, s => .sample b fun x => adversary (next x) n { u with randomSamples := u.randomSamples ++ [x.val] } s
  | .nextBatch _, 0, _, _ => .stop
  | .nextBatch next, n + 1, u, s => (sched u).elim .stop fun b => .nextBatch fun x =>
      let go d := adversary (next (W.shown s b.mode x d).1) n
        { u with batches := u.batches ++ [(W.shown s b.mode x d).1] } (W.shown s b.mode x d).2
      (W.input x.2.1).elim (go fun _ => false) (.query · go)
  | .ask k a next, n, u, s => .askPart k (W.ask a) fun x =>
      adversary (next (x.map (W.part s a))) n { u with asks := u.asks ++ [(k, a, x.map (W.part s a))] } s

def replay : Adversary I → ServiceView I → W.State → List (VerifiableInference.Shown J) → List (ℕ × J.Ask × Option J.Part) →
    Trace → List ℕ → ServiceView I
  | .stop, u, _, _, _, _, _ => u
  | .query _ next, u, s, bs, ps, qs, cs => qs.head?.elim u fun q =>
      replay (next q.2) { u with trace := u.trace ++ [q] } s bs ps qs.tail cs
  | .sample b next, u, s, bs, ps, qs, cs => cs.head?.elim u fun c =>
      replay (next (Fin.ofNat (b + 1) c)) { u with randomSamples := u.randomSamples ++ [c] } s bs ps qs cs.tail
  | .nextBatch next, u, s, bs, ps, qs, cs => bs.head?.elim u fun x => (sched u).elim u fun b =>
      let y := W.shown s b.mode x ((W.input x.2.1).elim (fun _ => false) fun _ => (qs.headD default).2)
      replay (next y.1) { u with batches := u.batches ++ [y.1] } y.2 bs.tail ps ((W.input x.2.1).elim qs fun _ => qs.tail) cs
  | .ask k a next, u, s, bs, ps, qs, cs => ps.head?.elim u fun p =>
      replay (next (p.2.2.map (W.part s a))) { u with asks := u.asks ++ [(k, a, p.2.2.map (W.part s a))] } s bs ps.tail qs cs

/-- `F` reads every continuation of the implementation's view `v` as `a` would, from `u` and `s`. -/
def Tracks (F : VerifiableInference.ServiceView J → ServiceView I) (v : VerifiableInference.ServiceView J) (a : Adversary I) (u : ServiceView I) (s : W.State) : Prop :=
  ∀ bs ps qs cs, F ⟨v.commitment, v.published, v.batches ++ bs, v.parts ++ ps, v.queryLog ++ qs, v.randomSamples ++ cs⟩ =
    W.replay sched a u s bs ps qs cs

variable {W sched} in
theorem Tracks.now {F v a u s} (t : W.Tracks sched F v a u s) : F v = u := by
  have := t [] [] [] []
  simp only [List.append_nil] at this
  exact this.trans (by cases a <;> rfl)

theorem steps_eq (V : VerifiableInference.World PMF J) (F) (a : Adversary I) : ∀ n u s v t, W.Tracks sched F v a u s →
    (W.world V).steps sched a n u (t, s) =
      (V.steps (fun v => (sched (F v)).map W.srcBatch) (W.adversary sched a n u s) n v t).map F := by
  have stop {v a u s} (k : W.Tracks sched F v a u s) : PMF.pure u = (PMF.pure v).map F := by rw [PMF.pure_map, k.now]
  induction a with
  | stop => exact fun n u s v t k => stop k
  | query i next ih =>
    intro n u s v t k
    simp only [World.steps, adversary, VerifiableInference.World.steps, bind_is, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun x => ih _ _ _ _ _ _ fun bs ps qs cs => ?_)
    simpa [replay] using k bs ps ((i, x.1) :: qs) cs
  | sample b next ih =>
    intro n u s v t k
    simp only [World.steps, adversary, VerifiableInference.World.steps, bind_is, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun x => ih _ _ _ _ _ _ fun bs ps qs cs => ?_)
    simpa [replay] using k bs ps qs (x.val :: cs)
  | ask j what next ih =>
    intro n u s v t k
    simp only [World.steps, adversary, VerifiableInference.World.steps, bind_is, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun x => ih _ _ _ _ _ _ fun bs ps qs cs => ?_)
    simpa [replay] using k bs ((j, W.ask what, x.1) :: ps) qs cs
  | nextBatch next ih =>
    rintro (_ | n) u s v t k
    · exact stop k
    simp only [World.steps, adversary]
    cases e : sched u with
    | none => exact stop k
    | some b =>
      simp only [Option.elim_some, VerifiableInference.World.steps, k.now, e, Option.map_some, bind_is, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun x => ?_)
      cases i : W.input x.1.2.1 with
      | none =>
        simp only [Option.elim_none, PMF.pure_bind]
        refine ih _ _ _ _ _ _ fun bs ps qs cs => ?_
        simpa [replay, e, i] using k (x.1 :: bs) ps qs cs
      | some input =>
        simp only [Option.elim_some, VerifiableInference.World.steps, bind_is, PMF.map_bind]
        refine congrArg _ (funext fun d => ih _ _ _ _ _ _ fun bs ps qs cs => ?_)
        simpa [replay, e, i] using k (x.1 :: bs) ps ((input, d.1) :: qs) cs

theorem bounded (a : Adversary I) : ∀ n u s q q' r r' seen, a.Bounded q r seen → r ≤ r' →
    (q + n ≤ q' ∨ (∀ file, W.input file = none) ∧ q ≤ q') → (W.adversary sched a n u s).Bounded q' r' seen := by
  induction a with
  | stop => intros; trivial
  | query i next ih =>
    intro n u s q q' r r' seen B hr hq
    have := B.1
    exact ⟨by omega, fun x => ih _ _ _ _ _ _ _ _ _ (B.2 x) hr (hq.imp (by omega) (.imp_right (by omega)))⟩
  | sample b next ih => exact fun n u s q q' r r' seen B hr hq x => ih _ _ _ _ _ _ _ _ _ (B x) hr hq
  | ask j what next ih =>
    exact fun n u s q q' r r' seen B hr hq => ⟨B.1.trans_le hr, B.2.1, fun x => ih _ _ _ _ _ _ _ _ _ (B.2.2 _) (by omega) hq⟩
  | nextBatch next ih =>
    rintro (_ | n) u s q q' r r' seen B hr hq
    · trivial
    simp only [adversary]
    cases sched u with
    | none => trivial
    | some b =>
      intro x
      dsimp only
      cases i : W.input x.2.1 with
      | none => exact ih _ _ _ _ _ _ _ _ _ (B _) hr (hq.imp_left (by omega))
      | some input =>
        have := hq.resolve_right fun h => by simp [h.1] at i
        exact ⟨by omega, fun d => ih _ _ _ _ _ _ _ _ _ (B _) hr (.inl (by omega))⟩

theorem replay_log (a : Adversary I) : ∀ u s bs ps qs cs, ∀ x ∈ (W.replay sched a u s bs ps qs cs).trace,
    x ∈ u.trace ∨ x ∈ qs := by
  induction a with
  | stop => exact fun u s bs ps qs cs x m => .inl m
  | query i next ih =>
    rintro u s bs ps (_ | ⟨q, qs⟩) cs x m
    · exact .inl m
    · simpa [or_assoc] using ih _ _ _ _ _ _ _ x m
  | sample b next ih =>
    rintro u s bs ps qs (_ | ⟨c, cs⟩) x m
    · exact .inl m
    · exact (ih _ _ _ _ _ _ _ x m :)
  | ask j what next ih =>
    rintro u s bs (_ | ⟨p, ps⟩) qs cs x m
    · exact .inl m
    · exact (ih _ _ _ _ _ _ _ x m :)
  | nextBatch next ih =>
    rintro u s (_ | ⟨y, bs⟩) ps qs cs x
    · exact .inl
    simp only [replay, List.head?_cons, Option.elim_some]
    cases sched u with
    | none => exact .inl
    | some b =>
      refine fun m => (ih _ _ _ _ _ _ _ x m :).imp_right ?_
      cases W.input y.2.1
      exacts [id, List.mem_of_mem_tail]

variable {limits : Limits I.Mode} {limits' : VerifiableInference.Limits J.Mode}

/-- The page's view, from the implementation's. -/
def view (run : Run I limits) (v : VerifiableInference.ServiceView J) : ServiceView I :=
  W.replay run.scheduler (run.adversary v.commitment (W.start v.published).1)
    { commitment := v.commitment, published := (W.start v.published).1 } (W.start v.published).2
    v.batches v.parts v.queryLog v.randomSamples

variable {W} in
def Fits.run (fits : W.Fits limits limits') (run : Run I limits) : VerifiableInference.Run J limits' where
  scheduler v := (run.scheduler (W.view run v)).map W.srcBatch
  adversary c p := W.adversary run.scheduler (run.adversary c (W.start p).1) run.batchCount
    { commitment := c, published := (W.start p).1 } (W.start p).2
  batchCount := run.batchCount
  fits v b e := by
    obtain ⟨b, m, rfl⟩ := Option.mem_map.1 e
    rw [srcBatch_requests]
    exact fits.admits _ _ (run.fits _ b m)
  bounded c p := W.bounded _ _ _ _ _ _ _ _ _ _ (run.bounded _ _) fits.bitChecks
    (fits.queries.imp_left (Nat.add_le_add_left run.few _).trans)
  few := run.few.trans fits.batches

theorem experiment_eq (fits : W.Fits limits limits') (V : VerifiableInference.World PMF J) (run : Run I limits) :
    (W.world V).experiment run.scheduler run.adversary run.batchCount =
      (V.experiment (fits.run run).scheduler (fits.run run).adversary run.batchCount).map (W.view run) := by
  simp only [World.experiment, VerifiableInference.World.experiment, bind_is, PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun x => W.steps_eq _ V (W.view run) _ _ _ _ _ _ fun _ _ _ _ => rfl)

theorem real_eq (fits : W.Fits limits limits') (T : VerifiableInference.Service J) (run : Run I limits) (h : Hash) :
    ((W.service T).world.experiment run.scheduler run.adversary run.batchCount).run h =
      ((T.world.experiment (fits.run run).scheduler (fits.run run).adversary run.batchCount).run h).map (W.view run) := by
  rw [run_experiment, src_run_experiment, ← experiment_eq]
  congr 1
  simp only [atHash, world, World.mk.injEq, heq_eq_eq, true_and]
  refine ⟨W.run_start T h, by simp only [PMF.pure_map], ?_, funext₃ (W.run_bitCheck T h)⟩
  funext s b
  erw [W.run_batch]
  rw [PMF.map_comp, PMF.bind_map, srcBatch_requests]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  dsimp only [Function.comp, digest]
  cases W.input x.1 <;>
    simp [PMF.pure_map, shown, srcBatch, List.zipIdx_map, List.filter_map, Function.comp_def, srcRequest]

variable {A B A' B' : Type} {leak : Batch I.Mode → PMF (A × B)} {leak' : VerifiableInference.Batch J.Mode → PMF (A' × B')}
  (f : I.Mode → List ClientRequest → A → A') (g : I.Mode → B → B')

theorem ideal_eq (fits : W.Fits limits limits') (sim : VerifiableInference.ServiceSimulator J A' B')
    (leaks : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) →
      leak' (W.srcBatch b) = (leak b).map fun x => (f b.mode b.corrupted x.1, g b.mode x.2)) (run : Run I limits) (N) :
    ((W.simulator sim f g).world leak N).experiment run.scheduler run.adversary run.batchCount =
      ((sim.world leak' N).experiment (fits.run run).scheduler (fits.run run).adversary run.batchCount).map (W.view run) := by
  rw [← experiment_eq]
  refine Worlds.experiment (V := (W.simulator sim f g).world leak N) (V' := W.world (sim.world leak' N))
    (R := fun _ x y => ∃ (t : sim.State) (s : W.State) (l : List (I.Mode × B)),
    x = ((t, s, l.map (·.1)), l.map (·.2)) ∧ y = ((t, l.map fun z => g z.1 z.2), s)) ⟨?_, rfl, ?_, ?_, ?_⟩ run
  · simp only [ServiceSimulator.world, VerifiableInference.ServiceSimulator.world, PMF.map_comp]
    exact .maps fun x => ⟨rfl, rfl, _, _, [], rfl, rfl⟩
  · rintro _ _ _ i ⟨t, s, l, rfl, rfl⟩
    simp only [ServiceSimulator.world, VerifiableInference.ServiceSimulator.world, PMF.map_comp]
    exact .maps fun x => ⟨rfl, _, _, l, rfl, rfl⟩
  · rintro _ _ _ b ⟨t, s, l, rfl, rfl⟩ - ad
    simp only [ServiceSimulator.world, VerifiableInference.ServiceSimulator.world, leaks b ad, bind_is, pure_is, PMF.bind_bind, PMF.bind_map,
      PMF.pure_bind, Function.comp_def, srcBatch_corrupted, srcBatch_mode]
    refine .same fun z => .same fun x => ?_
    cases W.input x.1 with
    | none =>
      simp only [Option.elim_none, PMF.pure_bind, PMF.pure_map]
      exact .pure ⟨by simp [shown, List.zipIdx_map, srcRequest], x.2.2, (W.batch s b.mode x.1 fun _ => false).2.2, l ++ [(b.mode, z.2)], by simp, by simp [shown]⟩
    | some i =>
      simp only [Option.elim_some, PMF.map_comp]
      exact .same fun d => .pure ⟨by simp [shown, List.zipIdx_map, srcRequest], d.2, (W.batch s b.mode x.1 d.1).2.2, l ++ [(b.mode, z.2)], by simp, by simp [shown]⟩
  · rintro _ _ _ k a ⟨t, s, l, rfl, rfl⟩ -
    simp only [ServiceSimulator.world, VerifiableInference.ServiceSimulator.world, List.getElem?_map]
    cases l[k]? with
    | none =>
      simp only [Option.map_none, pure_is, PMF.pure_map]
      exact .pure ⟨rfl, _, _, l, rfl, rfl⟩
    | some z =>
      simp only [Option.map_some, Option.elim_some, PMF.map_comp]
      exact .maps fun x => ⟨rfl, _, _, l, rfl, rfl⟩

/-- The implementation's zero knowledge gives the page's. -/
theorem zeroKnowledgeBy (fits : W.Fits limits limits') {sim : VerifiableInference.ServiceSimulator J A' B'} {T : VerifiableInference.Service J} {ε}
    (leaks : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) →
      leak' (W.srcBatch b) = (leak b).map fun x => (f b.mode b.corrupted x.1, g b.mode x.2))
    (z : VerifiableInference.ZeroKnowledgeBy sim T leak' limits' ε) :
    ZeroKnowledgeBy (W.simulator sim f g) (W.service T) leak limits ε := fun run => by
  obtain ⟨near, consistent⟩ := z (fits.run run)
  simp only [W.ideal_eq f g fits sim leaks, PMF.toOuterMeasure_map_apply]
  constructor
  · refine le_trans (iSup_le fun s => le_iSup_of_le (W.view run ⁻¹' s) ?_) near
    rw [prob_eq_src _ (W.real_eq fits T run), PMF.toOuterMeasure_map_apply]
    exact le_rfl
  · refine MeasureTheory.measure_mono_null (t := {v : VerifiableInference.ServiceView J | ¬ VerifiableInference.QueryLog.Consistent v.queryLog})
      (fun v bad good => bad fun i x y hx hy => good i x y ?_ ?_) consistent
    · simpa using W.replay_log _ _ _ _ _ _ _ _ _ hx
    · simpa using W.replay_log _ _ _ _ _ _ _ _ _ hy

end Wrapper
end Proofs.Wrapper
