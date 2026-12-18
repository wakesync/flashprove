-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/GradingLift.lean: what holds in every run and zero knowledge carry over from the labelled service to the grading
service (FaceProof/Grading), and zero knowledge carries over to a simulator that is told less, if what it was told is read off it.
The batches that the grading service's limits admit hold clean requests alone (Carrier.CleanWithin), and labelled they are
admitted by the labelled service's limits, with the same counts (Labels.Keeps).
-/
import FaceProof.Grading

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace FlashProve.Grading
open VerifiableInference
variable {I : Interface} {Label AtBatch AtPart AtBatch' AtPart' : Type}

/-! ## Tools: the trees form a lawful monad, and a map laid on both worlds does not grow their distance -/

theorem bindAssoc {α β γ : Type} : ∀ (first : RandomizedOracleAlgorithm α) (second : α → RandomizedOracleAlgorithm β)
    (third : β → RandomizedOracleAlgorithm γ), (first.bind second).bind third = first.bind fun result => (second result).bind third
  | .done _, _, _ => rfl
  | .query input next, second, third => congrArg (RandomizedOracleAlgorithm.query input) (funext fun answer => bindAssoc (next answer) second third)
  | .sample bound next, second, third => congrArg (RandomizedOracleAlgorithm.sample bound) (funext fun draw => bindAssoc (next draw) second third)

/-- The trees are a lawful monad (here under a name of this file, used locally). -/
theorem lawful : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _
  (id_map := fun {_} x => by
    show x.bind .done = x
    induction x with
    | done _ => rfl
    | query x k ih => exact congrArg _ (funext ih)
    | sample b k ih => exact congrArg _ (funext ih))
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bindAssoc)

attribute [local instance] lawful

theorem run_map {α β : Type} (hash : Hash) (f : α → β) :
    ∀ algorithm : RandomizedOracleAlgorithm α, (f <$> algorithm).run hash = (algorithm.run hash).map f
  | .done result => (PMF.pure_map f result).symm
  | .query input next => run_map hash f (next (hash input))
  | .sample bound next => by
      show (PMF.uniformOfFintype (Fin (bound + 1))).bind (fun draw => (f <$> next draw).run hash)
        = ((PMF.uniformOfFintype (Fin (bound + 1))).bind fun draw => (next draw).run hash).map f
      rw [PMF.map_bind]
      exact congrArg _ (funext fun draw => run_map hash f (next draw))

theorem probability_map {α β : Type} (distribution : PMF α) (f : α → β) (event : Set β) :
    eventProbability (distribution.map f) event = eventProbability distribution (f ⁻¹' event) :=
  PMF.toOuterMeasure_map_apply f distribution event

/-- **The distance between an experiment and a distribution does not grow when one map is laid on both.** -/
theorem distance_images_le {α β : Type} (experiment : RandomizedOracleAlgorithm α) (distribution : PMF α) (f : α → β) :
    statisticalDistance (Prob (f <$> experiment)) (eventProbability (distribution.map f))
      ≤ statisticalDistance (Prob experiment) (eventProbability distribution) := by
  have real : Prob (f <$> experiment) = fun event => Prob experiment (f ⁻¹' event) := funext fun event => by
    unfold Prob
    refine MeasureTheory.lintegral_congr fun hash => ?_
    rw [run_map, probability_map]
  have simulated : eventProbability (distribution.map f) = fun event => eventProbability distribution (f ⁻¹' event) :=
    funext (probability_map distribution f)
  rw [real, simulated]
  exact iSup_le fun event =>
    le_iSup (fun e : Set α => max (Prob experiment e - eventProbability distribution e)
      (eventProbability distribution e - Prob experiment e)) (f ⁻¹' event)

/-! ## Lists -/

theorem corrupted_batch {Mode : Type} (labels : Labels Mode Label) (b : Batch Mode) :
    (labels.batch b).corrupted = b.corrupted.map (labels.tag b.mode) := by
  simp only [Batch.corrupted, Labels.batch, List.filter_map, List.map_map]
  rfl

theorem zipWith_write {Mode : Type} (labels : Labels Mode Label) (mode : Mode) :
    ∀ requests : List ClientRequest,
      List.zipWith (labels.write mode) (requests.map (labels.label mode)) requests = requests.map (labels.tag mode)
  | [] => rfl
  | _ :: rest => congrArg _ (zipWith_write labels mode rest)

theorem unwrite_tag {Mode : Type} (labels : Labels Mode Label) (mode : Mode) (request : ClientRequest)
    (clean : labels.Clean mode request) : labels.unwrite mode (labels.tag mode request) = request :=
  labels.unwrite_write mode _ _ (labels.takes mode request clean) clean

/-! ## Steps -/

section
variable {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (carrier : Carrier I.Mode Label)
  (relabel : Batch I.Mode → Batch I.Mode) (wbatch : W.State → Batch I.Mode → m (Shown I × W.State))
  (sch : ServiceView I → Option (Batch I.Mode))

/-- **The grading world's steps are the labelled world's, with the labels read off**, if each batch that the scheduler forms is
shown as the labelled batch, read off. -/
theorem steps_untag (relate : ∀ v b, sch v = some b → ∀ σ,
      wbatch σ b = (fun r => (carrier.untagShown r.1, r.2)) <$> W.batch σ (relabel b)) :
    ∀ (adv : Adversary I) (n : ℕ) (u : ServiceView I) (σ : W.State),
      ({ W with batch := wbatch } : World m I).steps sch adv n (carrier.untagView u) σ =
        carrier.untagView <$> W.steps (fun u => (sch (carrier.untagView u)).map relabel) (carrier.adversary adv) n u σ := by
  intro adv
  induction adv with
  | stop => intro n u σ; simp only [World.steps, Carrier.adversary, map_pure]
  | query x next ih =>
    intro n u σ
    simp only [World.steps, Carrier.adversary, map_bind]
    exact bind_congr fun r => ih r.1 n { u with queryLog := u.queryLog ++ [(x, r.1)] } r.2
  | sample b next ih =>
    intro n u σ
    simp only [World.steps, Carrier.adversary, map_bind]
    exact bind_congr fun d => ih d n { u with randomSamples := u.randomSamples ++ [d.val] } σ
  | askPart i a next ih =>
    intro n u σ
    simp only [World.steps, Carrier.adversary, map_bind]
    exact bind_congr fun r => ih r.1 n { u with parts := u.parts ++ [(i, a, r.1)] } r.2
  | nextBatch next ih =>
    intro n u σ
    cases n with
    | zero => simp only [World.steps, Carrier.adversary, map_pure]
    | succ n =>
      simp only [World.steps, Carrier.adversary]
      cases e : sch (carrier.untagView u) with
      | none => simp only [Option.map_none, map_pure]
      | some b =>
        simp only [Option.map_some, relate _ b e σ, map_bind, bind_map_left]
        refine bind_congr fun r => ?_
        rw [← ih (carrier.untagShown r.1) n { u with batches := u.batches ++ [r.1] } r.2]
        simp only [Carrier.untagView, List.map_append, List.map_cons, List.map_nil]

/-- The experiments. -/
theorem experiment_untag (relate : ∀ v b, sch v = some b → ∀ σ,
      wbatch σ b = (fun r => (carrier.untagShown r.1, r.2)) <$> W.batch σ (relabel b))
    (adversary : Commitment → I.Published → Adversary I) (count : ℕ) :
    ({ W with batch := wbatch } : World m I).experiment sch adversary count =
      carrier.untagView <$> W.experiment (fun u => (sch (carrier.untagView u)).map relabel)
        (fun c p => carrier.adversary (adversary c p)) count := by
  simp only [World.experiment, map_bind]
  exact bind_congr fun x => steps_untag W carrier relabel wbatch sch relate _ _ { commitment := x.1, published := x.2.1 } x.2.2
end

/-- Worlds whose states go along one map have the same steps. -/
theorem steps_along {m : Type → Type} [Monad m] [LawfulMonad m] (W W' : World m I) (φ : W'.State → W.State)
    (query : ∀ σ x, W.query (φ σ) x = (fun r => (r.1, φ r.2)) <$> W'.query σ x) (draw : ∀ b, W.draw b = W'.draw b)
    (part : ∀ σ i a, W.part (φ σ) i a = (fun r => (r.1, φ r.2)) <$> W'.part σ i a) (sch : ServiceView I → Option (Batch I.Mode))
    (batch : ∀ v b, sch v = some b → ∀ σ, W.batch (φ σ) b = (fun r => (r.1, φ r.2)) <$> W'.batch σ b) :
    ∀ (adv : Adversary I) (n : ℕ) (u : ServiceView I) (σ : W'.State), W'.steps sch adv n u σ = W.steps sch adv n u (φ σ) := by
  intro adv
  induction adv with
  | stop => intro n u σ; rfl
  | query x next ih => intro n u σ; simp only [World.steps, query, bind_map_left]; exact bind_congr fun r => ih _ _ _ _
  | sample b next ih => intro n u σ; simp only [World.steps, draw]; exact bind_congr fun d => ih _ _ _ _
  | askPart i a next ih => intro n u σ; simp only [World.steps, part, bind_map_left]; exact bind_congr fun r => ih _ _ _ _
  | nextBatch next ih =>
    intro n u σ
    cases n with
    | zero => rfl
    | succ n =>
      simp only [World.steps]
      cases e : sch u with
      | none => rfl
      | some b => simp only [batch u b e, bind_map_left]; exact bind_congr fun r => ih _ _ _ _

theorem experiment_along {m : Type → Type} [Monad m] [LawfulMonad m] (W W' : World m I) (φ : W'.State → W.State)
    (start : W.start = (fun r => (r.1, r.2.1, φ r.2.2)) <$> W'.start)
    (query : ∀ σ x, W.query (φ σ) x = (fun r => (r.1, φ r.2)) <$> W'.query σ x) (draw : ∀ b, W.draw b = W'.draw b)
    (part : ∀ σ i a, W.part (φ σ) i a = (fun r => (r.1, φ r.2)) <$> W'.part σ i a) (sch : ServiceView I → Option (Batch I.Mode))
    (batch : ∀ v b, sch v = some b → ∀ σ, W.batch (φ σ) b = (fun r => (r.1, φ r.2)) <$> W'.batch σ b)
    (adversary : Commitment → I.Published → Adversary I) (count : ℕ) :
    W'.experiment sch adversary count = W.experiment sch adversary count := by
  simp only [World.experiment, start, bind_map_left]
  exact bind_congr fun x => steps_along W W' φ query draw part sch batch _ _ _ _

theorem adversary_bounded (carrier : Carrier I.Mode Label) :
    ∀ (adv : Adversary I) (q p k : ℕ), adv.Bounded q p k → (carrier.adversary adv).Bounded q p k := by
  intro adv
  induction adv with
  | stop => intro _ _ _ _; trivial
  | query x next ih => intro q p k h; exact ⟨h.1, fun d => ih d _ _ _ (h.2 d)⟩
  | sample b next ih => intro q p k h; exact fun d => ih d _ _ _ (h d)
  | nextBatch next ih => intro q p k h; exact fun s => ih _ _ _ _ (h _)
  | askPart i a next ih => intro q p k h; exact ⟨h.1, h.2.1, fun r => ih r _ _ _ (h.2.2 r)⟩

variable (labels : Labels I.Mode Label)

/-- The labelled run of a run of the grading service. -/
def labelledRun {limits grading : Limits I.Mode} (keeps : labels.Keeps limits grading) (run : Run I grading) : Run I limits where
  scheduler := labels.scheduler run.scheduler
  adversary c p := labels.toCarrier.adversary (run.adversary c p)
  batchCount := run.batchCount
  fits v b hb := by
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    have := keeps.2.2.2 b'.mode _ (run.fits _ b' hb')
    simp only [Labels.batch, List.map_map] at this ⊢
    exact this
  bounded c p := keeps.2.1 ▸ keeps.2.2.1 ▸ adversary_bounded _ _ _ _ _ (run.bounded c p)
  few := keeps.1 ▸ run.few

theorem real_relate (service : Service I) {grading : Limits I.Mode} (clean : labels.CleanWithin grading) (run : Run I grading) :
    ∀ v b, run.scheduler v = some b → ∀ σ,
      (service.grading labels).world.batch σ b = (fun r => (labels.untagShown r.1, r.2)) <$> service.world.batch σ (labels.batch b) := by
  intro v b hb σ
  have cl := clean _ _ (run.fits v b hb)
  simp only [Service.world, Service.grading, Labels.batch, List.map_map, map_bind, map_pure]
  refine bind_congr fun y => congrArg pure (Prod.ext ?_ rfl)
  simp only [Carrier.untagShown, List.zipIdx_map, List.filter_map, List.map_map]
  refine congrArg (fun x => (b.mode, y.1, x)) (List.map_congr_left fun m hm => ?_)
  have inb : m.1.1 ∈ b.members.map (·.1) := List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hm).1)
  simp only [Function.comp, Prod.map, id]
  rw [unwrite_tag labels b.mode m.1.1 (cl _ inb)]

theorem ideal_relate (simulator : ServiceSimulator I AtBatch AtPart) (leak : Batch I.Mode → PMF (AtBatch × AtPart)) (count : ℕ)
    {grading : Limits I.Mode} (clean : labels.CleanWithin grading) (run : Run I grading) :
    ∀ v b, run.scheduler v = some b → ∀ σ,
      ((simulator.grading labels.toCarrier).world (labels.leak leak) count).batch σ b =
        (fun r => (labels.untagShown r.1, r.2)) <$> (simulator.world leak count).batch σ (labels.batch b) := by
  intro v b hb σ
  have cl := clean _ _ (run.fits v b hb)
  have clc : ∀ r ∈ b.corrupted, labels.Clean b.mode r := fun r hr =>
    cl r (((List.filter_sublist (p := fun x : ClientRequest × Bool => x.2) (l := b.members)).map (·.1)).subset hr)
  simp only [ServiceSimulator.world, ServiceSimulator.grading, Labels.leak, ← PMF.monad_map_eq_map, bind_map_left, map_bind,
    map_pure, zipWith_write, corrupted_batch]
  refine bind_congr fun l => bind_congr fun y => congrArg pure (Prod.ext ?_ rfl)
  simp only [Carrier.untagShown, List.zipIdx_map, List.map_map]
  refine congrArg (fun x => (b.mode, y.1, x)) (List.map_congr_left fun m hm => ?_)
  have inb : m.1 ∈ b.corrupted := List.fst_mem_of_mem_zipIdx hm
  simp only [Function.comp, Prod.map, id]
  exact Prod.ext (unwrite_tag labels b.mode _ (clc _ inb)).symm rfl

/-- **Zero knowledge of the labelled service gives zero knowledge of the grading service**, at the same error, with the labels of
the corrupted requests told to the simulator. -/
theorem zeroKnowledge {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I} {leak : Batch I.Mode → PMF (AtBatch × AtPart)}
    {limits grading : Limits I.Mode} {error : ℝ≥0∞} (keeps : labels.Keeps limits grading) (clean : labels.CleanWithin grading)
    (zk : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (simulator.grading labels.toCarrier) (service.grading labels) (labels.leak leak) grading error := by
  intro run
  obtain ⟨near, zero⟩ := zk (labelledRun labels keeps run)
  have e1 : (service.grading labels).world.experiment run.scheduler run.adversary run.batchCount =
      labels.untagView <$> service.world.experiment (labelledRun labels keeps run).scheduler (labelledRun labels keeps run).adversary
        run.batchCount :=
    experiment_untag service.world labels.toCarrier labels.batch (service.grading labels).world.batch run.scheduler
      (real_relate labels service clean run) run.adversary run.batchCount
  have e2 : ((simulator.grading labels.toCarrier).world (labels.leak leak) run.batchCount).experiment run.scheduler run.adversary
        run.batchCount =
      ((simulator.world leak run.batchCount).experiment (labelledRun labels keeps run).scheduler
        (labelledRun labels keeps run).adversary run.batchCount).map labels.untagView :=
    (experiment_untag (simulator.world leak run.batchCount) labels.toCarrier labels.batch
      ((simulator.grading labels.toCarrier).world (labels.leak leak) run.batchCount).batch run.scheduler
      (ideal_relate labels simulator leak run.batchCount clean run) run.adversary run.batchCount).trans
      (PMF.monad_map_eq_map _ _)
  dsimp only
  rw [e1, e2]
  exact ⟨(distance_images_le _ _ _).trans near, (probability_map _ _ _).trans zero⟩

/-- **A simulator may be told less**: if the leak is read off a coarser one, the simulator that reads it so is as good. -/
theorem zeroKnowledge_reading {simulator : ServiceSimulator I AtBatch AtPart} {service : Service I}
    {leak : Batch I.Mode → PMF (AtBatch × AtPart)} {leak' : Batch I.Mode → PMF (AtBatch' × AtPart')}
    {limits : Limits I.Mode} {error : ℝ≥0∞} (now : I.Mode → AtBatch' → AtBatch) (later : AtPart' → AtPart)
    (reads : ∀ batch, limits.admits batch.mode (batch.members.map (·.1)) →
      leak batch = (leak' batch).map fun told => (now batch.mode told.1, later told.2))
    (zk : ZeroKnowledgeBy simulator service leak limits error) :
    ZeroKnowledgeBy (simulator.reading now later) service leak' limits error := by
  intro run
  have e : ((simulator.reading now later).world leak' run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      (simulator.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount := by
    simp only [World.experiment]
    refine (experiment_along _ _ (fun σ : simulator.State × List AtPart' => (σ.1, σ.2.map later)) ?_ ?_ ?_ ?_ run.scheduler ?_ run.adversary run.batchCount)
    · simp only [ServiceSimulator.world, ServiceSimulator.reading, ← PMF.monad_map_eq_map, Functor.map_map]
      rfl
    · intro σ x
      simp only [ServiceSimulator.world, ServiceSimulator.reading, ← PMF.monad_map_eq_map, Functor.map_map]
    · intro b; rfl
    · intro σ i a
      simp only [ServiceSimulator.world, ServiceSimulator.reading, List.getElem?_map]
      cases h : σ.2[i]? with
      | none => simp only [Option.map_none, map_pure]
      | some l => simp only [Option.map_some, ← PMF.monad_map_eq_map, Functor.map_map]
    · intro v b hb σ
      simp only [ServiceSimulator.world, ServiceSimulator.reading, reads b (run.fits v b hb), ← PMF.monad_map_eq_map, bind_map_left,
        map_bind, map_pure, List.map_append, List.map_cons, List.map_nil]
  have zk' := zk run
  dsimp only at zk' ⊢
  rw [e]
  exact zk'

end FlashProve.Grading
