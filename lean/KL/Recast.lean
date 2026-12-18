-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Recast.lean: a service whose files are written anew by public programs, at modes that its start names. No protocol is named. After KL/Routing and Library/FaceProof/ExtendedHides. -/
import KL.RideAlso
import KL.Routing
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride
abbrev Interface.as (I : Interface) (M P F : Type) : Interface := { I with Mode := M, Published := P, BatchFile := F }
/-- Public programs over a service: one at the start, one after each batch. -/
structure Recast (I : Interface) (M P F : Type) where
  Known : Type
  start : Commitment → I.Published → DeterministicOracleAlgorithm Known
  shows : I.Published → Known → P
  mode : Known → M → I.Mode
  back : I.Mode → M
  back_mode : ∀ known m, back (mode known m) = m
  file : Known → I.Mode → I.BatchFile → DeterministicOracleAlgorithm (F × (I.Package → I.Package))
  /-- A part takes the new file of its batch. -/
  part : F → I.Part → I.Part
variable {I : Interface} {M P F A B : Type} (R : Recast I M P F)
/-- **The service**: it runs the given one at the mode that the start names, and writes its files anew. -/
def Service.recast (s : Service I) : Service (I.as M P F) where
  State := R.Known × List F × s.State
  start := s.start.bind fun x => (R.start x.1 x.2.1).asExperimentStep.bind fun k => .done (x.1, R.shows x.2.1 k, k, [], x.2.2)
  batch σ m requests := (s.batch σ.2.2 (R.mode σ.1 m) requests).bind fun y => (R.file σ.1 (R.mode σ.1 m) y.1).asExperimentStep.bind fun z => .done (z.1, z.2 ∘ y.2.1, σ.1, σ.2.1 ++ [z.1], y.2.2)
  part σ i ask := (s.part σ.2.2 i ask).bind fun y => .done (σ.2.1[i]?.bind fun f => y.1.map (R.part f), σ.1, σ.2.1, y.2)
namespace Recast
def extension [Inhabited I.Package] : Extension I (I.as I.Mode (I.Published × R.Known) F) where
  State := R.Known × List F
  mode := id
  start c p := (R.start c p).asExperimentStep.bind fun k => .done ((p, k), k, [])
  query σ x := .query x fun d => .done (d, σ)
  batch σ y := (R.file σ.1 y.1 y.2.1).asExperimentStep.bind fun z => .done (z.1, fun j => z.2 (y.2.2[j]?.elim default (·.2)), σ.1, σ.2 ++ [z.1])
  asks _ _ := some
  part σ i _ p := .done (σ.2[i]?.bind fun f => p.map (R.part f), σ)
/-- **The simulator** runs the same programs on its own answers. -/
def simulator [Inhabited I.Package] (below : ServiceSimulator I A B) : ServiceSimulator (I.as M P F) A B := let S := below.extend R.extension.remembering
  { State := R.Known × S.State
    start n := (S.start n).map fun x => (x.1, R.shows x.2.1.1 x.2.1.2, x.2.1.2, x.2.2)
    query σ x := (S.query σ.2 x).map fun y => (y.1, σ.1, y.2)
    batch σ m requests told := (S.batch σ.2 (R.mode σ.1 m) requests told).map fun y => (y.1, y.2.1, σ.1, y.2.2)
    part σ i ask told := (S.part σ.2 i ask told).map fun y => (y.1, σ.1, y.2) }
def shown (h : Hash) (k : R.Known) (y : Shown I) : Shown (I.as M P F) := let z := (R.file k y.1 y.2.1).evaluate h; (R.back y.1, z.1, y.2.2.map fun own => (own.1, z.2 own.2))
/-- The view under a hash function. -/
def view (h : Hash) (u : ServiceView I) : ServiceView (I.as M P F) := let k := (R.start u.commitment u.published).evaluate h
  { u with
    published := R.shows u.published k, batches := u.batches.map (R.shown h k)
    parts := u.parts.map fun e => (e.1, e.2.1, u.batches[e.1]?.bind fun y => e.2.2.map (R.part (R.shown h k y).2.1)) }
/-- With links, which pass as they are. -/
def withLinks (L : Type) : Recast (I.withLinks L) (Option M) P (Option (F ⊕ L)) :=
  { R with
    mode k := Option.map (R.mode k), back := Option.map R.back, back_mode := fun k m => by cases m; exacts [rfl, congrArg some (R.back_mode ..)]
    file := fun | k, some m, some (.inl f) => do let z ← R.file k m f; pure (some (.inl z.1), Option.map z.2) | _, _, f => pure (f.bind (·.getRight?.map .inr), id)
    part := fun | some (.inl f) => R.part f | _ => id }
structure Asks (first each : ℕ) : Prop where
  start : ∀ c p, (R.start c p).asExperimentStep.QueryBound first
  file : ∀ k m f, (R.file k m f).asExperimentStep.QueryBound each

/-! ## Proofs -/

attribute [local instance] Grading.lawful
structure Lens (I : Interface) (M P F : Type) where
  published : P
  mode : M → I.Mode
  shown : Shown I → Shown (I.as M P F)
  part : Option (Shown I) → Option I.Part → Option I.Part
section
variable (L : Commitment → I.Published → Lens I M P F)
def lifted (u : ServiceView I) : ServiceView (I.as M P F) := let z := L u.commitment u.published
  { u with published := z.published, batches := u.batches.map z.shown, parts := u.parts.map fun e => (e.1, e.2.1, z.part u.batches[e.1]? e.2.2) }
def facing (z : Lens I M P F) : Adversary (I.as M P F) → List (Shown I) → Adversary I
  | .stop, _ => .stop
  | .query x next, l => .query x fun d => facing z (next d) l
  | .sample b next, l => .sample b fun d => facing z (next d) l
  | .nextBatch next, l => .nextBatch fun y => facing z (next (z.shown y)) (l ++ [y])
  | .askPart i a next, l => .askPart i a fun x => facing z (next (z.part l[i]? x)) l
theorem facing_bounded (z : Lens I M P F) (adv : Adversary (I.as M P F)) : ∀ l q p k, adv.Bounded q p k → (facing z adv l).Bounded q p k := by
  induction adv with
  | stop => intro _ _ _ _ _; trivial
  | query x next ih => exact fun _ q p k h => ⟨h.1, fun d => ih d _ _ _ _ (h.2 d)⟩
  | sample b next ih => exact fun _ q p k h d => ih d _ _ _ _ (h d)
  | nextBatch next ih => exact fun _ q p k h s => ih _ _ _ _ _ (h _)
  | askPart i a next ih => exact fun _ q p k h => ⟨h.1, h.2.1, fun r => ih _ _ _ _ _ (h.2.2 _)⟩
variable {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (keeps : ∀ c p m l, admits m l → limits.admits ((L c p).mode m) l)
def inner (run : Run (I.as M P F) { limits with admits }) : Run I limits where
  scheduler u := (run.scheduler (lifted L u)).map fun b => ⟨(L u.commitment u.published).mode b.mode, b.members⟩
  adversary c p := facing (L c p) (run.adversary c (L c p).published) []
  batchCount := run.batchCount
  fits v b hb := by obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb; exact keeps _ _ _ _ (run.fits _ b' hb')
  bounded c p := facing_bounded _ _ _ _ _ _ (run.bounded c _)
  few := run.few
theorem lifting {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (W' : World m (I.as M P F)) (T : Commitment → I.Published → List (Shown I) → W'.State → W.State → Prop)
    (start : ∀ (U : _ → m (ServiceView (I.as M P F))) G, (∀ c p τ σ, T c p [] τ σ → U (c, (L c p).published, τ) = G (c, p, σ)) → W'.start >>= U = W.start >>= G) (draw : W'.draw = W.draw)
    (query : ∀ c p l τ σ x (U : _ → m (ServiceView (I.as M P F))) G, T c p l τ σ → (∀ d τ σ, T c p l τ σ → U (d, τ) = G (d, σ)) → W'.query τ x >>= U = W.query σ x >>= G)
    (batch : ∀ c p l τ σ b (U : _ → m (ServiceView (I.as M P F))) G, T c p l τ σ → (∀ y τ σ, T c p (l ++ [y]) τ σ → U ((L c p).shown y, τ) = G (y, σ)) → W'.batch τ b >>= U = W.batch σ ⟨(L c p).mode b.mode, b.members⟩ >>= G)
    (part : ∀ c p l τ σ i a (U : _ → m (ServiceView (I.as M P F))) G, T c p l τ σ → (∀ y τ σ, T c p l τ σ → U ((L c p).part l[i]? y, τ) = G (y, σ)) → W'.part τ i a >>= U = W.part σ i a >>= G) (run : Run (I.as M P F) { limits with admits }) :
    W'.experiment run.scheduler run.adversary run.batchCount = lifted L <$> W.experiment (inner L keeps run).scheduler (inner L keeps run).adversary run.batchCount := by
  have steps (adv : Adversary (I.as M P F)) : ∀ n (u : ServiceView I) τ σ q k, T u.commitment u.published u.batches τ σ → adv.Bounded q k u.batches.length → (∀ e ∈ u.parts, e.1 < u.batches.length) →
      W'.steps run.scheduler adv n (lifted L u) τ = lifted L <$> W.steps (inner L keeps run).scheduler (facing (L u.commitment u.published) adv u.batches) n u σ := by
    induction adv with
    | stop => intro n u _ σ _ _ _ _ _; simp only [World.steps, facing, map_pure]
    | query x next ih =>
      intro n u _ σ _ _ t b e; simp only [World.steps, facing, map_bind]
      exact query _ _ _ _ _ _ _ _ t fun d _ _ t => ih d n { u with queryLog := u.queryLog ++ [(x, d)] } _ _ _ _ t (b.2 _) e
    | sample c next ih => intro n u _ σ _ _ t b e; simp only [World.steps, facing, map_bind, draw]; exact bind_congr fun d => ih d n { u with randomSamples := u.randomSamples ++ [d.val] } _ σ _ _ t (b _) e
    | askPart i a next ih =>
      intro n u _ σ _ _ t b e; simp only [World.steps, facing, map_bind]
      refine part _ _ _ _ _ _ _ _ _ t fun y _ _ t => .trans ?_ (ih _ n { u with parts := u.parts ++ [(i, a, y)] } _ _ _ _ t (b.2.2 _) (List.forall_mem_append.2 ⟨e, List.forall_mem_singleton.2 b.2.1⟩))
      simp only [lifted, List.map_append, List.map_cons, List.map_nil]
    | nextBatch next ih =>
      rintro (_ | n) u _ σ _ _ t b e <;> simp only [World.steps, facing, map_pure, inner]
      cases run.scheduler (lifted L u) with
      | none => simp only [Option.map_none, map_pure]
      | some c =>
        simp only [Option.map_some, map_bind]
        refine batch _ _ _ _ _ _ _ _ t fun y _ _ t => .trans ?_ (ih _ n { u with batches := u.batches ++ [y] } _ _ _ _ t (by rw [List.length_append]; exact b _) fun x y => (e x y).trans_le (by simp))
        dsimp only; congr 1
        simp only [lifted, List.map_append, List.map_cons, List.map_nil, ServiceView.mk.injEq, true_and, and_true]
        exact List.map_congr_left fun x y => by rw [List.getElem?_append_left (e x y)]
  simp only [World.experiment, map_bind]
  exact start _ _ fun c p _ _ t => steps _ _ { commitment := c, published := p } _ _ _ _ t (run.bounded ..) nofun
end
variable {R} {s : Service I} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (keeps : ∀ k m l, admits m l → limits.admits (R.mode k m) l)
include keeps in
/-- **What holds in every run is seen through the new files.** The modes that ran are such as the start names. -/
theorem holds {Q} {G : Hash → I.Mode → Prop} (named : ∀ h c p m, G h (R.mode ((R.start c p).evaluate h) m)) (k : HoldsInEveryRun s limits Q) :
    HoldsInEveryRun (s.recast R) { limits with admits } fun h v => ∃ u, (Q h u ∧ ∀ y ∈ u.batches, G h y.1) ∧ v = R.view h u := fun run h v seen => by
  let L c p : Lens I M P F := let k := (R.start c p).evaluate h; ⟨R.shows p k, R.mode k, R.shown h k, fun y x => y.bind fun y => x.map (R.part (R.shown h k y).2.1)⟩
  have good := Compiler.Proof.holds_of_invariant s { limits with admits m _ := G h m } (fun _ u _ => ∀ y ∈ u.batches, G h y.1) (fun _ _ _ => nofun) (fun _ _ _ _ _ => id)
    (fun _ _ _ _ a b _ _ => List.forall_mem_append.2 ⟨b, List.forall_mem_singleton.2 a⟩) (fun _ _ _ _ _ b _ _ => b) (inner (limits := { limits with admits m _ := G h m }) L (fun _ _ _ _ _ => named ..) run) h
  have e := lifting L (fun _ _ => keeps _) (s.world.at h) ((s.recast R).world.at h) (fun c p l τ σ => let k := (R.start c p).evaluate h; τ = (k, l.map fun y => (R.shown h k y).2.1, σ)) (fun U G next => ?_) rfl
    (by rintro _ _ _ _ _ _ U G rfl next; exact (PMF.pure_bind ..).trans ((next _ _ _ rfl).trans (PMF.pure_bind ..).symm)) ?_ ?_ run
  · rw [World.experiment_at, e, PMF.monad_map_eq_map, PMF.support_map, ← World.experiment_at] at seen
    obtain ⟨u, m, rfl⟩ := seen; exact ⟨u, ⟨k (inner L (fun _ _ => keeps _) run) h u m, (good u m).elim fun _ => id⟩, rfl⟩
  · simp only [World.at, Service.world, Service.recast, bind, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    exact congrArg _ (funext fun _ => next _ _ _ _ rfl)
  · rintro _ _ _ _ _ _ U G rfl next
    simp only [World.at, Service.world, Service.recast, bind, pure, run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind]
    refine congrArg _ (funext fun _ => .trans ?_ (next _ _ _ rfl))
    simp only [L, shown, R.back_mode, List.map_map, List.map_append]; rfl
  · rintro _ _ _ _ _ _ _ U G rfl next
    simp only [World.at, Service.world, Service.recast, bind, run_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, List.getElem?_map, Option.bind_map]
    exact congrArg _ (funext fun _ => next _ _ _ rfl)
open FlashProve.Posting Extending in
theorem extended {J : Interface} {X : ServiceSimulator I A B} {leak error} (e : Extension I J) {a b c : ℕ} (few : e.AsksAtMost c) (start : ∀ c p, (e.start c p).QueryBound a) (batch : ∀ σ y, (e.batch σ y).QueryBound b)
    (part : ∀ σ i a p, (e.part σ i a p).QueryBound 0) (hides : s.world.SimulatedBy X leak { limits with queries := limits.queries + limits.batches * b + a } error) :
    (s.world.extend e).SimulatedBy (X.extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) error := by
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
  rw [Run.ideal, ideal X leak run.batchCount run.adversary run.bounded, real]
  simp only [Run.ideal, statisticalDistance, VerifiableInference.Prob, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (Posting.back (root e run.scheduler run.adversary run.batchCount) ⁻¹' event) le_rfl).trans near
variable (R) in
abbrev opened : Recast I I.Mode (I.Published × R.Known) F := { R with shows := Prod.mk, mode := fun _ => id, back := id, back_mode := fun _ _ => rfl }
variable [Inhabited I.Package] {sim : ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {error : ℝ≥0∞} {a b : ℕ}
theorem hides_opened (few : R.Asks a b) (zk : ZeroKnowledgeBy sim s leak { limits with queries := limits.queries + limits.batches * b + a } error) :
    ZeroKnowledgeBy (sim.extend R.extension.remembering) (s.recast R.opened) leak limits error := by
  have most : R.extension.AsksAtMost (a + b) := ⟨fun _ _ => qb_done (ManyProofsKit.qb_mono (Nat.le_add_right ..) (few.1 ..)) _, fun _ _ _ => trivial, fun _ _ => qb_done (ManyProofsKit.qb_mono (Nat.le_add_left ..) (few.2 ..)) _, fun _ _ _ _ => trivial⟩
  refine add_zero error ▸ Extending.nearServiceHides (world := s.world.extend R.extension.remembering) (Drawn.near_of_alike (A := (s.recast R.opened).world) (B := s.world.extend R.extension.remembering) (fun h => ⟨fun x (y : (QueryLog × R.Known × _) × s.State) => x = (y.1.2.1, y.1.2.2, y.2) ∧ ∀ q ∈ y.1.1, q.2 = h q.1, fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩) 0)
    (extended R.extension.remembering (remembering_asks most) (fun _ _ => qb_done (qb_done (few.1 ..) _) _) (fun _ _ => qb_done (qb_done (few.2 ..) _) _) (fun _ _ _ _ => trivial) fun run => (zk run).1) (remembering_consistent _ _ _ _)
  · simp only [World.at, Service.world, Service.recast, World.extend, Extension.remembering, extension, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    exact congrArg _ (funext fun x => next _ _ _ _ ⟨rfl, nofun⟩)
  · rintro _ ⟨⟨log, σ⟩, y⟩ x U G ⟨rfl, logged⟩ next
    simp only [World.at, Service.world, World.extend, Extension.remembering, extension]
    cases c : log.lookup x with
    | none => exact (PMF.pure_bind ..).trans ((next _ _ (((x, h x) :: log, σ), y) ⟨rfl, List.forall_mem_cons.2 ⟨rfl, logged⟩⟩).trans (PMF.pure_bind ..).symm)
    | some d => obtain rfl : d = h x := logged _ (Twin2.mem_of_lookup _ _ _ c); exact (PMF.pure_bind ..).trans ((next _ _ ((log, σ), y) ⟨rfl, logged⟩).trans (PMF.pure_bind ..).symm)
  · rintro _ ⟨⟨log, σ⟩, y⟩ ⟨m, members⟩ U G - ⟨rfl, logged⟩ next
    simp only [World.at, Service.world, Service.recast, World.extend, Extension.remembering, extension, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind]
    refine congrArg _ (funext fun z => .trans (congrArg (fun l => U ((m, _, l), _)) ?_) (next _ _ ((log, _), _) ⟨rfl, logged⟩))
    rw [corrupted_eq ⟨m, members⟩ z.2.1]
    refine List.ext_getElem (by simp) fun j u v => ?_
    simp only [List.length_map] at u
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_map, List.getElem?_eq_getElem u]
    rfl
  · rintro _ ⟨⟨log, σ⟩, y⟩ i x U G ⟨rfl, logged⟩ next
    simp only [World.at, Service.world, Service.recast, World.extend, Extension.remembering, extension, bind, pure, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, Option.elim]
    exact congrArg _ (funext fun z => next _ _ ((log, _), _) ⟨rfl, logged⟩)
include keeps in
/-- **Zero knowledge carries over**, if the leak doesn't read what the start adds to a mode. The programs' queries count as the adversary's. -/
theorem hides {told} (blind : ∀ k (x : Batch M), leak ⟨R.mode k x.mode, x.members⟩ = told x) (few : R.Asks a b) (zk : ZeroKnowledgeBy sim s leak { limits with queries := limits.queries + limits.batches * b + a } error) :
    ZeroKnowledgeBy (R.simulator sim) (s.recast R) told { limits with admits } error := fun run => by
  let L (_ : Commitment) (p : I.Published × R.Known) : Lens (I.as I.Mode (I.Published × R.Known) F) M P F := ⟨R.shows p.1 p.2, R.mode p.2, fun y => (R.back y.1, y.2), fun _ x => x⟩
  have keeps' c p := show ∀ m l, admits m l → limits.admits ((L c p).mode m) l from keeps p.2
  obtain ⟨near, zero⟩ := hides_opened few zk (inner (I := I.as I.Mode (I.Published × R.Known) F) L keeps' run)
  have real := lifting (I := I.as I.Mode (I.Published × R.Known) F) L keeps' (s.recast R.opened).world (s.recast R).world (fun _ p _ τ σ => τ = σ ∧ σ.1 = p.2) (fun U G next => ?_) rfl
    (by rintro _ _ _ _ σ x U G ⟨rfl, e⟩ next; exact congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => next _ _ _ ⟨rfl, e⟩)) ?_ ?_ run
  have ideal := lifting (I := I.as I.Mode (I.Published × R.Known) F) L keeps' ((sim.extend R.extension.remembering).world leak run.batchCount) ((R.simulator sim).world told run.batchCount) (fun _ p _ τ σ => τ = ((p.2, σ.1), σ.2)) (fun U G next => ?_) rfl ?_ ?_ ?_ run
  · dsimp only
    erw [real, ideal]
    exact ⟨(Grading.distance_images_le _ _ _).trans near, (Grading.probability_map _ _ _).trans zero⟩
  · simp only [ServiceSimulator.world, simulator, bind, PMF.bind_map]
    exact congrArg _ (funext fun _ => next _ _ _ _ rfl)
  · rintro _ _ _ _ _ _ U G rfl next
    simp only [ServiceSimulator.world, simulator, bind, PMF.bind_map]
    exact congrArg _ (funext fun _ => next _ _ _ rfl)
  · rintro _ _ _ _ _ _ U G rfl next
    simp only [ServiceSimulator.world, simulator, bind, pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, L, blind, Function.comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => .trans (by simp only [L, R.back_mode]; rfl) (next _ _ _ rfl)))
  · rintro _ _ _ _ ⟨σ, l⟩ i _ U G rfl next
    simp only [ServiceSimulator.world, simulator, bind]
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
omit [Inhabited I.Package]
theorem asks {x y} (few : R.Asks a b) (k : s.AsksAtMost x y 0) : (s.recast R).AsksAtMost (x + a) (y + b) 0 := by
  have go {α β : Type} {c : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {P Q} (u : c.Always P) (v : ∀ z, P z → (f z).Always Q) : (c.bind f).Always Q := by
    induction c with
    | done => exact v _ u
    | query _ _ ih | sample _ _ ih => exact fun d => ih d (u d)
  have all {α : Type} (c : RandomizedOracleAlgorithm α) : c.Always fun _ => True := by induction c <;> trivial
  obtain ⟨Q, u, v, w⟩ := k
  exact ⟨(Q ·.2.2), ManyProofsKit.qb_bind u fun _ => qb_done (few.1 ..) _, go v fun _ z => go (all _) fun _ _ => z, fun σ z =>
    ⟨fun _ _ => ⟨ManyProofsKit.qb_bind ((w _ z).1 ..).1 fun _ => qb_done (few.2 ..) _, go ((w _ z).1 ..).2 fun _ z => go (all _) fun _ _ => z⟩, fun _ _ => ⟨qb_done ((w _ z).2 ..).1 _, go ((w _ z).2 ..).2 fun _ z => z⟩⟩⟩
theorem Asks.withLinks (few : R.Asks a b) (L) : (R.withLinks L).Asks a b := ⟨few.1, fun
  | _, some _, some (.inl _) => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (few.2 ..) | _, none, _ | _, some _, none | _, some _, some (.inr _) => trivial⟩
/-- The view with links: turns and links stay, and the batches are written anew. -/
theorem view_withLinks {L h budget} {u : ServiceView (I.withLinks L)} (served : u.ServedWithin budget) : let v : ServiceView ((I.as M P F).withLinks L) := (R.withLinks L).view h u
    v.ServedWithin budget ∧ v.linkBefore = u.linkBefore ∧ v.withoutLinks = R.view h u.withoutLinks := by
  intro v
  let k := (R.start u.commitment u.published).evaluate h
  have file m f p : (R.withLinks L).shown h k (some m, some (.inl f), p) = let z := (R.file k m f).evaluate h; (some (R.back m), some (.inl z.1), p.map fun own => (own.1, own.2.map z.2)) := by
    simp only [shown, Recast.withLinks, evaluate_bind, evaluate_pure, Option.map_some]
  have fit y (m : y ∈ u.batches) f (e : y.2.1 = some (.inl f)) : y.1.isSome := by
    obtain ⟨t, m⟩ := List.getElem?_of_mem m; have := served t y m
    split at this
    · obtain ⟨⟨_, a, b⟩, -⟩ := this; cases e.symm.trans a; exact b.symm
    · cases e.symm.trans this
  have turns : v.turns = u.turns := List.map_map.trans (List.map_congr_left (by rintro ⟨_ | _, _ | _ | _, _⟩ m <;> first | rfl | exact absurd (fit _ m _ rfl) Bool.false_ne_true | erw [Function.comp, file]))
  refine ⟨fun t y e => ?_, funext fun t => ?_, ?_⟩
  · obtain ⟨x, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
    have := served t x m; rw [turns]
    rcases x with ⟨_ | _, _ | _ | _, p⟩ <;> (try exact absurd (fit _ (List.mem_of_getElem? m) _ rfl) Bool.false_ne_true) <;> (try erw [file]) <;> refine (ite_congr rfl (fun _ => ?_) fun _ => ?_).mpr this <;> simp [shown, Recast.withLinks, List.forall_mem_map, -Prod.forall, -List.mem_map]
  · simp only [ServiceView.linkBefore, ServiceView.links, v, view, ← List.map_take, List.filterMap_map]
    refine congrArg _ (List.filterMap_congr ?_)
    rintro ⟨_ | _, _ | _ | _, _⟩ - <;> first | rfl | exact congrArg (fun z : Shown ((I.as M P F).withLinks L) => z.2.1.bind (·.getRight?)) (file ..)
  have at' (l : List (Shown (I.withLinks L))) (ok : ∀ y ∈ l, ∀ f, y.2.1 = some (.inl f) → y.1.isSome) : ∀ t b, batchAt ({ u with batches := l } : ServiceView _).turns t = some b →
      ∃ m f p, l[t]? = some (some m, some (.inl f), p) ∧ ({ u with batches := l } : ServiceView _).withoutLinks.batches[b]? = some (m, f, p.filterMap fun own => own.2.map (own.1, ·)) := by
    induction l with
    | nil => exact fun _ _ => nofun
    | cons y l ih =>
      have ih := ih fun y m => ok y (.tail _ m); have here := ok y (.head _)
      rintro (_ | t) b e
      · rcases y with ⟨_ | _, _ | _ | _, _⟩ <;> first | exact absurd (here _ rfl) Bool.false_ne_true | cases e
        exact ⟨_, _, _, rfl, rfl⟩
      obtain ⟨d, c⟩ := Option.ite_none_right_eq_some.1 e; cases c
      obtain ⟨m, f, p, x, z⟩ := ih t _ (if_pos d)
      refine ⟨m, f, p, x, ?_⟩
      rcases y with ⟨_ | _, _ | _ | _, _⟩ <;> first | exact absurd (here _ rfl) Bool.false_ne_true | exact z | exact (congrArg (_[·]?) (List.count_cons_self ..)).trans z
  simp only [ServiceView.withoutLinks, turns]
  simp only [v, view, List.filterMap_map, List.map_filterMap, ServiceView.mk.injEq, true_and]
  refine ⟨rfl, List.filterMap_congr ?_, ?_⟩
  · rintro ⟨_ | _, _ | _ | _, _⟩ - <;> try rfl
    erw [Function.comp, file]; simp [shown, k, List.filterMap_map, List.map_filterMap, Function.comp_def]
  · refine ⟨List.filterMap_congr fun e _ => ?_, trivial⟩
    cases c : batchAt u.turns e.1; · simp [c]
    obtain ⟨m, f, p, x, z⟩ := at' _ fit _ _ c
    simp only [Function.comp, c, Option.map_some, x, Option.bind_some]; erw [z, file]; rfl
end Recast
end VerifiableInference
