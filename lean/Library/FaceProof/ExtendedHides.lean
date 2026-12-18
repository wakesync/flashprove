-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ExtendedHides.lean: an adversary above an extension is an adversary below it; so extensions keep the distance. Also the other general steps of FurtherHides.
-/
import Face.Extended
import Face.HidingAtString
import FaceProof.PostingTree
import FaceProof.ClientsByMode

set_option autoImplicit false
noncomputable section
open scoped ENNReal

namespace VerifiableInference.Extending
open FlashProve.Posting
variable {I J : Interface} {Out α : Type}

def lift : RandomizedOracleAlgorithm α → (α → Tree I Out) → Tree I Out
  | .done a, k => k a
  | .query x next, k => .query x fun d => lift (next d) k
  | .sample b next, k => .sample b fun d => lift (next d) k

theorem lift_bounded {k : α → Tree I Out} {q p s : ℕ} (hk : ∀ a, (k a).erase.Bounded q p s) :
    ∀ (x : RandomizedOracleAlgorithm α) (c : ℕ), x.QueryBound c → (lift x k).erase.Bounded (q + c) p s
  | .done a, c, _ => (hk a).mono (Nat.le_add_right _ _) le_rfl
  | .query _ _, 0, h => h.elim
  | .query _ next, c + 1, h => ⟨by omega, fun d => lift_bounded hk (next d) c (h d)⟩
  | .sample _ next, c, h => fun d => lift_bounded hk (next d) c (by rw [RandomizedOracleAlgorithm.QueryBound] at h; exact h d)

theorem lift_batches {k : α → Tree I Out} {P} (hk : ∀ a, (k a).Batches P) : ∀ x : RandomizedOracleAlgorithm α, (lift x k).Batches P
  | .done a => hk a
  | .query _ next => fun d => lift_batches hk (next d)
  | .sample _ next => fun d => lift_batches hk (next d)

variable (e : Extension I J) (sched : ServiceView J → Option (Batch J.Mode))

def shownAbove (b : Batch J.Mode) (made : J.BatchFile × (ℕ → J.Package) × e.State) : Shown J :=
  (b.mode, made.1, b.corrupted.zipIdx.map fun member => (member.1, made.2.1 member.2))

def build : Adversary J → ℕ → ServiceView J → e.State → Tree I (ServiceView J)
  | .stop, _, v, _ => .stop v
  | .query x next, n, v, own => lift (e.query own x) fun r => build (next r.1) n { v with queryLog := v.queryLog ++ [(x, r.1)] } r.2
  | .sample b next, n, v, own => .sample b fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } own
  | .nextBatch _, 0, v, _ => .stop v
  | .nextBatch next, n + 1, v, own => (sched v).elim (.stop v) fun b => .nextBatch v ⟨e.mode b.mode, b.members⟩ fun shown =>
      lift (e.batch own shown) fun r => build (next (shownAbove e b r)) n { v with batches := v.batches ++ [shownAbove e b r] } r.2.2
  | .askPart i a next, n, v, own =>
    let rest p := lift (e.part own i a p) fun r => build (next r.1) n { v with parts := v.parts ++ [(i, a, r.1)] } r.2
    (e.asks own i a).elim (rest none) fun below => .askPart i below rest

def root (adversary : Commitment → J.Published → Adversary J) (n : ℕ) (c : Commitment) (p : I.Published) : Tree I (ServiceView J) :=
  lift (e.start c p) fun r => build e sched (adversary c r.1) n { commitment := c, published := r.1 } r.2

variable {e sched}

theorem build_bounded {bound each : ℕ} (few : e.AsksAtMost bound) (fewer : ∀ state batch ask below, (e.part state batch ask below).QueryBound each) (adversary : Adversary J) : ∀ n v own q p s, adversary.Bounded q p s →
    (build e sched adversary n v own).erase.Bounded (q + (n * bound + p * each)) p s := by
  induction adversary with
  | stop => exact fun _ _ _ _ _ _ _ => trivial
  | query x next ih =>
    intro n v own q p s h
    exact (lift_bounded (fun r => ih r.1 n _ r.2 _ _ _ (h.2 _)) _ 1 (few.query own x)).mono (q' := q + (n * bound + p * each)) (by have := h.1; omega) le_rfl
  | sample b next ih => exact fun n v own q p s h d => ih d n _ own _ _ _ (h d)
  | nextBatch next ih =>
    intro n v own q p s h
    cases n with
    | zero => trivial
    | succ n =>
      rw [build]
      cases sched v with
      | none => trivial
      | some b =>
        exact fun shown => (lift_bounded (fun r => ih _ n _ r.2.2 _ _ _ (h _)) _ bound (few.batch own shown)).mono
          (by rw [Nat.succ_mul n]; omega) le_rfl
  | askPart i a next ih =>
    intro n v own q p s h
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := h.1; omega⟩
    have rest part := (lift_bounded (fun r => ih r.1 n { v with parts := v.parts ++ [(i, a, r.1)] } r.2 _ _ _ (h.2.2 _)) _ each (fewer own i a part)).mono
      (q' := q + (n * bound + (p + 1) * each)) (by rw [Nat.succ_mul p, Nat.add_sub_cancel]; omega) le_rfl
    rw [build]
    cases e.asks own i a with
    | none => exact (rest none).mono le_rfl (Nat.sub_le _ _)
    | some below => exact ⟨h.1, h.2.1, rest⟩

theorem build_batches {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, P ⟨e.mode b.mode, b.members⟩) (adversary : Adversary J) :
    ∀ n v own, (build e sched adversary n v own).Batches P := by
  induction adversary with
  | stop => exact fun _ _ _ => trivial
  | query x next ih => exact fun n v own => lift_batches (fun r => ih _ _ _ _) _
  | sample b next ih => exact fun n v own d => ih _ _ _ _
  | nextBatch next ih =>
    intro n v own
    cases n with
    | zero => trivial
    | succ n =>
      rw [build]
      cases chosen : sched v with
      | none => trivial
      | some b => exact ⟨fits v b chosen, fun shown => lift_batches (fun r => ih _ _ _ _) _⟩
  | askPart i a next ih =>
    intro n v own
    rw [build]
    cases e.asks own i a with
    | none => exact lift_batches (fun r => ih _ _ _ _) _
    | some below => exact fun part => lift_batches (fun r => ih _ _ _ _) _

/-- The run below. -/
def below {bound each : ℕ} (few : e.AsksAtMost bound) (fewer : ∀ state batch ask below, (e.part state batch ask below).QueryBound each) {limits : Limits I.Mode}
    (run : Run J (limits.on e.mode)) : Run I { limits with queries := limits.queries + (1 + limits.batches) * bound + limits.parts * each } where
  scheduler := scheduler (root e run.scheduler run.adversary run.batchCount)
  adversary c p := (root e run.scheduler run.adversary run.batchCount c p).erase
  batchCount := run.batchCount
  fits view batch mem := Tree.replay_batch (P := fun b => limits.admits b.mode (b.members.map (·.1))) _
    (lift_batches (fun _ => build_batches (fun v b hb => run.fits v b hb) _ _ _ _) _) _ _ _ _ batch mem
  bounded c p := (lift_bounded (fun r : J.Published × e.State => build_bounded few fewer _ run.batchCount { commitment := c, published := r.1 } r.2 _ _ _ (run.bounded c r.1)) _ bound (few.start c p)).mono
    (by
      have := Nat.mul_le_mul_right bound run.few
      show limits.queries + (run.batchCount * bound + limits.parts * each) + bound ≤ limits.queries + (1 + limits.batches) * bound + limits.parts * each
      rw [Nat.add_mul 1, Nat.one_mul]
      change run.batchCount * bound ≤ limits.batches * bound at this
      omega) le_rfl
  few := run.few

theorem experiment_back {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (root : Commitment → I.Published → Tree I Out) (n : ℕ) :
    back root <$> W.experiment (scheduler root) (fun c p => (root c p).erase) n = W.start >>= fun s => (root s.1 s.2.1).out W n s.2.2 := by
  simp only [World.experiment, map_bind]
  exact bind_congr fun s => steps_back W _ n _ _ fun _ _ _ _ => rfl

/-! The real world -/

theorem lift_real (service : Service I) (k : α → Tree I Out) (n : ℕ) (σ : service.State) :
    ∀ x : RandomizedOracleAlgorithm α, (lift x k).out service.world n σ = x >>= fun a => (k a).out service.world n σ
  | .done _ => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => lift_real service k n σ (next d))
  | .sample b next => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => lift_real service k n σ (next d))

theorem build_real (service : Service I) (adversary : Adversary J) : ∀ n v own σ,
    (build e sched adversary n v own).out service.world n σ = (service.world.extend e).steps sched adversary n v (own, σ) := by
  induction adversary with
  | stop => exact fun _ _ _ _ => rfl
  | query x next ih =>
    intro n v own σ
    simp only [build, lift_real, ih, World.steps, World.extend, bind_assoc, pure_bind]
  | sample b next ih =>
    intro n v own σ
    simp only [build, Tree.out, ih, World.steps]
    rfl
  | nextBatch next ih =>
    intro n v own σ
    cases n with
    | zero => rfl
    | succ n =>
      rw [build, World.steps]
      cases sched v with
      | none => rfl
      | some b => simp only [Option.elim, Tree.out, lift_real, ih, World.extend, bind_assoc, pure_bind, shownAbove]
  | askPart i a next ih =>
    intro n v own σ
    rw [build, World.steps]
    cases asked : e.asks own i a <;> simp only [Option.elim, Tree.out, lift_real, ih, World.extend, bind_assoc, pure_bind, asked]

theorem real (service : Service I) (adversary) (n : ℕ) : (service.world.extend e).experiment sched adversary n =
    back (root e sched adversary n) <$> service.world.experiment (scheduler (root e sched adversary n)) (fun c p => (root e sched adversary n c p).erase) n := by
  rw [experiment_back]
  simp only [root, lift_real, build_real, World.experiment, World.extend, bind_assoc, pure_bind]

/-! The ideal world -/

variable {Now Later : Type} (X : ServiceSimulator I Now Later) (leak : Batch I.Mode → PMF (Now × Later)) (count : ℕ)

theorem lift_ideal (k : α → Tree I Out) (n : ℕ) (kept : List Later) : ∀ (x : RandomizedOracleAlgorithm α) (σ : X.State),
    (lift x k).out (X.world leak count) n (σ, kept) = (x.answeredBy X.query σ).bind fun r => (k r.1).out (X.world leak count) n (r.2, kept)
  | .done a, σ => (PMF.pure_bind (a, σ) fun r => (k r.1).out (X.world leak count) n (r.2, kept)).symm
  | .query x next, σ => (PMF.bind_map _ _ _).trans ((congrArg _ (funext fun r : Digest × X.State => lift_ideal k n kept (next r.1) r.2)).trans (PMF.bind_bind _ _ _).symm)
  | .sample _ next, σ => (congrArg (PMF.bind _) (funext fun d => lift_ideal k n kept (next d) σ)).trans (PMF.bind_bind _ _ _).symm

theorem build_ideal (adversary : Adversary J) : ∀ n v own σ kept q p, adversary.Bounded q p (List.length kept) →
    (build e sched adversary n v own).out (X.world leak count) n (σ, kept) =
      ((X.extend e).world (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) count).steps sched adversary n v ((own, σ), kept) := by
  induction adversary with
  | stop => exact fun _ _ _ _ _ _ _ _ => rfl
  | query x next ih =>
    intro n v own σ kept q p h
    rw [build, lift_ideal]
    refine Eq.trans ?_ (PMF.bind_map _ _ _).symm
    refine Eq.trans ?_ (PMF.bind_bind _ _ _).symm
    exact congrArg _ (funext fun r => Eq.symm ((PMF.pure_bind _ _).trans (ih _ _ _ _ _ _ _ _ (h.2 _)).symm))
  | sample b next ih =>
    intro n v own σ kept q p h
    exact congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ _ _ (h d))
  | nextBatch next ih =>
    intro n v own σ kept q p h
    cases n with
    | zero => rfl
    | succ n =>
      rw [build, World.steps]
      cases sched v with
      | none => rfl
      | some b =>
        refine (PMF.bind_bind _ _ _).trans (Eq.trans ?_ (PMF.bind_bind _ _ _).symm)
        refine congrArg _ (funext fun told => (PMF.bind_bind _ _ _).trans (Eq.trans ?_ ((PMF.bind_bind _ _ _).trans (PMF.bind_bind _ _ _)).symm))
        refine congrArg _ (funext fun made => (PMF.pure_bind _ _).trans ((lift_ideal ..).trans (Eq.trans ?_ (PMF.bind_bind _ _ _).symm)))
        refine congrArg _ (funext fun r => Eq.symm ((PMF.pure_bind _ _).trans ((PMF.pure_bind _ _).trans ?_)))
        exact (ih _ _ _ _ _ _ q p (by rw [List.length_append]; exact h _)).symm
  | askPart i a next ih =>
    intro n v own σ kept q p h
    have has : kept[i]? = some (kept[i]'h.2.1) := List.getElem?_eq_getElem h.2.1
    rw [build, World.steps]
    simp only [ServiceSimulator.world, has, bind, PMF.bind_map, ServiceSimulator.extend, PMF.bind_bind, pure, PMF.pure_bind, Function.comp_def]
    cases e.asks own i a with
    | none =>
      simp only [Option.elim, PMF.pure_bind]
      exact (lift_ideal X leak count ..).trans (congrArg _ (funext fun r => ih _ _ _ _ _ _ _ _ (h.2.2 _)))
    | some below =>
      simp only [Option.elim, Tree.out, has, bind, PMF.bind_map, Function.comp_def]
      exact congrArg _ (funext fun y => (lift_ideal X leak count ..).trans (congrArg _ (funext fun r => ih _ _ _ _ _ _ _ _ (h.2.2 _))))

theorem ideal (adversary) {q p : ℕ} (bounded : ∀ c u, Adversary.Bounded (adversary c u) q p 0) :
    ((X.extend e).world (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) count).experiment sched adversary count =
      ((X.world leak count).experiment (scheduler (root e sched adversary count)) (fun c p => (root e sched adversary count c p).erase) count).map
        (back (root e sched adversary count)) := by
  refine Eq.symm ((experiment_back (X.world leak count) _ count).trans ((PMF.bind_map _ _ _).trans (Eq.trans ?_ ((PMF.bind_map _ _ _).trans (PMF.bind_bind _ _ _)).symm)))
  refine congrArg _ (funext fun s => (lift_ideal X leak count ..).trans (Eq.trans ?_ (PMF.bind_bind _ _ _).symm))
  exact congrArg _ (funext fun r => Eq.symm ((PMF.pure_bind _ _).trans (build_ideal X leak count _ _ _ _ _ [] q p (bounded _ _)).symm))

theorem run_map {β : Type} (hash : Hash) (f : α → β) (x : RandomizedOracleAlgorithm α) : (f <$> x).run hash = (x.run hash).map f :=
  (congrArg (·.run hash) (bind_pure_comp f x).symm).trans (FlashProve.Wrap.rb hash x fun a => .done (f a))

variable {X leak} {error error' : ℝ≥0∞}

theorem extensionHides {service : Service I} (e : Extension I J) {bound each : ℕ} (few : e.AsksAtMost bound) (fewer : ∀ state batch ask below, (e.part state batch ask below).QueryBound each)
    (limits : Limits I.Mode) (hides : ZeroKnowledgeBy X service leak { limits with queries := limits.queries + (1 + limits.batches) * bound + limits.parts * each } error) :
    (service.world.extend e).SimulatedBy (X.extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) error := by
  intro run
  have near := (hides (below few fewer run)).1
  rw [Run.ideal, ideal X leak run.batchCount run.adversary run.bounded, real]
  simp only [statisticalDistance, Prob, run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back (root e run.scheduler run.adversary run.batchCount) ⁻¹' event) le_rfl).trans near

theorem triangle (a b c : Set α → ℝ≥0∞) : statisticalDistance a c ≤ statisticalDistance a b + statisticalDistance b c := by
  unfold statisticalDistance
  refine iSup_le fun e => max_le ((tsub_le_tsub_add_tsub (b := b e)).trans (add_le_add ?_ ?_))
    ((tsub_le_tsub_add_tsub (b := b e)).trans ((add_comm _ _).le.trans (add_le_add ?_ ?_)))
  all_goals first | exact (le_max_left _ _).trans (le_iSup (fun e => max (_ - _) (_ - _)) e) | exact (le_max_right _ _).trans (le_iSup (fun e => max (_ - _) (_ - _)) e)

theorem nearServiceHides {service : Service I} {world} {limits : Limits I.Mode}
    (near : service.world.Near world limits error') (simulated : world.SimulatedBy X leak limits error)
    (consistent : X.AnswersConsistently leak limits) : ZeroKnowledgeBy X service leak limits (error + error') :=
  fun run => ⟨(triangle _ _ _).trans ((add_le_add (near run) (simulated run)).trans (add_comm _ _).le), consistent run⟩

end VerifiableInference.Extending
