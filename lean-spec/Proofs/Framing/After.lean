-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Earlier.Framings
import Proofs.Keys.Top
import Proofs.Prover.Hides

/-! A service after an algorithm: completeness holds result by result, and zero knowledge comes from the implementation's. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Keys
open Proofs.Wrapper (Wrapper SameViews)
variable {I : Interface} {X A B : Type} {limits : Limits I.Mode}

def beside (x : X) (v : ServiceView I) : ServiceView (I.also X) := { v with published := (v.published, x) }

def without : Adversary (I.also X) → Adversary I
  | .stop => .stop
  | .query i k => .query i fun d => without (k d)
  | .sample b k => .sample b fun d => without (k d)
  | .nextBatch k => .nextBatch fun d => without (k d)
  | .ask i a k => .ask i a fun d => without (k d)

theorem bounded_without (a : Adversary (I.also X)) : ∀ q r seen, a.Bounded q r seen → (without a).Bounded q r seen := by
  induction a with
  | stop => exact fun _ _ _ => id
  | query _ _ ih => exact fun _ _ _ b => ⟨b.1, fun d => ih d _ _ _ (b.2 d)⟩
  | sample _ _ ih => exact fun _ _ _ b d => ih d _ _ _ (b d)
  | nextBatch _ ih => exact fun _ _ _ b d => ih d _ _ _ (b d)
  | ask _ _ _ ih => exact fun _ _ _ b => ⟨b.1, b.2.1, fun d => ih d _ _ _ (b.2.2 d)⟩

/-- A run, once the algorithm has returned this result. -/
def given (run : Run (I.also X) limits) (x : X) : Run I limits :=
  ⟨fun v => run.scheduler (beside x v), fun c p => without (run.adversary c (p, x)), run.batchCount, fun _ => run.fits _,
    fun _ _ => bounded_without _ _ _ _ (run.bounded ..), run.few⟩

abbrev real (Z : Service I) (run : Run I limits) (h : Hash) := (Z.world.experiment run.scheduler run.adversary run.batchCount).run h

variable (first : RandomizedAlgorithm X) (Z : X → Service I) (h : Hash)

theorem after_start : (worldAt (Service.after first none Z) h).start =
    (first.run h).bind fun x => ((Z x).start.run h).map fun r => (r.1, (r.2.1, x), ⟨x, r.2.2⟩) :=
  (RandomizedAlgorithm.run_bind ..).trans (congrArg _ (funext fun x => RandomizedAlgorithm.run_map h (Z x).start _))

theorem after_batch (x s b) : (worldAt (Service.after first none Z) h).batch ⟨x, s⟩ b =
    ((worldAt (Z x) h).batch s b).map fun r => (r.1, ⟨x, r.2⟩) := by
  simp only [Service.after, Option.elim_none, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.map_bind,
    PMF.pure_map, PMF.map_comp]; rfl

theorem after_bitCheck (x s i a) : (worldAt (Service.after first none Z) h).ask ⟨x, s⟩ i a =
    ((worldAt (Z x) h).ask s i a).map fun r => (r.1, ⟨x, r.2⟩) := RandomizedAlgorithm.run_map h ((Z x).ask s i a) _

theorem after_steps (sch x) (adv : Adversary (I.also X)) : ∀ n v s, (worldAt (Service.after first none Z) h).steps sch adv n (beside x v) ⟨x, s⟩ =
    ((worldAt (Z x) h).steps (fun v => sch (beside x v)) (without adv) n v s).map (beside x) := by
  induction adv with
  | stop => intros; rw [without, steps_stop, steps_stop, PMF.pure_map]
  | query i k ih => intro n v s; rw [without, steps_query, steps_query, PMF.pure_bind, PMF.pure_bind]; exact ih (h i) n { v with trace := v.trace ++ [(i, h i)] } s
  | sample b k ih =>
    intro n v s; rw [without, steps_sample, steps_sample, PMF.map_bind]
    exact congrArg _ (funext fun d => ih d n { v with randomSamples := v.randomSamples ++ [d.val] } s)
  | ask i a k ih =>
    intro n v s; rw [without, steps_bitCheck, steps_bitCheck, after_bitCheck, PMF.map_bind, PMF.bind_map]
    exact congrArg _ (funext fun d => ih d.1 n { v with asks := v.asks ++ [(i, a, d.1)] } d.2)
  | nextBatch k ih =>
    rintro (_ | n) v s
    · rw [without, steps_zero, steps_zero, PMF.pure_map]
    rw [without, steps_batch, steps_batch]
    cases sch (beside x v) with
    | none => exact (PMF.pure_map ..).symm
    | some b =>
      rw [Option.elim_some, Option.elim_some, after_batch, PMF.map_bind, PMF.bind_map]
      exact congrArg _ (funext fun d => ih d.1 n { v with batches := v.batches ++ [d.1] } d.2)

theorem after_real (run : Run (I.also X) limits) : real (Service.after first none Z) run h =
    (first.run h).bind fun x => (real (Z x) (given run x) h).map (beside x) := by
  simp only [real, run_experiment, experiment_eq]
  refine (congrArg (PMF.bind · _) (after_start first Z h)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun x => ?_)))
  rw [PMF.bind_map, PMF.map_bind]
  exact congrArg _ (funext fun r => after_steps first Z h _ x _ _ { commitment := r.1, published := r.2.1 } _)

variable {first Z}

theorem after_holds {property} (each : ∀ x, HoldsInEveryRun (Z x) limits (property x)) (keys) :
    HoldsInEveryRun (Service.after first keys Z) limits (AtResult first property) := by
  have : HoldsInEveryRun (Service.after first none Z) limits (AtResult first property) := fun run h v m => by
    obtain ⟨x, made, m⟩ := (PMF.mem_support_bind_iff ..).1 ((congrArg (v ∈ PMF.support ·) (after_real first Z h run)).mp m)
    obtain ⟨u, seen, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨made, each x (given run x) h u seen⟩
  cases keys with
  | none => exact this
  | some K => exact keyed_holds (I := I.also X) K this

theorem after_same {Z' : X → Service I} (each : ∀ x, SameViews (Z x) (Z' x) limits) :
    SameViews (Service.after first none Z) (Service.after first none Z') limits := fun run h =>
  (after_real first Z h run).trans (.trans (congrArg _ (funext fun x => congrArg _ (each x (given run x) h))) (after_real first Z' h run).symm)

theorem after_drawn {n} (Z : X → Fin (n + 1) → Service I) : SameViews (Service.after first none fun x => .drawn none (Z x))
    (.drawn none fun i => Service.after first none (Z · i)) limits := fun run h => by
  rw [drawn_real]
  refine (after_real first _ h run).trans (.trans ?_ (congrArg _ (funext fun i => (after_real first _ h run).symm)))
  simp only [real, drawn_real, PMF.map_bind]
  exact PMF.bind_comm ..

section wrapped
variable {J : VerifiableInference.Interface} (W : Wrapper J I)

@[reducible] def also (X : Type) : Wrapper (J.also X) (I.also X) :=
  ⟨W.State, W.mode, W.ask, fun p => (((W.start p.1).1, p.2), (W.start p.1).2), W.input, W.batch, W.part⟩

theorem after_wrapped (T : X → VerifiableInference.Service J) :
    SameViews (Service.after first none fun x => W.service (T x)) ((also W X).service (.after first.toSrc T)) limits := fun run h => by
  rw [run_experiment, run_experiment]
  have last {α β : Type} (a : VerifiableInference.RandomizedOracleAlgorithm α) (f : α → β) :
      (a.bind fun y => .done (f y)).run h = (a.run h).map f := Src.run_bind h a _
  refine Mirrors.experiment (V := worldAt (Service.after first none fun x => W.service (T x)) h)
    (W := worldAt ((also W X).service (.after first.toSrc T)) h) (R := fun s t => s = ⟨t.1.1, t.1.2, t.2⟩) ⟨rfl, ?_, ?_, ?_⟩ ?_ ..
  · rintro _ t rfl i
    exact .of_eq (fun r => (r.1, ⟨r.2.1.1, r.2.1.2, r.2.2⟩)) (by simp only [PMF.pure_map]) fun _ => ⟨rfl, rfl⟩
  · rintro _ t rfl b
    refine .of_eq (fun r => (r.1, ⟨r.2.1.1, r.2.1.2, r.2.2⟩)) ?_ fun _ => ⟨rfl, rfl⟩
    rw [after_batch]
    refine (congrArg (fun p => (PMF.map _ p).map _) (W.run_batch ..)).trans (.trans ?_ (congrArg (fun p => (PMF.map _ p).map _) ((also W X).run_batch ..)).symm)
    simp only [VerifiableInference.Service.after, last, PMF.map_comp]; rfl
  · rintro _ t rfl i a
    refine .of_eq (fun r => (r.1, ⟨r.2.1.1, r.2.1.2, r.2.2⟩)) ?_ fun _ => ⟨rfl, rfl⟩
    rw [after_bitCheck]
    refine (congrArg (PMF.map _) (W.run_bitCheck ..)).trans (.trans ?_ (congrArg (PMF.map _) ((also W X).run_bitCheck ..)).symm)
    simp only [VerifiableInference.Service.after, last, PMF.map_comp]; rfl
  · refine .of_eq (fun r => (r.1, r.2.1, ⟨r.2.2.1.1, r.2.2.1.2, r.2.2.2⟩)) ?_ fun _ => ⟨rfl, rfl, rfl⟩
    rw [after_start]
    refine .trans ?_ (congrArg (PMF.map _) (((also W X).run_start ..).trans (congrArg _ (Src.run_bind h first.toSrc _)))).symm
    simp only [PMF.map_bind, RandomizedAlgorithm.run_toSrc]
    refine congrArg _ (funext fun x => (congrArg (PMF.map _) (W.run_start ..)).trans ?_)
    simp only [last, PMF.map_comp]; rfl

/-- From the implementation's zero knowledge after the algorithm to the page's. -/
theorem after_hides {A' B' : Type} {leak : Batch I.Mode → PMF (A × B)} {leak' : VerifiableInference.Batch J.Mode → PMF (A' × B')}
    (f : I.Mode → List ClientRequest → A → A') (g : I.Mode → B → B') {limits'} (fits : W.Fits limits limits') {T : X → VerifiableInference.Service J}
    (same : ∀ x, SameViews (Z x) (W.service (T x)) limits)
    (leaks : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) →
      leak' (W.srcBatch b) = (leak b).map fun x => (f b.mode b.corrupted x.1, g b.mode x.2)) {sim ε}
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after first.toSrc T) leak' limits' ε) :
    ZeroKnowledgeBy ((also W X).simulator sim f g) (Service.after first none Z) leak limits ε :=
  (((after_same same).trans (after_wrapped W T)).zeroKnowledgeBy ..).2
    ((also W X).zeroKnowledgeBy f g ⟨fits.1, fits.2, fits.3, fits.4⟩ leaks z)

end wrapped

/-! Drawn services and keys. -/

theorem asksAt_after {n a b} (few : first.QueryBound n) (each : ∀ x, AsksAt (Z x) a b) : AsksAt (Service.after first none Z) (n + a) b := by
  refine ⟨(bound_iff.1 few).bind fun l x short => ?_, fun ⟨x, s⟩ m r => ((each x).batch s m r).map fun _ => ⟨_, rfl⟩,
    fun ⟨x, s⟩ j a => bound_before ((each x).bitCheck s j a) fun _ => bound_pure _ _⟩
  refine Paths.map (P := fun l' => (l ++ l').toFinset.card ≤ n + a) ((each x).start.mono fun l' _ k => ?_) fun _ => ⟨_, rfl⟩
  rw [List.toFinset_append]
  exact (Finset.card_union_le ..).trans (add_le_add (l.toFinset_card_le.trans short) k)

theorem asksAt_of {Z : Service I} {a b} (few : Asks Z a b) : AsksAt Z a b :=
  ⟨(bound_iff.1 few.start).mono fun l _ => l.toFinset_card_le.trans,
    fun s m r => (bound_iff.1 (few.batch s m r)).mono fun l _ => l.toFinset_card_le.trans, few.bitCheck⟩

theorem after_keys {n} {Z : X → Fin (n + 1) → Service I} {S : Fin (n + 1) → ServiceSimulator (I.also X) A B} {leak e p a b m}
    (each : ∀ i, ZeroKnowledgeBy (S i) (Service.after first none (Z · i)) leak limits e) (few : first.QueryBound m) (asks : ∀ x i, AsksAt (Z x i) a b)
    (le : priceOf (limits.queries + limits.batches * (b + 2) + (m + a) + 2) (16 * limits.batches + 1024) ≤ p) (keys) :
    ZeroKnowledgeBy (drawnSimulator S) (Service.after first keys fun x => .drawn none (Z x)) leak limits (e + if keys.isSome then p else 0) := by
  have z := ((after_drawn (first := first) Z).zeroKnowledgeBy ..).2 (drawn_hides each)
  cases keys with
  | none => exact hides_mono z le_self_add
  | some K =>
    exact hides_mono (keyed_hides_at (I := I.also X) K (first := 1024) (later := 16) (asksAt_after few fun x => .drawn (asks x))
      (fun _ _ _ => by split <;> omega) le_rfl z) (add_le_add le_rfl le)

/-! The honest services, behind the algorithm and the implementation's first step. -/

section honest
open Proofs.Prover
open Proofs.Wrapper (Couples)
open FlashProve.Compiler (endRule proofsOnly)
variable {J : VerifiableInference.Interface} (W : Wrapper J I) {Y : Type}

@[reducible] def above (π : Y → X) : Wrapper (J.also Y) (I.also X) :=
  ⟨W.State, W.mode, W.ask, fun p => (((W.start p.1).1, π p.2), (W.start p.1).2), W.input, W.batch, W.part⟩

theorem couples_over {both : VerifiableInference.RandomizedOracleAlgorithm Y} {s : Y → VerifiableInference.Service J} {h} {π : Y → X} {e : X → Y} (back : ∀ x, π (e x) = x)
    (law : both.run h = (first.run h).map e) (c : ∀ x, ∃ R, Couples (Z x) (W.service (s (e x))) limits h R) :
    ∃ R, Couples (Service.after first none Z) ((above W π).service (.after both s)) limits h R := by
  choose R c using c
  refine ⟨fun n a t => ∃ b, t = (⟨e a.1, b.1⟩, b.2) ∧ R a.1 n a.2 b, ?_, ?_, ?_⟩
  · rw [Wrapper.Wrapper.run_start]
    rw [show (Service.after first none Z).start.run h = _ from after_start first Z h]
    erw [Prover.after_start, law, PMF.bind_map, PMF.map_bind]
    refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_
    rintro x - _ - rfl
    have := (c x).start; rw [Wrapper.Wrapper.run_start] at this
    erw [PMF.map_comp]
    exact (this.map (g := fun r => (r.1, (r.2.1, π (e x)), ⟨e x, r.2.2.1⟩, r.2.2.2)) fun a _ b _ k => ⟨k.1, Prod.ext k.2.1 (back x).symm, _, rfl, k.2.2⟩).cast rfl (PMF.map_comp ..)
  · rintro n ⟨x, a⟩ _ m l ⟨b, rfl, r⟩ lt ok
    have := (c x).batch n a b m l r lt ok; rw [Wrapper.Wrapper.run_batch] at this ⊢
    erw [run_bind', PMF.map_bind]; simp only [run_done, PMF.pure_map]
    exact (this.map (f := fun r => (r.1, r.2.1, ⟨x, r.2.2⟩)) (g := fun r => (r.1, r.2.1, ⟨e x, r.2.2.1⟩, r.2.2.2)) fun a _ b _ k => ⟨k.1, k.2.1, _, rfl, k.2.2⟩).cast
      (RandomizedAlgorithm.run_map h ((Z x).batch a m l) _).symm (PMF.map_comp ..)
  · rintro n ⟨x, a⟩ _ i what ⟨b, rfl, r⟩ lt
    have := (c x).bitCheck n a b i what r lt; rw [Wrapper.Wrapper.run_bitCheck] at this ⊢
    erw [run_bind', PMF.map_bind]; simp only [run_done, PMF.pure_map]
    exact (this.map (f := fun r => (r.1, ⟨x, r.2⟩)) (g := fun r => (r.1, ⟨e x, r.2.1⟩, r.2.2)) fun a _ b _ k => ⟨k.1, _, rfl, k.2⟩).cast
      (RandomizedAlgorithm.run_map h ((Z x).ask a i what) _).symm (PMF.map_comp ..)

variable {P : HolographicProtocol} {H : HonestProvers P} {secrets : P.Secrets} {Mode : Type} (μ : P.BatchLayout → Mode) (π : Y → X)

def plainAfter (sim : VerifiableInference.ServiceSimulator ((shownProofs Mode).also Y) (List Bool × List ℕ) (List ℕ)) :
    ServiceSimulator (P.interface.also X) (List (Option ℕ × ℕ)) (List ℕ) :=
  (above (plainWrapper μ) π).simulator (sim.grading classes)
    (fun _ _ told => (told.map (·.1), told.map (·.1.isSome), told.map (·.2))) fun _ => id

def linkAfter (sim : VerifiableInference.ServiceSimulator ((shownTurns Mode).also Y)
    (Option (List Bool × List ℕ)) (Option (List ℕ))) : ServiceSimulator (P.interface.withRenewals.also X) (List (Option ℕ × ℕ)) (List ℕ) :=
  (above (linkWrapper μ) π).simulator (sim.grading classes)
    (fun move _ told => (told.map (·.1), Option.map (fun _ => (told.map (·.1.isSome), told.map (·.2))) move))
    fun move verdicts => Option.map (fun _ => verdicts) move

variable {μ π} {relation : Mode → List Token → List Token → Prop} {reports : Mode → List VerifiableInference.ClientRequest → List ℕ}
  {admits : P.BatchLayout → List ClientRequest → Prop} {admits' : Mode → List VerifiableInference.ClientRequest → Prop}
  {batches queries bitChecks : ℕ} {ε : ℝ≥0∞}
  (related : ∀ p requests, admits p requests → ∀ text ∈ H.scored secrets.1 requests, relation (μ p) text.1 text.2 ↔ P.ValidOutput secrets.1 text.1 text.2)
  (admitted : ∀ p requests, admits p requests → admits' (μ p) (classed H secrets.1 requests))
  (verdicts : ∀ p requests, admits p requests → reports (μ p) (classed H secrets.1 requests) =
    (List.range (P.maxBatchSize p)).map (P.bitsAt p secrets.1 secrets.2 (H.scored secrets.1 requests)))
  (widest : Widest P secrets.1) {both : VerifiableInference.RandomizedOracleAlgorithm Y} {e : Hash → X → Y} (back : ∀ h x, π (e h x) = x)
  (law : ∀ h, both.run h = (first.run h).map (e h))
include related admitted verdicts widest back law

theorem plain_after {Z : X → Service P.interface} {s : Y → VerifiableInference.Service (shownProofs Mode)} {sim}
    (c : ∀ h x, ∃ R, Couples (Z x) ((plainWrapper μ).service ((s (e h x)).grading (scoring H secrets.1))) ⟨admits, batches, queries, bitChecks⟩ h R)
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after both s) (tellsOf relation reports) ⟨admits', batches, queries + batches, bitChecks⟩ ε) :
    ZeroKnowledgeBy (plainAfter μ π sim) (Service.after first none Z) (H.leakWithBits secrets) ⟨admits, batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_over _ (s := fun y => (s y).grading (scoring H secrets.1)) (back h) (law h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := gradedAfter (scoring H secrets.1) z (admits := fun m l => admits' m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  exact Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fun p l a => (congrArg (admits' (μ p)) (tag_eq H secrets.1 (μ p) l)).mpr (admitted p l a), le_rfl, le_rfl, .inl le_rfl⟩
    (leaks_plain related verdicts widest) z

theorem links_after {Z : X → Service P.interface.withRenewals} {s : Y → VerifiableInference.Service (shownTurns Mode)} {sim}
    (c : ∀ h x, ∃ R, Couples (Z x) ((linkWrapper μ).service ((s (e h x)).grading (scoring H secrets.1)))
      ⟨fun move requests => move.elim (requests = []) (admits · requests), batches, queries, bitChecks⟩ h R)
    (z : VerifiableInference.ZeroKnowledgeBy sim (.after both s) (VerifiableInference.leakWithLinks (tellsOf relation reports))
      (.withLinks ⟨admits', batches, queries + batches, bitChecks⟩) ε) :
    ZeroKnowledgeBy (linkAfter μ π sim) (Service.after first none Z) (H.renewingLeak secrets)
      ⟨fun move requests => Option.elim move (requests = []) (admits · requests), batches, queries, bitChecks⟩ ε := by
  refine ((SameViews.of_couples fun h => couples_over _ (s := fun y => (s y).grading (scoring H secrets.1)) (back h) (law h) (c h)).zeroKnowledgeBy ..).2 ?_
  have z := gradedAfter (scoring H secrets.1) z
    (admits := fun m l => (VerifiableInference.Limits.withLinks ⟨admits', 0, 0, 0⟩).admits m (l.map ((scoring H secrets.1).tag m))) (fun _ _ => id) fun _ _ => trivial
  exact Wrapper.Wrapper.zeroKnowledgeBy _ _ _ ⟨fits_links admitted, le_rfl, le_rfl, .inl le_rfl⟩ (leaks_links related verdicts widest) z

end honest
end Proofs.Framing
