-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Sealed.lean: a service whose public bytes are made first, by queries to the hash function, and zero knowledge from any short table of answers. No protocol is named. -/
import KL.RideAlso
import KL.SealedLinks
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler Ride Prob HashCore.Hide.Twin2
variable {I : Interface} {X A B : Type} (first : RandomizedOracleAlgorithm X)
/-- The first step makes a value, which is published; then the service at this value runs, on the same hash function. -/
def Service.after (service : X → Service I) : Service (I.also X) where
  State := Σ x, (service x).State
  start := first.bind fun x => (service x).start.bind fun y => .done (y.1, (y.2.1, x), ⟨x, y.2.2⟩)
  batch state mode requests := ((service state.1).batch state.2 mode requests).bind fun y => .done (y.1, y.2.1, ⟨state.1, y.2.2⟩)
  part state batch ask := ((service state.1).part state.2 batch ask).bind fun y => .done (y.1, ⟨state.1, y.2⟩)
/-- The simulator runs the first step on uniform answers, and goes on from the table of these answers. -/
def ServiceSimulator.after (simulator : X → Table → ServiceSimulator I A B) : ServiceSimulator (I.also X) A B where
  State := Σ z : X × Table, (simulator z.1 z.2).State
  start n := (first.answeredBy Table.answer fun _ => none).bind fun z => ((simulator z.1 z.2).start n).map fun y => (y.1, (y.2.1, z.1), ⟨z, y.2.2⟩)
  query state input := ((simulator _ _).query state.2 input).map fun y => (y.1, ⟨state.1, y.2⟩)
  batch state mode requests told := ((simulator _ _).batch state.2 mode requests told).map fun y => (y.1, y.2.1, ⟨state.1, y.2.2⟩)
  part state batch ask told := ((simulator _ _).part state.2 batch ask told).map fun y => (y.1, ⟨state.1, y.2⟩)
namespace Sealed
def beside (x : X) (v : ServiceView I) : ServiceView (I.also X) := { v with published := (v.published, x) }
variable {limits : Limits I.Mode}
def given (run : Run (I.also X) limits) (x : X) : Run I limits :=
  ⟨fun v => run.scheduler (beside x v), fun c p => (run.adversary c (p, x)).without, run.batchCount, fun _ => run.fits _, fun _ _ => bounded_without _ _ _ _ (run.bounded ..), run.few⟩
abbrev real (s : Service I) (run : Run I limits) := s.world.experiment run.scheduler run.adversary run.batchCount
theorem steps {W : World PMF I} {W' : World PMF (I.also X)} (f : W.State → W'.State) (draw : W'.draw = W.draw) (query : ∀ s y, W'.query (f s) y = (W.query s y).map (Prod.map id f))
    (batch : ∀ s b, W'.batch (f s) b = (W.batch s b).map (Prod.map id f)) (part : ∀ s t a, W'.part (f s) t a = (W.part s t a).map (Prod.map id f)) (sched x) :
    ∀ (D : Adversary (I.also X)) k v s, W'.steps sched D k (beside x v) (f s) = (W.steps (fun v => sched (beside x v)) D.without k v s).map (beside x)
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => (PMF.pure_map ..).symm
  | .sample _ next, k, _, _ => by
    simp only [World.steps, Adversary.without, draw, bind, PMF.map_bind]; exact congrArg _ (funext fun i => .trans (by rfl) (steps f draw query batch part sched x (next i) k _ _))
  | .query _ next, k, _, _ => by
    simp only [World.steps, Adversary.without, query, bind, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun i => .trans (by rfl) (steps f draw query batch part sched x (next i.1) k _ _))
  | .askPart _ _ next, k, _, _ => by
    simp only [World.steps, Adversary.without, part, bind, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun i => .trans (by rfl) (steps f draw query batch part sched x (next i.1) k _ _))
  | .nextBatch next, k + 1, v, _ => by
    simp only [World.steps, Adversary.without]
    cases sched (beside x v); · exact (PMF.pure_map ..).symm
    simp only [batch, bind, PMF.map_bind, PMF.bind_map]; exact congrArg _ (funext fun i => .trans (by rfl) (steps f draw query batch part sched x (next i.1) k _ _))
variable {first} {s s' : X → Service I}
theorem real_eq (run : Run (I.also X) limits) (h) : (real (Service.after first s) run).run h = (first.bind fun x => (real (s x) (given run x)).bind fun v => .done (beside x v)).run h := by
  simp only [real, World.experiment, Service.world, Service.after, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
  erw [World.steps_at, World.steps_at]
  refine steps (W := (s x).world.at h) (W' := (Service.after first s).world.at h) (⟨x, ·⟩) rfl (fun _ _ => Eq.symm (PMF.pure_map ..)) (fun _ _ => ?_) (fun _ _ _ => Ride.run_map ..) _ x _ _ { commitment := _, published := _ } _
  simp only [World.at, Service.world, Service.after, bind, pure, Ride.run_map, PMF.map_comp]; rfl
theorem ideal_eq {sim : X → Table → ServiceSimulator I A B} {leak} (run : Run (I.also X) limits) :
    run.ideal (ServiceSimulator.after first sim) leak = (tabled first fun _ => none).bind fun z => ((given run z.1).ideal (sim z.1 z.2) leak).map (beside z.1) := by
  simp only [Run.ideal, World.experiment, ServiceSimulator.world, ServiceSimulator.after, bind, PMF.bind_bind, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun z => congrArg _ (funext fun y => ?_))
  refine steps (W := (sim z.1 z.2).world leak run.batchCount) (W' := (ServiceSimulator.after first sim).world leak run.batchCount) (Prod.map (⟨z, ·⟩) id) rfl (fun _ _ => ?_) (fun _ _ => ?_) (fun σ t _ => ?_) _ z.1 _ _ { commitment := _, published := _ } (_, [])
  · exact (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))
  · simp only [ServiceSimulator.world, ServiceSimulator.after, bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map]; rfl
  · obtain ⟨σ, l⟩ := σ; simp only [ServiceSimulator.world, Prod.map_apply, id]; cases l[t]?
    exacts [Eq.symm (PMF.pure_map ..), (PMF.map_comp ..).trans (Eq.symm (PMF.map_comp ..))]
theorem holds {P : X → Hash → ServiceView I → Prop} (k : ∀ x, HoldsInEveryRun (s x) limits (P x)) :
    HoldsInEveryRun (Service.after first s) limits fun h v => v.published.2 ∈ (first.run h).support ∧ P v.published.2 h v.without := fun run h v m => by
  obtain ⟨x, u, m⟩ := Ride.mem_bind (real_eq run h ▸ m :); obtain ⟨y, w, rfl⟩ := mem_map_run m
  exact ⟨u, k x _ h y w⟩
theorem mixed {α β : Type} (p : PMF α) {f g : α → PMF β} {ε} (k : ∀ a ∈ p.support, statisticalDistance (eventProbability (f a)) (eventProbability (g a)) ≤ ε) :
    statisticalDistance (eventProbability (p.bind f)) (eventProbability (p.bind g)) ≤ ε := by
  have one {f g : α → PMF β} (E) (k : ∀ a ∈ p.support, eventProbability (f a) E - eventProbability (g a) E ≤ ε) : eventProbability (p.bind f) E - eventProbability (p.bind g) E ≤ ε := by
    rw [tsub_le_iff_right, event_bind, event_bind, ← expect_const p ε, ← expect_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    by_cases z : a ∈ p.support; exacts [mul_le_mul_right (tsub_le_iff_right.1 (k a z)) _, by simp [(p.apply_eq_zero_iff a).2 z]]
  exact iSup_le fun E => max_le (one E fun a m => (le_max_left ..).trans ((le_iSup _ E).trans (k a m))) (one E fun a m => (le_max_right ..).trans ((le_iSup _ E).trans (k a m)))
theorem never {α β : Type} (p : PMF α) {f : α → PMF β} {E} (k : ∀ a ∈ p.support, eventProbability (f a) E = 0) : eventProbability (p.bind f) E = 0 :=
  (event_bind ..).trans (ENNReal.tsum_eq_zero.2 fun a => by by_cases m : a ∈ p.support; exacts [mul_eq_zero_of_right _ (k a m), by simp [(PMF.apply_eq_zero_iff ..).2 m]])
theorem lookup_program (l : List (BitString × Digest)) (x d) : Table.program (l.lookup ·) (x, d) = ((l ++ [(x, d)]).lookup ·) := funext fun y => by
  simp only [Table.program, List.lookup_append, List.lookup_cons, List.lookup_nil]; by_cases e : y = x; exacts [by simp [e], by simp [e, beq_false_of_ne e]]
theorem short : ∀ (a : RandomizedOracleAlgorithm X) n (l : List (BitString × Digest)), a.QueryBound n → ∀ z ∈ (tabled a (l.lookup ·)).support, ∃ l' : List _, l'.length ≤ l.length + n ∧ z.2 = (l'.lookup ·)
  | .done _, _, l, _, _, m => ⟨l, by omega, by cases (PMF.mem_support_pure_iff ..).1 m; rfl⟩
  | .query x next, n + 1, l, b, z, m => by
    obtain ⟨_, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨l', le, e⟩ := short _ n _ (b _) z (lookup_program l x d ▸ m :); exact ⟨l', by simp at le; omega, e⟩
  | .sample _ next, n, l, b, z, m => let ⟨i, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; short _ n l (by cases n <;> exact b i) z m
/-- Zero knowledge from every table of at most so many answers. -/
def FromTables (n : ℕ) (sim : Table → ServiceSimulator I A B) (s : Service I) (leak : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop :=
  ∀ l : List (BitString × Digest), l.length ≤ n → ZeroKnowledgeAtValuesBy (l.lookup ·) (sim (l.lookup ·)) s leak limits ε
theorem hides {n ε} {sim : X → Table → ServiceSimulator I A B} {leak} (few : first.QueryBound n) (k : ∀ x, FromTables n (sim x) (s x) leak limits ε) :
    ZeroKnowledgeBy (ServiceSimulator.after first sim) (Service.after first s) leak limits ε := fun run => by
  have each z (m : z ∈ (tabled first fun _ => none).support) := let ⟨l, le, e⟩ := short first n [] few z m; (e ▸ k z.1 l (by simpa using le) (given run z.1) :)
  have e : VerifiableInference.Prob (real (Service.after first s) run) = ProbWithValues (fun _ => none) (first.bind fun x => (real (s x) (given run x)).bind fun v => .done (beside x v)) := funext fun E => by
    simp only [VerifiableInference.Prob, real_eq]; rfl
  intro ideal
  rw [show ideal = _ from ideal_eq run]
  refine ⟨?_, ?_⟩
  · erw [e, AtStart.values_lrun, lrun_tabled, tabled_bind, PMF.map_bind]
    refine mixed _ fun z m => iSup_le fun E => le_trans ?_ ((le_iSup _ (beside z.1 ⁻¹' E)).trans (each z m).1)
    rw [← lrun_tabled, show eventProbability (HashCore.ZK.lrun ..) E = _ from (congrFun (AtStart.values_lrun ..) E).symm]
    simp only [ProbWithValues, Ride.run_map, event_map']; rfl
  · exact never _ fun z m => (event_map' ..).trans (each z m).2
variable {n ε} {sim : Table → ServiceSimulator I A B} {t : Service I} {leak}
theorem FromTables.mono {ε'} (k : FromTables n sim t leak limits ε) (le : ε ≤ ε') : FromTables n sim t leak limits ε' := fun l few run => (k l few run).imp_left (·.trans le)
open Twin2 in
theorem filled (names : List Compiler.Bytes) (blind : ∀ (run : Run I limits) name T, (fill (pieceInput name) T).bind (fun T => run.ideal (sim T) leak) = run.ideal (sim T) leak)
    (k : ∀ string, Drawn names string → ∀ l : List _, l.length ≤ n → let v y := (stringValues names string y).orElse fun _ => l.lookup y; ZeroKnowledgeAtValuesBy v (sim v) t leak limits ε) : FromTables n sim t leak limits ε := fun l few => by
  have all : ∀ rest ⊆ names, ∀ T : Table, (∀ y ∉ stringInputs names, T y = l.lookup y) → (∀ name ∈ names, name ∈ rest ∨ (T (pieceInput name)).isSome) → ZeroKnowledgeAtValuesBy T (sim T) t leak limits ε := fun rest => by
    induction rest with
    | nil =>
      intro _ T off on
      have := k _ ⟨fun name => (T (pieceInput name)).getD default, rfl⟩ l few
      rwa [show (fun y => (stringValues ..).orElse _) = T from funext fun y => ?_] at this
      by_cases m : y ∈ stringInputs names; swap; · rw [stringValues_off _ _ m, off y m]; rfl
      obtain ⟨x, u, rfl⟩ := List.mem_map.1 m; obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 ((on x u).resolve_left nofun)
      erw [stringValues_at _ _ u, e]; rfl
    | cons x rest ih =>
      intro sub T off on run
      have each T' (m : T' ∈ (fill (pieceInput x) T).support) := ih (List.subset_of_cons_subset sub) T' (fun y o => by
          obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact (program_off _ (by rintro rfl; exact o (List.mem_map_of_mem (sub (.head _)))) _).trans (off y o))
        (fun y u => by
          obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
          obtain (_ | ⟨_, v⟩) | v := on y u; exacts [.inr (by rw [program_at]; rfl), .inl v, .inr (by simp [Table.program, v])]) run
      have lazy : (fill (pieceInput x) T).bind (HashCore.ZK.lrun (real t run)) = HashCore.ZK.lrun (real t run) T := by
        rw [funext (lrun_tabled _), ← PMF.map_bind, lazy_answeredBy, PMF.map_bind]; simp only [PMF.map_comp]; exact congrArg _ (funext fun _ => PMF.map_const ..)
      simp only [AtStart.values_lrun] at each ⊢
      have b := blind run x T; rw [Run.ideal] at b; erw [← lazy, ← b]
      exact ⟨mixed _ (each · · |>.1), never _ (each · · |>.2)⟩
  exact all names (.refl _) _ (fun _ _ => rfl) fun _ => .inl
section
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)} {bounds sizes} {limits : Limits T.Mode} (hides : honest.Hides leak limits.admits bounds) (even : hides.abort = fun _ => bounds.abort) (form : honest.Form limits.admits sizes)
  (bitChecks : (protocol honest.first).safeguard.isSome) {x} (valid : honest.Valid x) (n : ℕ)
theorem even_atSalts (honest : Honest protocol Secrets Tape Report) (σ τ) {admits} (h : honest.Hides leak admits bounds) : ∃ k : (honest.atSalts σ τ).Hides leak admits bounds, k.abort = h.abort :=
  let ⟨k⟩ := hides_atSalts honest σ τ h
  ⟨{ k with
    abort := h.abort, rare := h.rare
    abortOffline := fun secrets string coins long => (tsum_congr fun r => congrArg (_ * List.sum ·) (map_held' honest 0 0 _ _ _ _ (r, σ r) _ fun _ _ => dropped_salted _ _)).le.trans (h.abortOffline secrets string coins long)
    abortOnline := fun before run => (tsum_congr fun tape => congrArg (_ * ·) ((congrArg (·.2.dropped) (attempt_ofUnsalted honest 0 0 before (σ before.randomness) (tape, τ _ tape))).trans (dropped_salted _ _))).le.trans
      (h.abortOnline before ⟨run.1, run.2.1, run.2.2.1, (kept_ofUnsalted honest 0 0 _ _ _ _ (_, σ _)).mp run.2.2.2⟩) }, rfl⟩
include even form bitChecks valid
theorem core : FromTables n (honest.simulator ·) (honest.service x) (leak x) limits (hidingError bounds sizes (protocol honest.first).model.copies limits.batches (limits.queries + n)) :=
  filled _ (fun _ => Twin2.ideal_fill honest _ _ _ _ _) fun string drawn l few run => (Twin2.atDrawn honest limits hides form (.inr bitChecks) x valid string drawn.coins drawn l run).imp_left
    (·.trans (by rw [even]; unfold hidingError; dsimp only; gcongr))
theorem coreLinked {later budget opens} (links : honest.HidesLinks later hides budget.links opens) (form' : honest.FormLinks later budget.links limits.admits sizes) (room : budget.links * opens ≤ bounds.spare) :
    FromTables n (fun T => (honest.linkingSimulator later T).within budget) ((honest.linkingService later x).within budget) (leakWithLinks (leak x)) limits.withLinks
      (hidingErrorWithLinks bounds sizes (protocol honest.first).model.copies budget limits.batches (limits.queries + n)) :=
  filled _ (fun _ => Twin2.linkedIdeal_fill honest later budget _ _ _ _ _) fun string drawn l few run => (Twin2.atTableL honest later hides form links form' room (.inr bitChecks) valid drawn l run).imp_left
    (·.trans (by rw [even]; unfold hidingErrorWithLinks; dsimp only; gcongr))
end
end Sealed
end VerifiableInference
