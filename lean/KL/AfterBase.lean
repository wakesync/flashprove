-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AfterBase.lean: chances under a hash function with a short table of given answers. After KL/RideMarks and KL/StarKeyed. -/
import KL.KitsFleet
import KL.Sealed
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK
open HashCore.Hide.Twin2.Addr (labLaw)
/-- The simulator of a program, begun on a table of answers. -/
def Program.simulatorFrom {I A B} (P : Program I A B) (table : VerifiableInference.Table) : ServiceSimulator I A B :=
  { P.simulator with start _ := (P.start.answeredBy Table.answer table).map fun z => (z.1.1, z.1.2.1, z.1.2.2, z.2) }
theorem mixedAt {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : α → ℝ≥0∞} (k : ∀ a ∈ p.support, statisticalDistance (eventProbability (f a)) (eventProbability (g a)) ≤ ε a) :
    statisticalDistance (eventProbability (p.bind f)) (eventProbability (p.bind g)) ≤ expect p ε := by
  have one {f g : α → PMF β} (E) (k : ∀ a ∈ p.support, eventProbability (f a) E - eventProbability (g a) E ≤ ε a) : eventProbability (p.bind f) E - eventProbability (p.bind g) E ≤ expect p ε := by
    rw [tsub_le_iff_right, event_bind, event_bind, ← expect_add]
    exact expect_mono_support _ fun a z => tsub_le_iff_right.1 (k a z)
  exact iSup_le fun E => max_le (one E fun a m => (le_max_left ..).trans ((le_iSup _ E).trans (k a m))) (one E fun a m => (le_max_right ..).trans ((le_iSup _ E).trans (k a m)))
theorem even_unsalted {T : ServiceTypes} {G V X R : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} {honest : Honest P X Tape R} (trees leaves) {leak admits bounds} (h : honest.Hides leak admits bounds) :
    ∃ k : (honest.ofUnsalted trees leaves).Hides leak admits bounds, k.abort = h.abort :=
  let ⟨k⟩ := (hides_ofUnsalted_iff _ trees leaves leak admits bounds).2 ⟨h⟩
  ⟨{ k with
    abort := h.abort, rare := h.rare
    abortOffline := fun secrets string coins long => (abort_offline _ trees leaves _ _ _).le.trans (h.abortOffline secrets string coins long)
    abortOnline := fun after run => let before : Compiler.Before T X := { after with randomness := after.randomness.1 }
      (abort_online _ trees leaves before after.randomness.2).le.trans (h.abortOnline before ((runs_ofUnsalted _ trees leaves before _ admits).1 run).1) }, rfl⟩
theorem steps_from {I : Interface} (W : World PMF I) (a sched) : ∀ (D : Adversary I) k v s, ({ W with start := a } : World PMF I).steps sched D k v s = W.steps sched D k v s
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => rfl
  | .query _ next, _, _, _ | .sample _ next, _, _, _ | .askPart _ _ next, _, _, _ => congrArg _ (funext fun _ => steps_from W a sched (next _) ..)
  | .nextBatch next, k + 1, v, _ => by simp only [World.steps]; cases sched v; exacts [rfl, congrArg (PMF.bind _) (funext fun _ => steps_from W a sched (next _) ..)]
namespace At
/-- Answers that are given. -/
class Given where
  list : Entries
variable [Given] {K α β : Type}
abbrev table : VerifiableInference.Table := (Given.list.lookup ·)
abbrev size : ℕ := Given.list.length
def law : MeasureTheory.Measure Hash := uniformRandomOracle.map (ovr table)
instance : MeasureTheory.IsProbabilityMeasure law := MeasureTheory.Measure.isProbabilityMeasure_map (measurable_ovr _).aemeasurable
def Chance (a : ROA α) (E : Set α) : ℝ≥0∞ := ∫⁻ h, eventProbability (a.run h) E ∂law
theorem chance_eq (a : ROA α) : Chance a = ProbWithValues table a := funext fun E => MeasureTheory.lintegral_map (FlashProve.Proof.measurable_run E a) (measurable_ovr _)
theorem prob_eq_lrun (a : ROA α) (E : Set α) : Chance a E = pr (lrun a table) E := by rw [chance_eq, Twin2.AtStart.values_lrun]
theorem prob_le_one (a : ROA α) (E : Set α) : Chance a E ≤ 1 := (prob_eq_lrun a E).trans_le (event_le_one ..)
theorem prob_quiet {a : ROA α} (b : a.QueryBound 0) (k : α → ROA β) (E : Set β) :
    Star.At.Chance (a.bind k) E = expect (lawOf a) fun x => Star.At.Chance (k x) E := by
  simp only [prob_eq_lrun, pr_eq_expect]
  induction a with
  | done x => simp [RandomizedOracleAlgorithm.bind, lawOf, RandomizedOracleAlgorithm.run, expect_pure]
  | query x k => exact b.elim
  | sample c next ih =>
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [RandomizedOracleAlgorithm.bind, lrun, lawOf, RandomizedOracleAlgorithm.run, expect_bind]
    exact expect_congr _ fun i => ih i (b i)
theorem prob_mono {a : ROA α} {b : ROA β} {E F} (le : ∀ h, eventProbability (a.run h) E ≤ eventProbability (b.run h) F) : Star.At.Chance a E ≤ Star.At.Chance b F :=
  MeasureTheory.lintegral_mono le
theorem prob_add {γ : Type} (a : ROA α) (E : Set α) {b : ROA γ} {F} {G : Hash → ℝ≥0∞} (le : ∀ h, eventProbability (b.run h) F ≤ eventProbability (a.run h) E + G h) :
    Star.At.Chance b F ≤ Star.At.Chance a E + ∫⁻ h, G h ∂Star.At.law :=
  (MeasureTheory.lintegral_mono le).trans_eq (MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run E a) _)
theorem prob_union (a : ROA α) (E F : Set α) : Star.At.Chance a (E ∪ F) ≤ Star.At.Chance a E + Star.At.Chance a F :=
  prob_add a E fun _ => MeasureTheory.measure_union_le _ _
theorem prob_compl (a : ROA α) (E : Set α) : Star.At.Chance a E + Star.At.Chance a Eᶜ = 1 := by
  rw [prob_eq_lrun, prob_eq_lrun, pr_eq_expect, pr_eq_expect, ← expect_add]
  exact (expect_congr _ fun x => by by_cases c : x ∈ E <;> simp [c]).trans (expect_const _ 1)
theorem distance_le {a b : ROA α} {ε : ℝ≥0∞} (le : ∀ E, Star.At.Chance a E ≤ Star.At.Chance b E + ε) :
    statisticalDistance (Star.At.Chance a) (Star.At.Chance b) ≤ ε := by
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (le E)) (tsub_le_iff_left.2 ?_)
  have fin : Star.At.Chance b Eᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (Star.At.prob_le_one _ _)
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [prob_compl, ← prob_compl a E, add_assoc, add_comm ε]
  exact add_le_add le_rfl (le _)
def _root_.VerifiableInference.World.NearAt {I : Interface} (first second : World RandomizedOracleAlgorithm I) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, statisticalDistance (Chance (first.experiment run.scheduler run.adversary run.batchCount)) (Chance (second.experiment run.scheduler run.adversary run.batchCount)) ≤ error
def _root_.VerifiableInference.World.SimulatedAt {I : Interface} {A B} (world : World RandomizedOracleAlgorithm I) (simulator : ServiceSimulator I A B) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run : Run I limits, statisticalDistance (Chance (world.experiment run.scheduler run.adversary run.batchCount)) (eventProbability (run.ideal simulator leak)) ≤ error
theorem near_simulated {I : Interface} {A B} {W W' : World RandomizedOracleAlgorithm I} {X : ServiceSimulator I A B} {leak limits ε} (near : W.NearAt W' limits 0) (k : W'.SimulatedAt X leak limits ε) : W.SimulatedAt X leak limits ε :=
  fun run => (Extending.triangle _ _ _).trans ((add_le_add (near run) (k run)).trans_eq (zero_add _))
def Below {I : Interface} (W W' : World RandomizedOracleAlgorithm I) (limits : Limits I.Mode) (c : ℝ≥0∞) : Prop := ∀ (run : Run I limits) E,
  Chance (W.experiment run.scheduler run.adversary run.batchCount) E ≤ Chance (W'.experiment run.scheduler run.adversary run.batchCount) E + c
def Under {Z α : Type} (q : ℕ) (ε : ℝ≥0∞) (a b : Z → ROA α) : Prop := ∀ {W V : Type} (pre : ROA W) (z : W → Z) (k : W → α → ROA V) (p p' : ℕ), p + p' ≤ q → pre.QueryBound p → (∀ w x, (k w x).QueryBound p') →
  ∀ E, Chance (pre.bind fun w => (a (z w)).bind (k w)) E ≤ Chance (pre.bind fun w => (b (z w)).bind (k w)) E + ε
theorem listed {x d} (m : d ∈ table x) : (x, d) ∈ Given.list := Twin2.mem_of_lookup _ _ _ m
theorem held {x} : table x ≠ none ↔ x ∈ Given.list.map Prod.fst := by
  refine ⟨fun m => let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 m; List.mem_map_of_mem (f := Prod.fst) (listed e), fun m e => ?_⟩
  obtain ⟨z, u, rfl⟩ := List.mem_map.1 m; simpa using List.lookup_eq_none_iff.1 e z u
/-- What the table's inputs hold at one place. -/
def seen [Nonempty α] (R : α → BitString → Prop) : List α := Given.list.map fun z => Classical.epsilon (R · z.1)
theorem mem_seen [Nonempty α] {R : α → BitString → Prop} (one : ∀ a b y, R a y → R b y → a = b) {a y} (r : R a y) (m : table y ≠ none) : a ∈ seen R :=
  let ⟨z, u, e⟩ := List.mem_map.1 (held.1 m); List.mem_map.2 ⟨z, u, one _ _ _ (Classical.epsilon_spec (p := (R · z.1)) ⟨a, e ▸ r⟩) (e ▸ r)⟩
theorem ahead_le {B : Finset K} (p : Keyed K α) (E) : expect (labLaw B) (fun L => Chance (p.run B L [] [] (Given.list.map Prod.fst)) (Keyed.Gives E)) ≤ Chance p.plain (Keyed.Gives E) := by
  have := Keyed.lazy_le (B := B) (E.indicator 1) p [] [] _ table fun _ m => by_contra fun n => m (held.1 n)
  simp only [prob_eq_lrun, pr_eq_expect]
  rw [← Keyed.gives] at this
  convert this using 4 <;> rfl
variable (Z : List Digest)
theorem moved {γ : Type} {a : ROA α} {b : ROA β} {c : ROA γ} {q : ℕ} (u : a.QueryBound q) (v : b.QueryBound q) (w : c.QueryBound q) {d} (off : d ∉ Z) (new : ∀ x, ∀ d ∈ table x, d ∉ Z) {E F G}
    (le : ∀ h : Hash, (∀ x, h x ∉ Z) → eventProbability (a.run h) E ≤ eventProbability (b.run h) F + eventProbability (c.run h) G) : Chance a E ≤ Chance b F + (Chance c G + 3 * (q * (Z.length * (1 / 2 ^ 256)))) := by
  have rare {γ : Type} {c : ROA γ} (w : c.QueryBound q) : Chance (hits Z c) {p | p} ≤ q * (Z.length * (1 / 2 ^ 256)) := by
    rw [prob_eq_lrun, pr_eq_expect]; convert hits_le Z c q table w new using 3 <;> rfl
  let e {γ : Type} (c : ROA γ) h := eventProbability ((hits Z c).run h) {p | p}
  refine (prob_add b F (G := fun h => eventProbability (c.run h) G + (e b h + (e c h + e a h))) fun h => ?_).trans (add_le_add le_rfl ?_)
  · have same x (m : h x ∉ Z) : (fun x => if h x ∈ Z then d else h x) x = h x := if_neg m
    exact ((off_hits Z same E a).1.trans (add_le_add ((le _ fun x => by split <;> assumption).trans (add_le_add (off_hits Z same F b).2 (off_hits Z same G c).2)) le_rfl)).trans_eq (by simp only [e]; ring)
  · simp only [e, MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run ..)]
    exact add_le_add le_rfl ((add_le_add (rare v) (add_le_add (rare w) (rare u))).trans_eq (by ring))
/-- The hash functions at which a search for work may fail. -/
def stuck : Set Hash := endRule_rare.choose
theorem ruled : ∃ T : Set Hash, MeasurableSet T ∧ law T ≤ law stuck ∧ ∀ h, h ∉ T → endRule.on h = h := ⟨_, endRule_rare.choose_spec.1, le_rfl, endRule_rare.choose_spec.2.2⟩
/-- The mean over the public string. -/
def mean (names : List Compiler.Bytes) (value : List Compiler.Bytes → ℝ≥0∞) : ℝ≥0∞ := expect (lrun (drawString names).asExperimentStep table) value
theorem string_mean (names value) : ∫⁻ h, value ((drawString names).evaluate h) ∂law = mean names value := by
  have e h : value ((drawString names).evaluate h) = expect ((drawString names).asExperimentStep.run h) value := by rw [Ride.run_step, expect_pure]
  rw [mean, expect_lrun, funext e]; exact MeasureTheory.lintegral_map (measurable_run ..) (measurable_ovr _)
open Twin2 HashCore.Hide.Twin2 in
/-- Sealed.filled, with an error for each string. -/
theorem filled {I : Interface} {A B} {sim : VerifiableInference.Table → ServiceSimulator I A B} {t : Service I} {leak limits ε} (names : List Compiler.Bytes)
    (blind : ∀ (run : Run I limits) name T, (fill (pieceInput name) T).bind (fun T => run.ideal (sim T) leak) = run.ideal (sim T) leak)
    (k : ∀ string, Drawn names string → let v y := (stringValues names string y).orElse fun _ => table y; ZeroKnowledgeAtValuesBy v (sim v) t leak limits (ε string)) : t.world.SimulatedAt (sim table) leak limits (mean names ε) := fun run => by
  have all : ∀ rest ⊆ names, ∀ T : VerifiableInference.Table, (∀ y ∉ stringInputs names, T y = table y) → (∀ name ∈ names, name ∈ rest ∨ (T (pieceInput name)).isSome) →
      statisticalDistance (eventProbability (lrun (Sealed.real t run) T)) (eventProbability (run.ideal (sim T) leak)) ≤ expect (lrun (drawString names).asExperimentStep T) ε := fun rest => by
    induction rest with
    | nil =>
      intro _ T off on
      have := (k _ ⟨fun name => (T (pieceInput name)).getD default, rfl⟩ run).1
      rw [show (fun y => (stringValues ..).orElse _) = T from funext fun y => ?_, AtStart.values_lrun] at this
      · refine this.trans_eq (Eq.symm ((expect_lrun ..).trans ((MeasureTheory.lintegral_congr fun h => ?_).trans ((MeasureTheory.lintegral_const _).trans ((congrArg _ MeasureTheory.measure_univ).trans (mul_one _))))))
        rw [Ride.run_step, expect_pure, Proof.evaluate_drawString]
        refine congrArg _ (List.map_congr_left fun x u => ?_)
        obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 ((on x u).resolve_left nofun)
        exact congrArg digestBytes ((congrArg (Option.getD · _) e).trans (congrArg (Option.getD · default) e).symm)
      by_cases m : y ∈ stringInputs names; swap; · rw [stringValues_off _ _ m, off y m]; rfl
      obtain ⟨x, u, rfl⟩ := List.mem_map.1 m; obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 ((on x u).resolve_left nofun)
      erw [stringValues_at _ _ u, e]; rfl
    | cons x rest ih =>
      intro sub T off on
      have each T' (m : T' ∈ (fill (pieceInput x) T).support) := ih (List.subset_of_cons_subset sub) T' (fun y o => by
          obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact (program_off _ (by rintro rfl; exact o (List.mem_map_of_mem (sub (.head _)))) _).trans (off y o))
        (fun y u => by
          obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
          obtain (_ | ⟨_, v⟩) | v := on y u; exacts [.inr (by rw [program_at]; rfl), .inl v, .inr (by simp [Table.program, v])])
      have lazy {γ : Type} (a : ROA γ) : (fill (pieceInput x) T).bind (lrun a) = lrun a T := by
        rw [funext (lrun_tabled _), ← PMF.map_bind, lazy_answeredBy, PMF.map_bind]; simp only [PMF.map_comp]; exact congrArg _ (funext fun _ => PMF.map_const ..)
      rw [← lazy, ← lazy, ← blind run x T, expect_bind]
      exact mixedAt _ each
  rw [chance_eq, AtStart.values_lrun]
  exact all names (.refl _) _ (fun _ _ => rfl) fun _ => .inl
end At
end FlashProve.Compiler.Star
