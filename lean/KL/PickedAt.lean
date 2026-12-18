-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedAt.lean: zero knowledge of services where the hash function has given answers: steps from one service to the next. No protocol is named. -/
import KL.PickedStep
import KL.OnceMix
import KL.OnceSlots
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Given
open FlashProve FlashProve.Compiler Ride Prob Sealed HashCore.Hide.Twin2 CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open Star.At (stuck)
variable {I : Interface} {X A B A' B' α : Type} {l : QueryLog}
/-- The chance that a search for work may fail, under these answers. -/
def stuckAt (l : QueryLog) : ℝ≥0∞ := meanAt l (stuck.indicator 1)
theorem measurable_stuck : Measurable (stuck.indicator (1 : Hash → ℝ≥0∞)) := measurable_one.indicator endRule_rare.choose_spec.1
theorem stuck_le : stuckAt [] ≤ 1 / 2 ^ 250 := (MeasureTheory.lintegral_indicator_one endRule_rare.choose_spec.1).trans_le endRule_rare.choose_spec.2.1
theorem stuck_law : stuckAt l = @Star.At.law ⟨l⟩ stuck := Eq.symm ((MeasureTheory.lintegral_indicator_one endRule_rare.choose_spec.1).symm.trans (MeasureTheory.lintegral_map measurable_stuck (HashCore.ZK.measurable_ovr _)))
theorem rarely {g g' : Hash → ℝ≥0∞} (one : ∀ h, g h ≤ 1) (m : Measurable g') (same : ∀ h, endRule.on h = h → g h = g' h) : meanAt l g ≤ meanAt l g' + stuckAt l := by
  refine (mean_mono fun h _ => ?_).trans_eq (mean_add m)
  by_cases u : h ∈ stuck; exacts [le_add_left (by rw [Set.indicator_of_mem u]; exact one h), (same h (endRule_rare.choose_spec.2.2 h u)).trans_le le_self_add]
theorem _root_.CommitAndProve.Preprocessing.Picked.Under.ruled {a b : CommitAndProve.OracleAlgorithm 256 α} {p ε} (same : ∀ h, endRule.on h = h → a.run h = b.run h) (k : Under l b p ε) : Under l a p (ε + stuckAt l) := fun E =>
  (rarely (fun _ => CommitAndProve.prob_le_one ..) (CommitAndProve.measurable_prob_run b E) fun h e => congrArg (CommitAndProve.prob · E) (same h e)).trans ((add_le_add (k E) le_rfl).trans_eq (add_assoc ..))
/-- Zero knowledge where the hash function has these answers. -/
abbrev Hidden (l : QueryLog) (sim : ServiceSimulator I A B) (s : Service I) (leak : Batch I.Mode → PMF (A × B)) (limits : Limits I.Mode) (ε : ℝ≥0∞) : Prop := ZeroKnowledgeAtValuesBy (l.lookup ·) sim s leak limits ε
variable {t : Service I} {s : X → Service I} {T : ServiceSimulator I A B} {S : X → Table → ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode} {ε : ℝ≥0∞}
theorem Hidden.mono {ε'} (k : Hidden l T t leak limits ε) (le : ε ≤ ε') : Hidden l T t leak limits ε' := fun run => (k run).imp_left (·.trans le)
theorem Hidden.underRule (k : Hidden l T t leak limits ε) : Hidden l T (t.underRule endRule) leak limits (ε + stuckAt l) := fun run => by
  refine ⟨iSup_le fun E => ?_, (k run).2⟩
  have same h (e : endRule.on h = h) : (real (t.underRule endRule) run).run h = (real t run).run h := by
    simp only [real, World.experiment, bind, through_run_bind]
    rw [show (t.underRule endRule).world.start.run h = t.world.start.run h from (run_underRule ..).trans (by rw [e]; rfl)]
    exact congrArg (PMF.bind _) (funext fun d => steps_same t e _ _ _ _ _)
  have a := rarely (l := l) (fun _ => event_le_one ..) (measurable_eventProbability_run _ E) fun h e => congrArg (eventProbability · E) (same h e)
  have b := rarely (l := l) (fun _ => event_le_one ..) (measurable_eventProbability_run _ E) fun h e => congrArg (eventProbability · E) (same h e).symm
  have c := max_le_iff.1 ((le_iSup _ E).trans (k run).1)
  refine max_le (tsub_le_iff_right.2 (le_trans a ?_)) (tsub_le_iff_right.2 ?_)
  · rw [add_right_comm]; exact add_le_add (tsub_le_iff_right.1 c.1) le_rfl
  · exact (tsub_le_iff_right.1 c.2).trans ((add_le_add le_rfl b).trans_eq (by rw [add_assoc, add_comm (stuckAt l)]; rfl))
/-- The given answers, and new ones. -/
def joined (l : QueryLog) (L : Table) : Table := fun y => (l.lookup y).or (L y)
theorem tabled_values : ∀ (a : RandomizedOracleAlgorithm X) L, (tabled (a.withValues (l.lookup ·)) L).map (Prod.map id (joined l)) = tabled a (joined l L)
  | .done _, _ => PMF.pure_map ..
  | .sample _ next, L => (PMF.map_bind ..).trans (congrArg _ (funext fun i => tabled_values (next i) L))
  | .query x next, L => by
    rw [RandomizedOracleAlgorithm.withValues]
    cases e : l.lookup x with
    | some d =>
      refine (tabled_values (next d) L).trans (.symm ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun fresh => ?_)) (PMF.bind_const ..))))
      have : (joined l L).program (x, fresh) = joined l L := funext fun y => by by_cases c : y = x <;> simp [Table.program, joined, c, e]
      simp [this, joined, e, tabled]
    | none =>
      refine (PMF.map_bind ..).trans ((PMF.bind_map ..).trans (.trans (congrArg _ (funext fun fresh => (tabled_values ..).trans ?_)) (PMF.bind_map ..).symm))
      have : joined l (L.program (x, fresh)) = (joined l L).program (x, fresh) := funext fun y => by simp [Table.program, joined, Option.or_assoc]
      simp [this, joined, e, tabled]
variable {first : RandomizedOracleAlgorithm X} {n : ℕ}
/-- **A first step on the given answers**, and then a service that hides after every short table. -/
theorem behind {c} (few : first.QueryBound n) (a : Mix.Real first t s) (b : Mix.Ideal (first.withValues (l.lookup ·)) T fun x L => S x (joined l L))
    (each : ∀ x (l' : QueryLog), l'.length ≤ l.length + n → Hidden l' (S x (l'.lookup ·)) (s x) leak limits (ε + c * stuckAt l')) : Hidden l T t leak limits (ε + c * stuckAt l) := fun run => by
  let ρ (T : Table) := ∫⁻ h, stuck.indicator (1 : Hash → ℝ≥0∞) (HashCore.ZK.ovr T h) ∂uniformRandomOracle
  have all z (m : z ∈ (tabled first (l.lookup ·)).support) : ZeroKnowledgeAtValuesBy z.2 (S z.1 z.2) (s z.1) leak limits (ε + c * ρ z.2) := let ⟨l', le, e⟩ := short first n l few z m; e ▸ each z.1 l' le
  have e : ProbWithValues (l.lookup ·) (real t run) = ProbWithValues (l.lookup ·) (first.bind fun x => real (s x) run) := funext fun E => by simp only [ProbWithValues, a _ run]
  have e' : run.ideal T leak = (tabled first (l.lookup ·)).bind fun z => run.ideal (S z.1 z.2) leak := by
    rw [b, show (l.lookup ·) = joined l fun _ => none from funext fun y => by simp [joined], ← tabled_values, PMF.bind_map]; congr; funext y; simp [joined]
  intro ideal; rw [show ideal = _ from e']
  refine ⟨?_, never _ fun z m => (all z m run).2⟩
  erw [e, Twin2.AtStart.values_lrun, lrun_tabled, tabled_bind, PMF.map_bind]
  refine (Star.mixedAt _ (ε := fun z => ε + c * ρ z.2) fun z m => ?_).trans ?_
  · rw [← lrun_tabled]; have := (all z m run).1; rwa [Twin2.AtStart.values_lrun] at this
  · rw [expect_add, Prob.expect_const, Prob.expect_const_mul]; exact add_le_add le_rfl (mul_le_mul_right (After.anew measurable_stuck first _).le _)
theorem ofTables {sim most} (k : FromTables most sim t leak limits ε) (le : l.length ≤ most) : Hidden l (sim (l.lookup ·)) t leak limits (ε + 0 * stuckAt l) := by rw [zero_mul, add_zero]; exact k l le
open OwnSlot in
/-- Mix.trimmed. -/
theorem trimmed {T' : ServiceSimulator I A' B'} {S' : X → Table → ServiceSimulator I A' B'} {leak' Y} {p : PMF Y} {Hit δ all} (rare : ∀ y, eventProbability p (Hit y) ≤ δ) (cut) (b : Mix.Ideal first T S) (b' : Mix.Ideal first T' S')
    (zk : Hidden l T t leak limits ε) (shut : ∀ x L, ∀ n ≤ limits.batches, Shut (cutWorld cut ((S x L).world leak n)) ((S' x L).world leak' n) p Hit n all) (steady : ∀ x L, (S' x L).AnswersConsistently leak' limits) :
    Hidden l T' (t.trimming cut) leak' limits (ε + limits.queries * (all * δ)) := fun run => by
  intro ideal; rw [show ideal = _ from b' ..]
  refine ⟨(Extending.triangle _ (eventProbability (cutView cut <$> (cutRun cut run).ideal T leak)) _).trans (add_le_add ?_ ?_), never _ fun z _ => steady _ _ run⟩
  · rw [show (t.trimming cut).world = cutWorld cut t.world from rfl, cut_experiment]
    exact near_mapAt _ (zk (cutRun cut run)).1
  · rw [b, show ∀ p : PMF _, cutView cut <$> p = p.map (cutView cut) from fun _ => rfl, PMF.map_bind]
    exact mixed _ fun z _ => by have := near (shut z.1 z.2 _ run.few) rare run.scheduler run.bounded; rw [cut_experiment] at this; exact this
/-- Mix.firstSlots. -/
theorem fewSlots {U : ServiceTypes} {G V Z R : Type} {Tape : U.Mode → Type} {protocol : X → U.Mode → Protocol U.Weights G V} (honest : ∀ x, Honest (protocol x) Z Tape R) (later : ∀ x, LinkStrategies (protocol x) Z Tape) (budget k) {most}
    (small : ∀ x mode, (protocol x mode).slots ≤ most) {t leak limits ε} {j : Table → Table} (zk : Hidden l ((LinkingSimulator.behind first fun x L => (honest x).linkingSimulator (later x) (j L)).within budget) t leak limits ε) :
    Hidden l ((LinkingSimulator.behind first fun x L => (honest x).firstSlotsSimulator (later x) (j L) k).within budget) (t.trimming (Compiler.firstSlots k)) (trimmedLeak (Option.map (·.take k)) leak) limits
      (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  refine trimmed OwnSlot.hit_rare _ (Mix.ideal_within _ budget) (Mix.ideal_within _ budget) zk (fun x L n le => OwnSlot.shut (honest x) (later x) (j L) budget k (small x) leak n _ (Nat.mul_le_mul_right _ le)) fun x L run => ?_
  refine Consistent.log (Consistent.within (simulator := (honest x).firstSlotsSimulator (later x) (j L) k)
    (let all := Twin2.consistentAt ((honest x).linkingDrafter (later x)).toDrafter (j L) (fun mode => (protocol x mode).slots) (protocol x (honest x).first).slots;
      ⟨all.known, all.again, all.learns, all.query, all.batch, (Twin2.consistentCore (verdictOf := (honest x).verdictOf) { ((honest x).linkingDrafter (later x)).toDrafter with bitChecked outcome := min k (protocol x outcome.1).slots } 0).part⟩)
    (fun state number made mem => ?_) budget) ..
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp mem
  exact answeredBy_within Table.answer id Table.answer_within _ _ y hy
section
variable (first) {U : ServiceTypes} {G V Z R : Type} {Tape : U.Mode → Type} {protocol : X → U.Mode → Protocol U.Weights G V} (honest : ∀ x, Honest (protocol x) Z Tape R) (later : ∀ x, LinkStrategies (protocol x) Z Tape)
/-- The simulator runs the first step on the given answers and on new ones, and opens the first slot alone. -/
def slotFrom (l : QueryLog) := LinkingSimulator.behind (first.withValues (l.lookup ·)) fun x L => (honest x).firstSlotsSimulator (later x) (joined l L) 1
variable {first honest later} in
theorem slotFrom_hides {budget most more t s leak limits ε} (few : first.QueryBound n) (small : ∀ x mode, (protocol x mode).slots ≤ most) (mix : Mix.Real first t s) (le : l.length + n ≤ more)
    (across : ∀ x, FromTables more (fun T => ((honest x).linkingSimulator (later x) T).within budget) (s x) leak limits ε) :
    Hidden l ((slotFrom first honest later l).within budget) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) leak) limits (ε + stuckAt l + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  have k := behind (l := l) (c := 0) (ε := ε) (S := fun x T => ((honest x).linkingSimulator (later x) T).within budget) few mix (Mix.ideal_within (fun x L => (honest x).linkingSimulator (later x) (joined l L)) budget)
    fun x l' u => ofTables (sim := fun T => ((honest x).linkingSimulator (later x) T).within budget) (across x) (u.trans le)
  rw [zero_mul, add_zero] at k
  exact fewSlots honest later budget 1 small k.underRule
end
/-- From a service's distance to the notion's. -/
theorem Hidden.under {a : CommitAndProve.OracleAlgorithm 256 α} (k : Hidden l T t leak limits ε) (run : Run I limits) (F : ServiceView I → α) (same : ∀ h, a.run h = ((real t run).run h).map F) : Under l a ((run.ideal T leak).map F) ε := fun E => by
  have := tsub_le_iff_left.1 ((le_max_left ..).trans ((le_iSup _ (F ⁻¹' E)).trans (k run).1))
  simp only [CommitAndProve.PrCoins, same, Proof.prob_map]; exact this
/-- **With picks after queries**, where each search that may fail counts so many times. -/
theorem picked {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request} {R budget n most} (brief : F.Brief n) {S : F.Simulator Shown} {ε ζ c : ℝ≥0∞} (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ i x l, l.length ≤ most + 2 * n → HidesAt l (R i) (F.argument i x) (budget i) (S i x l) fun t => if t ≤ most then ε + c * stuckAt l else 1) : F.ZeroKnowledge R budget S fun t => if t ≤ most then ζ else 1 :=
  have e l : meanAt l (fun h => c * stuck.indicator 1 h) = c * stuckAt l := MeasureTheory.lintegral_const_mul _ (measurable_stuck.comp (CommitAndProve.measurable_over _))
  Family.zeroKnowledge brief (measurable_stuck.const_mul c) (le_trans (by rw [e]; exact add_le_add le_rfl (mul_le_mul_right stuck_le _)) small) fun i x l le => by rw [e]; exact each i x l le
end VerifiableInference.Given
