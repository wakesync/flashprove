-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import AsPublished.Bridge.Iff
import Proofs.Goals.FirstVersion
import Proofs.Standard.Oracle

/-! The page's definitions against the first version's, along the copy of trees. It follows AsPublished/Bridge. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.FirstVersion
open Statements
open FlashProve0160.Bridge (run_bind prob_le_one sound_upTo)
variable {α β : Type}

def R (a : RandomizedAlgorithm α) : FlashProve0160.RandomizedAlgorithm α :=
  a.rec .done (fun x _ => .query x) fun n _ => .sample n
def D (a : DeterministicAlgorithm α) : FlashProve0160.DeterministicAlgorithm α :=
  a.rec .done fun x _ => .query x
def V (a : MaliciousVerifier α) : FlashProve0160.MaliciousVerifier α :=
  a.rec .stop (fun x _ => .query x) (fun n _ => .sample n) fun _ => .requestProof

theorem R_onto (y : FlashProve0160.RandomizedAlgorithm α) : ∃ x, R x = y := by
  induction y with
  | done r => exact ⟨.done r, rfl⟩
  | query i n ih => choose f e using ih; exact ⟨.query i f, congrArg _ (funext e)⟩
  | sample i n ih => choose f e using ih; exact ⟨.sample i f, congrArg _ (funext e)⟩
theorem V_onto (y : FlashProve0160.MaliciousVerifier α) : ∃ x, V x = y := by
  induction y with
  | stop => exact ⟨.stop, rfl⟩
  | query i n ih => choose f e using ih; exact ⟨.query i f, congrArg _ (funext e)⟩
  | sample i n ih => choose f e using ih; exact ⟨.sample i f, congrArg _ (funext e)⟩
  | requestProof n ih => choose f e using ih; exact ⟨.requestProof f, congrArg _ (funext₂ e)⟩
theorem R_bind (x : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) : R (x.bind f) = (R x).bind fun r => R (f r) := by
  induction x with
  | done => rfl
  | query i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.query i) (funext ih)
  | sample i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.sample i) (funext ih)
theorem R_run (h : Hash) (x : RandomizedAlgorithm α) : (R x).run h = x.run h := by
  induction x with
  | done => rfl
  | query i n ih => exact ih _
  | sample i n ih => exact congrArg (PMF.bind _) (funext ih)
theorem R_bound (x : RandomizedAlgorithm α) (q) : (R x).QueryBound q ↔ x.QueryBound q := by
  induction x generalizing q with
  | done => exact Iff.rfl
  | query i n ih => cases q; exacts [Iff.rfl, forall_congr' fun a => ih a _]
  | sample i n ih => exact forall_congr' fun a => ih a q
theorem V_bound (x : MaliciousVerifier α) (q) : (V x).QueryBound q ↔ x.QueryBound q := by
  induction x generalizing q with
  | stop => exact Iff.rfl
  | query i n ih => cases q; exacts [Iff.rfl, forall_congr' fun a => ih a _]
  | sample i n ih => exact forall_congr' fun a => ih a q
  | requestProof n ih => exact forall₂_congr fun a b => ih a b q
theorem R_log (x : RandomizedAlgorithm α) : R x.withTrace = (R x).withQueryLog := by
  induction x with
  | done => rfl
  | query i n ih =>
    refine congrArg (FlashProve0160.RandomizedAlgorithm.query i) (funext fun a => (R_bind _ _).trans ?_)
    rw [ih]; rfl
  | sample i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.sample i) (funext ih)
theorem R_step (x : DeterministicAlgorithm α) : R x.toRandomized = (D x).toRandomized := by
  induction x with
  | done => rfl
  | query i n ih => exact congrArg (FlashProve0160.RandomizedAlgorithm.query i) (funext ih)
theorem R_bind_eq {x : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {y g} (a : R x = y) (b : ∀ r, R (f r) = g r) :
    R (x.bind f) = y.bind g := by
  rw [R_bind, a]; exact congrArg _ (funext b)
theorem prob_map {x : RandomizedAlgorithm α} {y : FlashProve0160.RandomizedAlgorithm β} (f : α → β)
    (e : ∀ h, y.run h = (x.run h).map f) (s) : FlashProve0160.Prob y s = Prob x (f ⁻¹' s) := by
  simp only [FlashProve0160.Prob, FlashProve0160.eventProbability, e, PMF.toOuterMeasure_map_apply]; rfl
theorem prob_eq {x : RandomizedAlgorithm α} {y s t} (a : R x = y) (b : ∀ r, r ∈ s ↔ r ∈ t) : Prob x s = FlashProve0160.Prob y t := by
  rw [← a, Set.ext b]; exact (prob_map id (fun h => (R_run h x).trans (PMF.map_id _).symm) t).symm
theorem page_run_bind (h : Hash) (x : RandomizedAlgorithm α) (f : α → RandomizedAlgorithm β) :
    (x.bind f).run h = (x.run h).bind fun r => (f r).run h := by
  rw [← R_run, R_bind, run_bind, R_run]; simp only [R_run]
theorem forall_R {p : FlashProve0160.RandomizedAlgorithm α → Prop} : (∀ x, p (R x)) ↔ ∀ y, p y :=
  ⟨fun h y => (R_onto y).elim fun x e => e ▸ h x, fun h _ => h _⟩
theorem forall_family {p : (β → FlashProve0160.RandomizedAlgorithm α) → Prop} :
    (∀ g : β → RandomizedAlgorithm α, p fun s => R (g s)) ↔ ∀ f, p f :=
  ⟨fun h f => by choose g e using fun s => R_onto (f s); exact funext e ▸ h g, fun h _ => h _⟩

variable (S : ArgumentSystem)

theorem soundAndBinding_iff (ε) : SoundAndBinding S ε ↔ FlashProve0160.SoundAndBinding S.copy ε := by
  refine exists_congr fun E => forall₃_congr fun c p State => Iff.trans ?_ forall_R
  refine forall_congr' fun committer => imp_congr (R_bound ..).symm (and_congr ?_ ?_) <;> refine Iff.trans ?_ forall_family <;>
    refine (forall_congr' fun prover => imp_congr (forall_congr' fun s => (R_bound ..).symm)
      (Eq.to_iff (congrArg (· ≤ ε (c + p)) (prob_eq (R_bind_eq (R_log _) ?_) ?_))))
  · rintro ⟨⟨C, s⟩, Q⟩; refine R_bind_eq rfl ?_
    rintro ⟨x, y, π⟩; exact R_bind_eq (R_step _) fun _ => rfl
  · rintro ⟨_, _, _, _⟩; exact Iff.rfl
  · rintro ⟨⟨C, s⟩, Q⟩; refine R_bind_eq rfl ?_
    rintro ⟨w, r⟩; exact R_bind_eq (R_step _) fun _ => rfl
  · rintro ⟨_, _, _, _⟩; exact Iff.rfl

theorem sound_iff (ε) : Sound S ε ↔ FlashProve0160.Sound S.copy ε := by
  refine exists_congr fun E => forall₃_congr fun c p State => Iff.trans ?_ forall_R
  refine forall_congr' fun committer => imp_congr (R_bound ..).symm (Iff.trans ?_ forall_family)
  refine (forall_congr' fun prover => imp_congr (forall_congr' fun s => (R_bound ..).symm)
      (Eq.to_iff (congrArg (· ≤ ε (c + p)) (prob_eq (R_bind_eq (R_log _) ?_) ?_))))
  · rintro ⟨⟨C, s⟩, Q⟩; refine R_bind_eq rfl ?_
    rintro ⟨x, y, π⟩; exact R_bind_eq (R_step _) fun _ => rfl
  · rintro ⟨_, _, _, _⟩; exact Iff.rfl

theorem complete_iff (wf α) : Complete S wf α ↔ FlashProve0160.CompleteOn S.copy (fun _ => wf) α :=
  forall₃_congr fun w x y => imp_congr Iff.rfl (imp_congr Iff.rfl (Eq.to_iff (congrArg (· ≤ α)
    (prob_eq (R_bind_eq rfl fun _ => R_bind_eq (R_step _) fun _ => R_bind_eq rfl fun _ => R_step _) fun _ => Iff.rfl))))

theorem noProof_iff (u n) : HandsOutNoProof S u n ↔ FlashProve0160.HandsOutNoProof S.copy u n :=
  forall₅_congr fun w r x h π => imp_congr Iff.rfl (imp_congr (Eq.to_iff (congrArg (fun law : PMF S.Proof => law π ≠ 0)
    (R_run h (S.prove w r x.1 x.2)).symm)) Iff.rfl)

theorem budget_iff (n) : WithinQueryBound S n ↔ FlashProve0160.AtEveryRequest.WithinBudget S.copy n :=
  exists₃_congr fun _ c _ => and_congr Iff.rfl (and_congr (R_bound ..).symm (and_congr
    (forall₂_congr fun w r => (R_bound ..).symm.trans (Eq.to_iff (congrArg (·.QueryBound c) (R_step (S.commit w r)))))
    (forall₄_congr fun _ _ _ _ => (R_bound ..).symm)))

omit S in
set_option exponentiation.threshold 300 in
theorem error_le (q : ℕ) (small : FlashProve0160.finalSoundnessError q < 1) :
    finalSoundnessError q ≤ FlashProve0160.finalSoundnessError q := by
  unfold finalSoundnessError FlashProve0160.finalSoundnessError FlashProve0160.soundnessErrorInQueries
    FlashProve0160.errorFactorPerQuery FlashProve0160.verifierQueryAllowance at *
  dsimp only
  rw [← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)] at small
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ENNReal.toReal_one] at *
  push_cast at *
  have a : (0 : ℝ) ≤ q := q.cast_nonneg
  have b : (0 : ℝ) ≤ (q + 1 + 8388608 + 2) ^ 2 / 2 ^ 256 := by positivity
  have c : (q : ℝ) * q ≤ q * 2 ^ 124 := mul_le_mul_of_nonneg_left (by linarith) a
  linarith

omit S in
theorem sound_le_binding (q) : FlashProve0160.finalSoundnessError q ≤ FlashProve0160.finalBindingError q := by
  refine le_trans ?_ (le_max_left ..)
  unfold FlashProve0160.finalSoundnessError FlashProve0160.soundnessErrorInQueries; gcongr <;> decide

/-! Zero knowledge -/

def W (P : Type) : View P ≃ FlashProve0160.View P where
  toFun v := ⟨v.commitment, v.proofs, v.trace, v.randomDraws⟩
  invFun v := ⟨v.commitment, v.proofs, v.queryLog, v.randomDraws⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem realSteps_eq (chooser : FlashProve0160.View S.Proof → _) (w r h) (v : MaliciousVerifier S.Proof) (n view) :
    (FlashProve0160.realSteps S.copy chooser w r (V v) n (W S.Proof view)).run h =
      ((realSteps S (chooser ∘ W _) w r v n view).run h).map (W _) := by
  induction v generalizing n view with
  | stop => exact (PMF.pure_map _ _).symm
  | query i next ih => exact ih (h i) n { view with trace := view.trace ++ [(i, h i)] }
  | sample b next ih =>
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun d => ih d n { view with randomDraws := view.randomDraws ++ [d.val] })
  | requestProof next ih =>
    cases n with
    | zero => exact (PMF.pure_map _ _).symm
    | succ n =>
      simp only [V, realSteps, FlashProve0160.realSteps, Function.comp]
      cases chooser (W S.Proof view) with
      | none => exact (PMF.pure_map _ _).symm
      | some x =>
        refine (run_bind h _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (page_run_bind h _ _)).symm)
        rw [PMF.map_bind]
        exact congrArg₂ PMF.bind (R_run h _) (funext fun π : S.Proof => ih x π n { view with proofs := view.proofs ++ [(x, π)] })

theorem real_eq (v : Commitment → MaliciousVerifier S.Proof) (chooser : FlashProve0160.View S.Proof → _) (w n E) :
    FlashProve0160.Prob (FlashProve0160.realExperiment S.copy (fun c => V (v c)) chooser w n) E =
      Prob (realExperiment S v (chooser ∘ W _) w n) (W S.Proof ⁻¹' E) := by
  refine prob_map (W S.Proof) (fun h => ?_) E
  refine (run_bind h _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (page_run_bind h _ _)).symm)
  rw [PMF.map_bind]
  refine congrArg₂ PMF.bind (R_run h _) (funext fun r => ?_)
  refine (run_bind h _ _).trans (Eq.trans ?_ (congrArg (PMF.map _) (page_run_bind h _ _)).symm)
  rw [PMF.map_bind]
  refine congrArg₂ PMF.bind ((congrArg _ (R_step _).symm).trans (R_run h _)) (funext fun c => ?_)
  exact realSteps_eq S chooser w r h (v c) n ⟨c, [], [], []⟩

section
variable {A B P : Type}
omit S

def T (s : Simulator A B P) : FlashProve0160.AtEveryRequest.Simulator A B P := ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩

theorem madeSteps_eq (s : Simulator A B P) (told : List Token → List Token → B) (chooser : FlashProve0160.View P → _)
    (v : MaliciousVerifier P) (n view state) :
    FlashProve0160.AtEveryRequest.simulatedSteps (T s) (fun r => told r.1 r.2) chooser (V v) n (W P view) state =
      (simulatedSteps s told (chooser ∘ W _) v n view state).map (W _) := by
  induction v generalizing n view state with
  | stop => exact (PMF.pure_map _ _).symm
  | query i next ih =>
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun a : Digest × s.State => ih a.1 n { view with trace := view.trace ++ [(i, a.1)] } a.2)
  | sample b next ih =>
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact congrArg (PMF.bind _) (funext fun d => ih d n { view with randomDraws := view.randomDraws ++ [d.val] } state)
  | requestProof next ih =>
    cases n with
    | zero => exact (PMF.pure_map _ _).symm
    | succ n =>
      simp only [V, simulatedSteps, FlashProve0160.AtEveryRequest.simulatedSteps, Function.comp]
      cases chooser (W P view) with
      | none => exact (PMF.pure_map _ _).symm
      | some x =>
        refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
        exact congrArg (PMF.bind _) (funext fun a : P × s.State => ih x a.1 n { view with proofs := view.proofs ++ [(x, a.1)] } a.2)

/-- Beyond K proofs, it answers every query by one digest. -/
def capped (s : Simulator A B P) (K : ℕ) : Simulator A B P where
  State := s.State × Bool
  start a n := (s.start a n).map fun x => (x.1, x.2, decide (n ≤ K))
  answerQuery z i := if z.2 then (s.answerQuery z.1 i).map fun x => (x.1, x.2, z.2) else PMF.pure (default, z)
  simulateProof z r b := (s.simulateProof z.1 r b).map fun x => (x.1, x.2, z.2)

theorem capped_within (s : Simulator A B P) (K told chooser) (v : MaliciousVerifier P) (n view state) :
    simulatedSteps (capped s K) told chooser v n view (state, true) = simulatedSteps s told chooser v n view state := by
  induction v generalizing n view state with
  | stop => rfl
  | query i next ih => exact (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun a => ih ..))
  | sample b next ih => exact congrArg (PMF.bind _) (funext fun d => ih ..)
  | requestProof next ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [simulatedSteps]
      cases chooser view with
      | none => rfl
      | some x => exact (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun a => ih ..))

theorem capped_beyond (s : Simulator A B P) (K told chooser) (v : MaliciousVerifier P) (n) (view : View P) (state)
    (flat : ∀ e ∈ view.trace, e.2 = default) :
    ∀ last ∈ (simulatedSteps (capped s K) told chooser v n view (state, false)).support, ∀ e ∈ last.trace, e.2 = default := by
  have stay : ∀ view : View P, (∀ e ∈ view.trace, e.2 = default) → ∀ last ∈ (PMF.pure view).support, ∀ e ∈ last.trace, e.2 = default :=
    fun _ flat last m => (PMF.mem_support_pure_iff ..).1 m ▸ flat
  induction v generalizing n view state with
  | stop => exact stay _ flat
  | query i next ih =>
    intro last m
    obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 u
    refine ih _ _ _ _ (fun e k => ?_) last m
    obtain k | k := List.mem_append.1 k
    exacts [flat e k, List.mem_singleton.1 k ▸ rfl]
  | sample b next ih =>
    intro last m
    obtain ⟨a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ih _ _ _ _ (by exact flat) last m
  | requestProof next ih =>
    cases n with
    | zero => exact stay _ flat
    | succ n =>
      simp only [simulatedSteps]
      cases chooser view with
      | none => exact stay _ flat
      | some x =>
        intro last m
        obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
        exact ih _ _ _ _ _ (by exact flat) last m

/-- A simulator that is told a function of the texts computes it. -/
theorem untold_steps (s : FlashProve0160.AtEveryRequest.Simulator A B P) (told f : _ → B) (chooser) (yes : ∀ view r, chooser view = some r → told r = f r)
    (v : FlashProve0160.MaliciousVerifier P) (n view state) :
    FlashProve0160.simulatedSteps ⟨s.State, s.start, s.answerQuery, fun z r => s.simulateProof z r (f r)⟩ chooser v n view state =
      FlashProve0160.AtEveryRequest.simulatedSteps s told chooser v n view state := by
  induction v generalizing n view state with
  | stop => rfl
  | query i next ih => exact congrArg (PMF.bind _) (funext fun a => ih ..)
  | sample b next ih => exact congrArg (PMF.bind _) (funext fun d => ih ..)
  | requestProof next ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [FlashProve0160.simulatedSteps, FlashProve0160.AtEveryRequest.simulatedSteps]
      cases e : chooser view with
      | none => rfl
      | some x => simp only [yes _ _ e]; exact congrArg (PMF.bind _) (funext fun a => ih ..)
end

theorem both_eq {B} (s : Simulator S.PublicParameters B S.Proof) (told : S.Weights → List Token → List Token → B)
    (v : Commitment → MaliciousVerifier S.Proof) (chooser : FlashProve0160.View S.Proof → _) (w n) :
    let made := FlashProve0160.eventProbability (FlashProve0160.AtEveryRequest.simulatedExperiment S.copy (T s)
      (fun w r => told w r.1 r.2) (fun c => V (v c)) chooser w n)
    let ours := eventProbability (simulatedExperiment S s told v (chooser ∘ W _) w n)
    FlashProve0160.statisticalDistance (FlashProve0160.Prob (FlashProve0160.realExperiment S.copy (fun c => V (v c)) chooser w n)) made =
      statisticalDistance (Prob (realExperiment S v (chooser ∘ W _) w n)) ours ∧
    made {view | ¬ view.queryLog.Consistent} = ours {view | ¬ view.trace.Consistent} := by
  intro made ours
  have m (E) : made E = ours (W S.Proof ⁻¹' E) := by
    refine Eq.trans (congrArg (fun law : PMF (FlashProve0160.View S.Proof) => law.toOuterMeasure E) ?_) (PMF.toOuterMeasure_map_apply _ _ _)
    exact (congrArg (PMF.bind _) (funext fun a : Commitment × s.State =>
      madeSteps_eq s (told w) chooser (v a.1) n ⟨a.1, [], [], []⟩ a.2)).trans (PMF.map_bind _ _ _).symm
  exact ⟨(congrArg₂ FlashProve0160.statisticalDistance (funext (real_eq S v chooser w n)) (funext m)).trans
    (FlashProve0160.Bridge.statisticalDistance_equiv _ _ _), m _⟩

theorem hides_iff (K : ℕ) (ζ : ℕ → ℕ → ℝ≥0∞) {B} (told : S.Weights → List Token → List Token → B) : (∃ s, ZeroKnowledge S s told K ζ) ↔
    FlashProve0160.AtEveryRequest.ZeroKnowledgeWhere S.copy (fun _ => True) (fun w r => told w r.1 r.2)
      fun n k => if k ≤ K then ζ n k else 1 := by
  constructor
  · rintro ⟨s, h⟩
    refine ⟨T (capped s K), fun w chooser _ q v n bound => ?_⟩
    choose v e using fun c => V_onto (v c)
    obtain rfl := funext e
    obtain ⟨a, b⟩ := both_eq S (capped s K) told v chooser w n
    by_cases le : n ≤ K
    · have same : simulatedExperiment S (capped s K) told v (chooser ∘ W _) w n = simulatedExperiment S s told v (chooser ∘ W _) w n := by
        refine (PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun x => ?_))
        simp only [Function.comp, decide_eq_true le]; exact capped_within ..
      have k := h w (chooser ∘ W _) v q n (fun c => (V_bound ..).1 (bound c)) le
      rw [← same] at k
      exact ⟨a.trans_le (k.1.trans_eq (if_pos le).symm), b.trans k.2⟩
    · refine ⟨le_of_le_of_eq (iSup_le fun E => max_le (tsub_le_self.trans (prob_le_one ..)) (tsub_le_self.trans ?_)) (if_neg le).symm, b.trans ?_⟩
      · exact (MeasureTheory.measure_mono (Set.subset_univ E)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le
      refine (PMF.toOuterMeasure_apply_eq_zero_iff ..).2 (Set.disjoint_left.2 fun last m bad => bad fun i x y u u' => ?_)
      obtain ⟨z, k, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 k
      simp only [decide_eq_false le] at m
      have flat := capped_beyond s K _ _ _ _ _ _ (by exact nofun) last m
      exact (flat _ u).trans (flat _ u').symm
  · rintro ⟨s, h⟩
    refine ⟨⟨s.State, s.start, s.answerQuery, s.simulateProof⟩, fun w chooser v q n bound le => ?_⟩
    obtain ⟨a, b⟩ := both_eq S ⟨s.State, s.start, s.answerQuery, s.simulateProof⟩ told v (chooser ∘ (W _).symm) w n
    have k := h w (chooser ∘ (W _).symm) (fun _ _ _ => trivial) q _ n fun c => (V_bound ..).2 (bound c)
    exact ⟨a.symm.trans_le (k.1.trans_eq (if_pos le)), b.symm.trans k.2⟩

theorem _root_.Proved.definitionsAgree : delta% Statements.Goal.definitionsAgree := fun S => by
  refine ⟨fun ε => ⟨sound_iff S ε, soundAndBinding_iff S ε⟩, fun h => (sound_upTo error_le).1 ((sound_iff ..).1 h),
    fun h => (sound_upTo fun q k => (error_le q ((sound_le_binding q).trans_lt k)).trans (sound_le_binding q)).2 ((soundAndBinding_iff ..).1 h),
    complete_iff S, noProof_iff S, budget_iff S, fun K ζ B told => ⟨hides_iff S K ζ told, fun wf f s same h => ?_⟩⟩
  obtain ⟨s, h⟩ := (hides_iff ..).1 ⟨s, h⟩
  refine ⟨⟨s.State, s.start, s.answerQuery, fun z r => s.simulateProof z r (f r.1 r.2)⟩, fun w chooser picks q v n bound => ?_⟩
  have e : FlashProve0160.simulatedExperiment S.copy ⟨s.State, s.start, s.answerQuery, fun z r => s.simulateProof z r (f r.1 r.2)⟩ v chooser w n = _ :=
    congrArg (PMF.bind _) (funext fun a : Commitment × s.State => untold_steps s (fun r => told w r.1 r.2) (fun r => f r.1 r.2) chooser
      (fun view r e => let k := picks view r.1 r.2 e; same _ _ _ k.1 k.2) (v a.1) n ⟨a.1, [], [], []⟩ a.2)
  rw [e]
  exact h w chooser (fun _ _ _ => trivial) q v n bound

end Proofs.FirstVersion
