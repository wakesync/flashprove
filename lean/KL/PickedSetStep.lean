-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedSetStep.lean: from zero knowledge after every short table of answers, by simulators that follow the oracle, to KL/PickedSet. No protocol is named. -/
import KL.PickedSet
import KL.PickedByKeyStep
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open Proof Picked VerifiableInference.Given FlashProve FlashProve.Compiler
variable {α β Key Model Safeguards Request Shown : Type} {R : Relation Key Model Safeguards Request Shown} {A : Argument 256 Key Model Safeguards Request} {budget : Budget Key Request} {l : Trace 256}
/-- At one oracle it is a simulator of KL/KeyedNotion. -/
def Setter.at (S : Setter A Shown) (f : Oracle 256) : Simulator A Shown := ⟨S.State, S.start.run f, fun st q => .pure ((S.set st q).getD (f q), st), fun st x shown => (S.prove st x shown).run f⟩
/-- No event is likelier in the run than under the law at the same oracle, up to ε in the mean. -/
def Below (l : Trace 256) (a : OracleAlgorithm 256 α) (p : Oracle 256 → PMF α) (ε : ℝ≥0∞) : Prop := ∀ E, meanAt l (PrCoins · a E) ≤ meanAt l (fun f => prob (p f) E) + ε
/-- HidesAt, by simulators that follow the oracle. -/
def HidesBy (l : Trace 256) (R : Relation Key Model Safeguards Request Shown) (A : Argument 256 Key Model Safeguards Request) (budget : Budget Key Request) (S : Oracle 256 → Simulator A Shown) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ model safeguards (t : ℕ) (V : A.Watcher) Z, Fair R A budget model safeguards Z → (∀ start, (V start).QueryBound t) → Below l (realExp A model safeguards V Z) (fun f => idealExp R A (S f) model safeguards V Z) (ζ t)
namespace Setting
theorem loop_run (S : Setter A Shown) (shown Z f V) : ∀ v st, (S.loop shown Z V v st).run f = idealLoop A (S.at f) shown Z V v st := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => intro v st; rw [Setter.loop, idealLoop, run_bind]; simp only [Setter.at, PMF.pure_bind, ih]; cases S.set st q <;> exact PMF.pure_bind ..
  | sample _ k ih => exact fun v st => congrArg _ (funext fun r => ih ..)
  | request k ih => intro v st; rw [Setter.loop, idealLoop]; cases Z v; exacts [rfl, (run_bind ..).trans (congrArg _ (funext fun _ => ih ..))]
theorem Below.map {a : OracleAlgorithm 256 α} {b : OracleAlgorithm 256 β} {p q ε} (F : β → α) (real : ∀ f, a.run f = (b.run f).map F) (ideal : ∀ f, p f = (q f).map F) (k : Below l b q ε) : Below l a p ε := fun E => by
  simpa only [PrCoins, real, ideal, prob_map] using k (F ⁻¹' E)
theorem Below.ruled {a b : OracleAlgorithm 256 α} {p ε} (same : ∀ h, endRule.on h = h → a.run h = b.run h) (k : Below l b p ε) : Below l a p (ε + stuckAt l) := fun E =>
  (rarely (fun _ => prob_le_one ..) (measurable_prob_run b E) fun h e => congrArg (prob · E) (same h e)).trans ((add_le_add (k E) le_rfl).trans_eq (add_assoc ..))
theorem Below.reads {a : OracleAlgorithm 256 α} {b : OracleAlgorithm 256 β} {p q ε} (F : β → α) (real : ∀ f, endRule.on f = f → a.run f = (b.run f).map F) (ideal : ∀ f, p f = (q f).map F) (k : Below l b q ε) : Below l a p (ε + stuckAt l) :=
  Below.ruled (b := b.bind fun o => .pure (F o)) (fun f e => by rw [real f e, run_bind]; rfl) (Below.map F (fun _ => run_bind ..) ideal k)
theorem Below.one {a : OracleAlgorithm 256 α} {p} : Below l a p 1 := fun _ => le_add_left ((mean_mono fun _ _ => prob_le_one ..).trans (mean_const 1).le)
theorem Below.mono {a : OracleAlgorithm 256 α} {p ε ε'} (k : Below l a p ε) (le : ε ≤ ε') : Below l a p ε' := fun E => (k E).trans (add_le_add le_rfl le)
theorem Below.back {a b : OracleAlgorithm 256 α} {ε} (k : Below l a b.run ε) (E) : meanAt l (PrCoins · b E) ≤ meanAt l (PrCoins · a E) + ε := by
  have all (c : OracleAlgorithm 256 α) : meanAt l (PrCoins · c E) + meanAt l (PrCoins · c Eᶜ) = 1 := by rw [← mean_const (l := l) 1, ← funext fun f => prob_add_compl (c.run f) E, mean_add (measurable_prob_run ..)]; rfl
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq (all b)))).1 ?_
  rw [all, ← all a, add_assoc, add_comm ε]
  exact add_le_add le_rfl (k _)
/-- With honest keys the simulator is as near. -/
theorem keyed {S : Setter A Shown} {ζ t keys} (k : HidesBy l R A budget S.at ζ) (c : Choice R A budget t) (honest : ∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → A.index.run f = .pure (some keys)) : Below l (c.real keys) (c.simulated S keys).run (ζ t) := fun E => by
  refine le_trans (mean_mono fun f a => ?_) ((k _ _ _ _ _ c.fair c.few (E ∩ some '' {v | v.ivk.1 = keys})).trans (add_le_add (mean_mono fun f _ => ?_) le_rfl))
  · rw [PrCoins, show (c.real keys).run f = _ from real_under (honest f a) ..]
    refine Wraps.prob_on fun o m u => ⟨u, ?_⟩
    rw [Wraps.real_run (honest f a)] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨w, z, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨w, congrArg Prod.fst (loop_keeps (P := fun _ => True) (fun _ _ _ _ => trivial) _ _ _ w z).1, rfl⟩
  dsimp only; rw [Choice.simulated, run_bind]
  refine (prob_bind ..).trans_le (le_of_le_of_eq (expect_mono _ ?_) (prob_bind ..).symm)
  rintro (_ | ⟨⟨own, p⟩, st⟩); · exact prob_mono _ Set.inter_subset_left
  simp only [prob_map, Set.preimage_inter, Set.preimage_image_eq _ (Option.some_injective _)]
  by_cases e : own = keys
  · subst e; rw [← PrCoins, PrCoins_map, PrCoins, loop_run]; exact prob_mono _ Set.inter_subset_left
  rw [Wraps.ideal_loop]
  exact none_le fun w m u => e ((congrArg Prod.fst (loop_keeps (P := fun _ => True) (fun _ _ _ _ => trivial) _ _ _ w m).1).symm.trans u.2)
variable {S : Oracle 256 → Simulator A Shown} {ζ : ℕ → ℝ≥0∞}
theorem HidesBy.upTo {ζ' most} (k : HidesBy l R A budget S ζ) (small : ∀ q ≤ most, ζ q ≤ ζ') : HidesBy l R A budget S fun t => if t ≤ most then ζ' else 1 := fun m s t V Z fair few => by
  dsimp only; split; exacts [Below.mono (k m s t V Z fair few) (small _ ‹_›), Below.one]
theorem HidesBy.core {L : Linking A} {S : Oracle 256 → L.Simulator Shown} {N links turns} (few : N ≤ turns) (k : HidesBy l R.withLinks L.argument (renewing links N turns) (S · |>.linked) ζ) : HidesBy l R A (Preprocessing.upTo N) (S · |>.toSimulator) ζ := fun m s t V Z fair bound E => by
  have := k m s t (upStart L V) _ (fair_up L few fair) (fun _ => upWatcher_queryBound L _ t (bound _)) (Option.map (upView L) '' E)
  simpa only [idealExp_up, realExp_up, PrCoins_map, prob_map, (Option.map_injective (upView_injective L)).preimage_image] using this
theorem HidesBy.coreByKey {Group : Type} {group : Key → Group} {L : LinkingByKey A Group} {S : Oracle 256 → L.Simulator Shown} {N links : Group → ℕ} {turns} (k : HidesBy l R.withLinks (L.argument group) (byGroup group turns fun g => renewing (links g) (N g) turns) (S · |>.linked group) ζ) :
    HidesBy l R A (byGroup group turns fun g => Preprocessing.upTo (N g)) (S · |>.toSimulator) ζ := fun m s t V Z fair bound E => by
  have := k m s t (ByKey.upStart group L V) _ (ByKey.fair_up group L fair) (fun _ => ByKey.upWatcher_queryBound group L _ t (bound _)) (Option.map (ByKey.upView group L) '' E)
  simpa only [ByKey.idealExp_up, ByKey.realExp_up, PrCoins_map, prob_map, (Option.map_injective (ByKey.upView_injective group L)).preimage_image] using this
theorem HidesBy.refused (index : A.index = .pure none) (start : ∀ f, (S f).start = .pure none) : HidesBy l R A budget S ζ := fun m s t V Z _ _ E => by
  simp only [realExp, Argument.withKeys, index, idealExp, start, PMF.pure_bind, OracleAlgorithm.bind, PrCoins, OracleAlgorithm.run, mean_const]; exact le_self_add
open Counting in
theorem HidesBy.counting (k : HidesBy l R A budget S ζ) : HidesBy l R (A.counting budget) anyNumber (S · |>.counting budget) ζ := fun m s t V Z fair bound =>
  Below.map _ (fun f => (real_eq Z V m s f).1) (fun f => (ideal_eq (R := R) Z V (S f) m s).1) (k m s t (watcher Z V) _ (fair_asker fair (back Z V)) fun _ => down_bound Z _ _ _ (bound _))
theorem counting_at (S : Setter A Shown) : (S.counting budget).at = (S.at · |>.counting budget) := funext fun f => by
  simp only [Setter.at, Setter.counting, Simulator.counting, run_bind, PMF.pure_map]
  congr; funext st x shown; split; exacts [run_bind .., rfl]
theorem HidesBy.relays {B' : Argument 256 Key Model Safeguards Request} {X : Relays A B'} (runs : ∀ f, ∃ names, X.Runs f names) {S'} (T : ∀ f, X.Simulates (S f) (S' f)) (h : HidesBy l R A budget S ζ) : HidesBy l R B' budget S' ζ := fun m s _ V _ fair bound =>
  Below.map _ (fun f => let ⟨_, k⟩ := runs f; (Relays.real_eq k).1) (fun f => Relays.ideal_eq (T f)) (h m s _ (X.watcher V) _ (Relays.fair_back (X := X) fair) fun _ => Relays.down_bound _ _ _ (bound _))
theorem HidesBy.lifts {B' : Argument 256 Key Model Safeguards Request} {X : Lifts A B'} (runs : ∀ f, endRule.on f = f → ∃ names keys, X.Runs f names keys) {n} (few : ∀ start, Wrap.Few (X.opening start) n) {S'} (T : ∀ f, X.Simulates (S f) (S' f)) (h : HidesBy l R A budget S ζ) :
    HidesBy l R B' budget S' fun t => ζ (t + n) + stuckAt l := fun m s _ V Z fair bound =>
  Below.reads _ (fun f e => let ⟨_, _, k⟩ := runs f e; (Lifts.real_eq k).1) (fun f => (Lifts.ideal_eq (R := R) (V := V) (Z := Z) (model := m) (guard := s) (T f)).1)
    (h m s _ (X.watcher V) _ (Lifts.fair_back (X := X) fair) fun _ => Wrap.watch_bound (fun _ => Lifts.down_bound _ _ (bound _)) _ _ (few _))
variable {K' : Type} {B' : Argument 256 K' Model Safeguards Request} {R' : Relation K' Model Safeguards Request Shown} {budget' : Budget K' Request}
theorem HidesBy.wraps {X : Wraps A B'} (C : X.Carries R R' budget budget') {S'} (T : ∀ f, X.Simulates (S f) (S' f)) (h : HidesBy l R A budget S ζ) : HidesBy l R' B' budget' S' fun t => ζ (t + X.turns * X.each + X.first) := fun m s _ V _ fair bound =>
  Below.map _ (fun f => (Wraps.real_eq (Rel := fun _ _ _ => True) C fair f (fun _ _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1) (fun f => (Wraps.ideal_eq (V := V) C fair (T f)).1)
    (h m s _ (X.watcher V) _ (Wraps.asker_fair (V := V) C fair) (Wraps.watcher_bound bound))
theorem HidesBy.lazily {X : Lazily A B'} (C : X.Carries R R' budget budget') {S'} (T : ∀ f, X.Simulates R' (S f) (S' f)) (h : HidesBy l R A budget S ζ) : HidesBy l R' B' budget' S' fun t => ζ (t + X.turns * (X.each + X.first)) := fun m s _ V Z fair bound =>
  Below.map _ (fun f => (Lazily.real_eq (Rel := fun _ _ _ => True) C fair f (fun _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1) (fun f => (Lazily.ideal_eq (V := V) C fair (T f)).1)
    (h m s _ (X.watcher V Z) _ (Lazily.asker_fair (V := V) C fair) fun _ => Wrap.ahead_bound ⟨X.few.1, X.few.2 _⟩ _ _ _ _ (bound _))
end Setting
open Setting in
/-- **Zero knowledge with picks after queries, by a simulator that sets answers.** -/
theorem Family.bySetting {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request} {R budget n most} (brief : F.Brief n) {S : F.Setter Shown} {ε ζ c : ℝ≥0∞} (small : ε + c * (1 / 2 ^ 250) ≤ ζ)
    (each : ∀ i x l, l.length ≤ most + 2 * n → HidesBy l (R i) (F.argument i x) (budget i) (S i x).at fun t => if t ≤ most then ε + c * stuckAt l else 1) : F.ZeroKnowledgeBySetting R budget S fun t => if t ≤ most then ζ else 1 := by
  intro tI tW tV picker real ideal
  have both {d ζ} (md : Measurable d) (small : meanAt [] d ≤ ζ) (k : ∀ i x keys (c : Choice (R i) (F.argument i x) (budget i) tV) l, l.length ≤ tI + tW + 2 * n → (∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → (F.argument i x).index.run f = .pure (some keys)) →
      Below l (c.real keys) (c.simulated (S i x) keys).run (meanAt l d)) : real ≤ ideal + ζ ∧ ideal ≤ real + ζ :=
    ⟨(Family.mean_le brief picker (fun _ _ _ _ _ => measurable_prob_run ..) (fun _ _ _ _ _ => measurable_prob_run ..) md fun i x y c l a b => k i x y c l a b _).trans (add_le_add le_rfl small),
      (Family.mean_le brief picker (fun _ _ _ _ _ => measurable_prob_run ..) (fun _ _ _ _ _ => measurable_prob_run ..) md fun i x y c l a b => Below.back (k i x y c l a b) _).trans (add_le_add le_rfl small)⟩
  have e l : meanAt l (fun h => ε + c * Star.At.stuck.indicator 1 h) = ε + c * stuckAt l := by
    rw [mean_add measurable_const, mean_const]; exact congrArg _ (MeasureTheory.lintegral_const_mul _ (measurable_stuck.comp (measurable_over _)))
  dsimp only; split
  · refine both ((measurable_stuck.const_mul c).const_add ε) ((e _).trans_le ((add_le_add le_rfl (mul_le_mul_right stuck_le _)).trans small)) fun i x y c l a b => ?_
    have := keyed (each i x l (by omega)) c b
    rwa [if_pos (by omega), ← e] at this
  · exact both (d := fun _ => 1) measurable_const (mean_const _).le fun i x y c l a b => (mean_const (l := l) 1).symm ▸ Below.one
end CommitAndProve.Preprocessing
