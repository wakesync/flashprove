-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedStep.lean: from zero knowledge after every short table of answers, and perfect completeness, to the forms with picks after queries. No protocol is named. -/
import KL.PickedHides
import KL.PathsWrap
noncomputable section
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
open MeasureTheory Proof
variable {α β Key Model Safeguards Request Shown : Type}
/-- The mean under oracles with these answers. -/
def meanAt (asked : Trace 256) (g : Oracle 256 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ f, g (over (asked.lookup ·) f) ∂U 256
/-- No event is likelier in the run than under the law, up to ε. -/
def Under (asked : Trace 256) (a : OracleAlgorithm 256 α) (p : PMF α) (ε : ℝ≥0∞) : Prop := ∀ E, meanAt asked (PrCoins · a E) ≤ prob p E + ε
/-- Zero knowledge where the oracle has these answers. -/
def HidesAt (asked : Trace 256) (R : Relation Key Model Safeguards Request Shown) (A : Argument 256 Key Model Safeguards Request) (budget : Budget Key Request) (S : Simulator A Shown) (ζ : ℕ → ℝ≥0∞) : Prop :=
  ∀ model safeguards (t : ℕ) (V : A.Watcher) Z, Fair R A budget model safeguards Z → (∀ start, (V start).QueryBound t) → Under asked (realExp A model safeguards V Z) (idealExp R A S model safeguards V Z) (ζ t)
namespace Picked
variable {l : Trace 256}
attribute [local simp] List.lookup_append
theorem mean_mono {g g'} (le : ∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → g f ≤ g' f) : meanAt l g ≤ meanAt l g' := lintegral_mono fun _ => le _ fun _ _ e => congrArg (Option.getD · _) e
theorem mean_const (c) : meanAt l (fun _ => c) = c := by simp [meanAt]
theorem mean_add {g g'} (m : Measurable g) : meanAt l (fun f => g f + g' f) = meanAt l g + meanAt l g' := lintegral_add_left (m.comp (measurable_over _)) _
theorem mean_sum {ι} [Fintype ι] [Nonempty ι] {g : ι → _} (m : ∀ i, Measurable (g i)) : meanAt l (fun f => expect (.uniformOfFintype ι) (g · f)) = expect (.uniformOfFintype ι) fun i => meanAt l (g i) := by
  simp only [meanAt, expect_uniform]
  exact (lintegral_finsetSum _ fun r _ => ((m r).comp (measurable_over _)).const_mul _).trans (Finset.sum_congr rfl fun r _ => lintegral_const_mul _ ((m r).comp (measurable_over _)))
theorem measurable_at (q) {g : Digest 256 → Oracle 256 → ℝ≥0∞} (m : ∀ r, Measurable (g r)) : Measurable fun f => g (f q) f := by
  rw [show (fun f => g (f q) f) = fun f => ∑ r, if f q = r then g r f else 0 by simp]
  exact Finset.measurable_sum _ fun r _ => .ite (measurableSet_eq_fun (measurable_pi_apply q) measurable_const) (m r) measurable_const
/-- One more answer. -/
theorem mean_ask (q) {g : Digest 256 → Oracle 256 → ℝ≥0∞} (m : ∀ r, Measurable (g r)) : meanAt l (fun f => g (f q) f) = meanAt l fun f => meanAt (l ++ [(q, f q)]) (g (f q)) := by
  cases e : l.lookup q with
  | some r =>
    have same : (fun y => (l ++ [(q, r)]).lookup y) = (l.lookup ·) := funext fun y => by
      by_cases c : y = q; exacts [by simp [c, e], by simp [List.lookup_cons, beq_false_of_ne c]]
    simp [meanAt, over, e, same, -List.lookup_append]
  | none =>
    have same r f : over (l.lookup ·) (Function.update f q r) = over ((l ++ [(q, r)]).lookup ·) f := funext fun y => by
      by_cases c : y = q; exacts [by simp [over, c, e], by simp [over, c, List.lookup_cons, beq_false_of_ne c]]
    have now r f : over ((l ++ [(q, r)]).lookup ·) f q = r := by simp [over, e]
    refine (lintegral_U_resample q ((measurable_at q m).comp (measurable_over _))).trans (.trans ?_ (lintegral_U_resample q ((measurable_at q (g := fun r _ => meanAt (l ++ [(q, r)]) (g r)) fun _ => measurable_const).comp (measurable_over _))).symm)
    simp [same, now, meanAt, -List.lookup_append]
theorem measurable_after {g : α → Oracle 256 → ℝ≥0∞} (m : ∀ a, Measurable (g a)) : ∀ c : OracleAlgorithm 256 α, Measurable fun f => expect (c.run f) (g · f)
  | .pure a => by simpa [OracleAlgorithm.run, expect_pure] using m a
  | .query q k => measurable_at q fun r => measurable_after m (k r)
  | .sample _ k => by
    simp only [OracleAlgorithm.run, expect_bind, expect_uniform]
    exact Finset.measurable_sum _ fun r _ => (measurable_after m (k r)).const_mul _
/-- What a run gave, it may give under all oracles with its answers. -/
def Gave (c : OracleAlgorithm 256 α) (n : ℕ) (l : Trace 256) (y : α × Trace 256) : Prop := y.2.length ≤ n ∧ ∀ f, (∀ q, ∀ r ∈ (l ++ y.2).lookup q, f q = r) → y.1 ∈ (c.run f).support
/-- **The step.** A bound that holds after each end of a run holds before it. -/
theorem step : ∀ (c : OracleAlgorithm 256 α) n l {g g' : α × Trace 256 → Oracle 256 → ℝ≥0∞}, c.QueryBound n → (∀ y, Measurable (g y)) → (∀ y, Measurable (g' y)) →
    (∀ y, Gave c n l y → meanAt (l ++ y.2) (g y) ≤ meanAt (l ++ y.2) (g' y)) → meanAt l (fun f => expect (c.withTrace.run f) (g · f)) ≤ meanAt l fun f => expect (c.withTrace.run f) (g' · f)
  | .pure a, _, l, _, _, _, _, _, le => by simpa [OracleAlgorithm.withTrace, OracleAlgorithm.run, expect_pure] using le (a, []) ⟨Nat.zero_le _, fun _ _ => by simp [OracleAlgorithm.run]⟩
  | .sample _ k, n, l, _, _, b, m, m', le => by
    simp only [OracleAlgorithm.withTrace, OracleAlgorithm.run, expect_bind]
    rw [mean_sum fun _ => measurable_after m _, mean_sum fun _ => measurable_after m' _]
    exact expect_mono _ fun i => step (k i) n l (by cases n <;> exact b i) m m' fun y u => le y ⟨u.1, fun f e => (PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, u.2 f e⟩⟩
  | .query q k, n + 1, l, g, g', b, m, m', le => by
    simp only [OracleAlgorithm.withTrace, OracleAlgorithm.run, run_bind, expect_bind, expect_pure]
    rw [mean_ask q (g := fun r f => expect ((k r).withTrace.run f) fun y => g (y.1, (q, r) :: y.2) f) fun _ => measurable_after (fun _ => m _) _,
      mean_ask q (g := fun r f => expect ((k r).withTrace.run f) fun y => g' (y.1, (q, r) :: y.2) f) fun _ => measurable_after (fun _ => m' _) _]
    refine mean_mono fun f old => step (k _) n _ (b _) (fun _ => m _) (fun _ => m' _) fun y u => ?_
    rw [List.append_assoc]
    refine le (y.1, (q, f q) :: y.2) ⟨Nat.succ_le_succ u.1, fun h e => ?_⟩
    have : h q = f q := e q _ (by cases z : l.lookup q; exacts [by simp [z], by simp [z, old q _ z]])
    rw [OracleAlgorithm.run, this]; exact u.2 h (by rwa [List.append_assoc])
theorem loop_keeps {X Pf I} {W : Wrap.World X Pf} {Z : View 256 I X Pf → Option X} {P : _ → Prop} (answer : ∀ s q, ∀ o ∈ (W.answer s q).support, P (q, o.1)) (V) :
    ∀ v s, ∀ w ∈ (Wrap.loop W Z V v s).support, w.ivk = v.ivk ∧ v.trace ⊆ w.trace ∧ ((∀ e ∈ v.trace, P e) → ∀ e ∈ w.trace, P e) := by
  have stop {v w : View 256 I X Pf} (m : w ∈ (PMF.pure v).support) : w.ivk = v.ivk ∧ v.trace ⊆ w.trace ∧ ((∀ e ∈ v.trace, P e) → ∀ e ∈ w.trace, P e) := by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, .refl _, id⟩
  induction V with
  | halt => exact fun _ _ _ => stop
  | query q k ih =>
    intro v s w m; obtain ⟨o, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨a, b, c⟩ := ih _ _ _ w m
    exact ⟨a, (List.append_subset.1 b).1, fun d => c (List.forall_mem_append.2 ⟨d, List.forall_mem_singleton.2 (answer _ _ o u)⟩)⟩
  | sample _ k ih => exact fun v s w m => let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (ih _ _ _ w m :)
  | request k ih =>
    intro v s w m; rw [Wrap.loop] at m; split at m; · exact stop m
    exact let ⟨_, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (ih _ _ _ _ w m :)
variable {R : Relation Key Model Safeguards Request Shown} {A : Argument 256 Key Model Safeguards Request} {budget : Budget Key Request} {S : Simulator A Shown} {keys : A.Keys}
def Fits (l : Trace 256) (keys : A.Keys) : Set A.View := {v | v.ivk.1 = keys ∧ ∃ f : Oracle 256, (∀ q, ∀ r ∈ l.lookup q, f q = r) ∧ ∀ e ∈ v.trace, f e.1 = e.2}
theorem none_le {p : PMF α} {E c} (k : ∀ a ∈ p.support, a ∉ E) : prob p E ≤ c := (Wraps.prob_on (F := ∅) k).trans (by simp [prob])
theorem after_loop (shown Z E) (V) : ∀ v s, prob (idealLoop A S shown Z V v s) (E ∩ Fits l keys) ≤ prob (idealLoop A (S.after keys l) shown Z V v (l ++ v.trace, s)) E := by
  induction V with
  | halt => exact fun _ _ => prob_mono _ Set.inter_subset_left
  | sample _ k ih => exact fun v s => (prob_bind ..).trans_le ((expect_mono _ fun _ => ih ..).trans_eq (prob_bind ..).symm)
  | request k ih =>
    intro v s; rw [idealLoop, idealLoop]; cases Z v; · exact prob_mono _ Set.inter_subset_left
    simp only [Simulator.after, prob_bind, expect_map]
    exact expect_mono _ fun _ => (ih _ _ _ _ :)
  | query q k ih =>
    intro v s; simp only [idealLoop, Simulator.after, prob_bind, expect_map]
    refine expect_mono _ fun o => ?_
    by_cases e : ((l ++ v.trace).lookup q).getD o.1 = o.1
    · simp only [e, List.append_assoc]; exact (ih _ _ _ :)
    rw [Wraps.ideal_loop]
    refine none_le fun w m ⟨_, _, f, a, b⟩ => e ?_
    obtain ⟨u, u'⟩ := List.append_subset.1 (loop_keeps (P := fun _ => True) (fun _ _ _ _ => trivial) _ _ _ w m).2.1
    have now : f q = o.1 := b _ (u' (.head _))
    cases z : l.lookup q; swap; · simp [z, ← a q _ z, now]
    cases y : v.trace.lookup q; · simp [z, y]
    obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 y
    simp [z, y, ← now, (b _ (u (c ▸ List.mem_append_right _ (.head _))) :)]
theorem real_under {f} (e : A.index.run f = .pure (some keys)) (m s) (V : A.Watcher) (Z : A.Environment) : (realExp (A.under keys) m s V Z).run f = (realExp A m s V Z).run f := (Wraps.real_run (A := A.under keys) (keys := keys) rfl ..).trans (Wraps.real_run e ..).symm
theorem Under.back {a : OracleAlgorithm 256 α} {p ε} (k : Under l a p ε) (E) : prob p E ≤ meanAt l (PrCoins · a E) + ε := by
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one p Eᶜ))).1 ?_
  rw [prob_add_compl, ← mean_const (l := l) 1, ← funext fun f => prob_add_compl (a.run f) E, mean_add (measurable_prob_run ..), add_assoc, add_comm ε]
  exact add_le_add le_rfl (k _)
/-- With honest keys and kept answers the simulator is as near. -/
theorem after {ζ t} (k : HidesAt l R A budget S ζ) (c : Choice R A budget t) (honest : ∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → A.index.run f = .pure (some keys)) : Under l (c.real keys) (c.ideal keys (fun _ => S) l) (ζ t) := fun E => by
  refine le_trans (mean_mono fun f a => ?_) ((k _ _ _ _ _ c.fair c.few (E ∩ some '' Fits l keys)).trans (add_le_add ?_ le_rfl))
  · rw [PrCoins, show (c.real keys).run f = _ from real_under (honest f a) ..]
    refine Wraps.prob_on fun o m u => ⟨u, ?_⟩
    rw [Wraps.real_run (honest f a)] at m
    obtain ⟨_, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨w, z, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨b, -, d⟩ := loop_keeps (W := Wraps.honest A keys f) (P := fun e => f e.1 = e.2) (fun _ _ _ u => by cases (PMF.mem_support_pure_iff ..).1 u; rfl) _ _ _ w z
    exact ⟨w, ⟨congrArg (·.1) b, f, a, d nofun⟩, rfl⟩
  refine (prob_bind ..).trans_le (le_of_le_of_eq (expect_mono _ ?_) ((prob_bind ..).trans (expect_map ..)).symm)
  rintro (_ | ⟨⟨own, p⟩, st⟩); · exact prob_mono _ Set.inter_subset_left
  simp only [Option.map_some, prob_map, Set.preimage_inter, Set.preimage_image_eq _ (Option.some_injective _)]
  by_cases e : own = keys
  · subst e; simpa using after_loop (l := l) (keys := own) _ _ _ _ ⟨_, [], [], []⟩ st
  rw [Wraps.ideal_loop]
  exact none_le fun w m u => e ((congrArg (·.1) (loop_keeps (P := fun _ => True) (fun _ _ _ _ => trivial) _ _ _ w m).1).symm.trans u.2.1)
theorem Under.map {a : OracleAlgorithm 256 α} {b : OracleAlgorithm 256 β} {q ε} (F : β → α) (real : ∀ f, a.run f = (b.run f).map F) (k : Under l b q ε) : Under l a (q.map F) ε := fun E => by
  simpa only [PrCoins, real, prob_map] using k (F ⁻¹' E)
theorem Under.one {a : OracleAlgorithm 256 α} {p} : Under l a p 1 := fun _ => le_add_left ((mean_mono fun _ _ => prob_le_one ..).trans (mean_const 1).le)
theorem Under.mono {a : OracleAlgorithm 256 α} {p ε ε'} (k : Under l a p ε) (le : ε ≤ ε') : Under l a p ε' := fun E => (k E).trans (add_le_add le_rfl le)
/-- Up to so many queries. -/
theorem HidesAt.upTo {ζ ζ' most} (k : HidesAt l R A budget S ζ) (small : ∀ q ≤ most, ζ q ≤ ζ') : HidesAt l R A budget S fun t => if t ≤ most then ζ' else 1 := fun m s t V Z fair few => by
  dsimp only; split; exacts [Under.mono (k m s t V Z fair few) (small _ ‹_›), Under.one]
theorem HidesAt.core {L : Linking A} {S : L.Simulator Shown} {N links turns ζ} (few : N ≤ turns) (k : HidesAt l R.withLinks L.argument (renewing links N turns) S.linked ζ) : HidesAt l R A (Preprocessing.upTo N) S.toSimulator ζ := fun m s t V Z fair bound E => by
  have := k m s t (upStart L V) _ (fair_up L few fair) (fun _ => upWatcher_queryBound L _ t (bound _)) (Option.map (upView L) '' E)
  simpa only [idealExp_up, realExp_up, PrCoins_map, prob_map, (Option.map_injective (upView_injective L)).preimage_image] using this
theorem HidesAt.refused {ζ} (index : A.index = .pure none) (start : S.start = .pure none) : HidesAt l R A budget S ζ := fun m s t V Z _ _ E => by
  simp only [realExp, Argument.withKeys, index, idealExp, start, PMF.pure_bind, OracleAlgorithm.bind, PrCoins, OracleAlgorithm.run, mean_const]; exact le_self_add
variable {K' : Type} {B' : Argument 256 K' Model Safeguards Request} {R' : Relation K' Model Safeguards Request Shown} {budget' : Budget K' Request}
theorem HidesAt.wraps {X : Wraps A B'} (C : X.Carries R R' budget budget') {S' ζ} (T : X.Simulates S S') (h : HidesAt l R A budget S ζ) : HidesAt l R' B' budget' S' fun t => ζ (t + X.turns * X.each + X.first) := fun m s t V Z fair bound => by
  rw [(Wraps.ideal_eq (V := V) C fair T).1]
  exact Under.map _ (fun f => (Wraps.real_eq (Rel := fun _ _ _ => True) C fair f (fun _ _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1) (h m s _ (X.watcher V) _ (Wraps.asker_fair (V := V) C fair) (Wraps.watcher_bound bound))
end Picked
namespace Family
open Picked
variable {Input : Type} {Key Model Safeguards Request Shown : Input → Type} {F : Family 256 Key Model Safeguards Request}
  {R : ∀ input, Relation (Key input) (Model input) (Safeguards input) (Request input) (Shown input)} {budget : ∀ input, Budget (Key input) (Request input)}
variable (F) in
/-- Step 2 and the indexer ask few queries, and the indexer draws no coins. -/
def Brief (n : ℕ) : Prop := ∀ input, (F.digests input).QueryBound n ∧ ∀ digests, let index := (F.argument input digests).index; index.QueryBound n ∧ ∀ f, ∃ keys, index.run f = .pure keys
theorem somes (p : PMF (Option (Oracle 256 → ℝ≥0∞))) (f) : ∑' g, p (some g) * g f = expect p (Option.elim · 0 (· f)) :=
  (Option.some_injective _).tsum_eq (f := fun o => p o * o.elim 0 (· f)) (by rintro (_ | _) u; exacts [by simp at u, ⟨_, rfl⟩])
theorem mean_eq {tI tW tV} (picker : F.Picker R budget tI tW tV) (value) : mean picker value = meanAt [] fun f => expect (picker.1.withTrace.run f) fun a => expect ((F.digests a.1.1).withTrace.run f) fun b =>
    expect ((F.argument a.1.1 b.1).index.withTrace.run f) fun c => (c.1.bind fun keys => (a.1.2 b.1 keys).map (keys, ·)).elim 0 fun d => expect (d.2.1.withTrace.run f) fun e => value _ _ d.1 e.1 (a.2 ++ b.2 ++ c.2 ++ e.2) f := by
  refine lintegral_congr fun f => (somes _ f).trans ?_
  simp only [afterPick, Argument.withKeysAndTrace, bind_eq, run_bind, expect_bind]
  refine expect_congr _ fun a => expect_congr _ fun b => expect_congr _ fun ⟨o, _⟩ => ?_
  obtain _ | keys := o; · exact expect_pure ..
  simp only [run_bind, expect_bind, Option.bind_some]
  cases a.1.2 b.1 keys <;> simp [run_bind, expect_bind, OracleAlgorithm.run, expect_pure]; rfl
/-- **A bound after every pick is one on the mean.** -/
theorem mean_le {n tI tW tV} (brief : F.Brief n) (picker : F.Picker R budget tI tW tV) {value value'} {d : Oracle 256 → ℝ≥0∞} (m : ∀ i x k c l, Measurable (value i x k c l)) (m' : ∀ i x k c l, Measurable (value' i x k c l)) (md : Measurable d)
    (le : ∀ i x k c l, l.length ≤ tI + tW + 2 * n → (∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → (F.argument i x).index.run f = .pure (some k)) → meanAt l (value i x k c l) ≤ meanAt l (value' i x k c l) + meanAt l d) :
    mean picker value ≤ mean picker value' + meanAt [] d := by
  have more {α} (c : OracleAlgorithm 256 α) n l {g g' : α × Trace 256 → Oracle 256 → ℝ≥0∞} (b : c.QueryBound n) (m : ∀ y, Measurable (g y)) (m' : ∀ y, Measurable (g' y))
      (le : ∀ y, Gave c n l y → meanAt (l ++ y.2) (g y) ≤ meanAt (l ++ y.2) (g' y) + meanAt (l ++ y.2) d) : meanAt l (fun f => expect (c.withTrace.run f) (g · f)) ≤ meanAt l (fun f => expect (c.withTrace.run f) (g' · f)) + meanAt l d := by
    have := step c n l (g' := fun y f => g' y f + d f) b m (fun y => (m' y).add md) fun y u => (le y u).trans_eq (mean_add (m' y)).symm
    simp only [expect_add, expect_const] at this
    exact this.trans_eq (mean_add (measurable_after m' _))
  have last {value : ∀ i x, _ → Choice (R i) (F.argument i x) (budget i) tV → Trace 256 → Oracle 256 → ℝ≥0∞} (m : ∀ i x k c l, Measurable (value i x k c l)) i x l (o : Option ((F.argument i x).Keys × Within 256 tW _)) :
      Measurable fun f => o.elim 0 fun d => expect (d.2.1.withTrace.run f) fun e => value i x d.1 e.1 (l ++ e.2) f := by cases o; exacts [measurable_const, measurable_after (fun _ => m ..) _]
  rw [mean_eq, mean_eq]
  refine more _ _ _ picker.2 (fun _ => measurable_after (fun _ => measurable_after (fun _ => last m ..) _) _) (fun _ => measurable_after (fun _ => measurable_after (fun _ => last m' ..) _) _) fun a u => ?_
  refine more _ _ _ (brief _).1 (fun _ => measurable_after (fun _ => last m ..) _) (fun _ => measurable_after (fun _ => last m' ..) _) fun b v => ?_
  refine more _ _ _ ((brief _).2 _).1 (fun _ => last m ..) (fun _ => last m' ..) fun ⟨o, c⟩ w => ?_
  obtain _ | keys := o; · exact le_self_add
  simp only [Option.bind_some]
  obtain _ | second := a.1.2 b.1 keys; · exact le_self_add
  refine more _ _ _ second.2 (fun _ => m ..) (fun _ => m' ..) fun e z => le _ _ _ _ _ (by have := u.1; have := v.1; have := w.1; have := z.1; simp at *; omega) fun f k => ?_
  obtain ⟨_, y⟩ := ((brief _).2 b.1).2 f
  have := w.2 f fun q r s => k q r (by rw [List.lookup_append]; erw [s]; rfl)
  rw [y] at this ⊢; exact congrArg _ ((PMF.mem_support_pure_iff ..).1 this).symm
/-- **Zero knowledge with picks after queries**, from that after each table, at an error that may follow the table through the mean of d. -/
theorem zeroKnowledge {n most} (brief : F.Brief n) {S : F.Simulator Shown} {ε ζ} {d : Oracle 256 → ℝ≥0∞} (md : Measurable d) (small : ε + meanAt [] d ≤ ζ)
    (each : ∀ i x l, l.length ≤ most + 2 * n → HidesAt l (R i) (F.argument i x) (budget i) (S i x l) fun t => if t ≤ most then ε + meanAt l d else 1) : F.ZeroKnowledge R budget S fun t => if t ≤ most then ζ else 1 := by
  intro tI tW tV picker real ideal
  have both {d ζ} (md : Measurable d) (small : meanAt [] d ≤ ζ) (k : ∀ i x keys (c : Choice (R i) (F.argument i x) (budget i) tV) l, l.length ≤ tI + tW + 2 * n → (∀ f, (∀ q, ∀ r ∈ l.lookup q, f q = r) → (F.argument i x).index.run f = .pure (some keys)) →
      Under l (c.real keys) (c.ideal keys (S i x) l) (meanAt l d)) : real ≤ ideal + ζ ∧ ideal ≤ real + ζ :=
    ⟨(mean_le brief picker (fun _ _ _ _ _ => measurable_prob_run ..) (fun _ _ _ _ _ => measurable_const) md fun i x y c l a b => by rw [mean_const]; exact k i x y c l a b _).trans (add_le_add le_rfl small),
      (mean_le brief picker (fun _ _ _ _ _ => measurable_const) (fun _ _ _ _ _ => measurable_prob_run ..) md fun i x y c l a b => by rw [mean_const]; exact Under.back (k i x y c l a b) _).trans (add_le_add le_rfl small)⟩
  dsimp only; split
  · refine both (d := fun f => ε + d f) (md.const_add _) (by rwa [mean_add measurable_const, mean_const]) fun i x y c l a b => ?_
    have := after (each i x l (by omega)) c b
    rwa [if_pos (by omega), ← mean_const (l := l) ε, ← mean_add measurable_const] at this
  · exact both (d := fun _ => 1) measurable_const (mean_const _).le fun i x y c l a b E => (mean_const (l := l) 1).symm ▸ Under.one E
theorem null {lam} {l : Trace lam} {g : Oracle lam → ℝ≥0∞} (m : Measurable g) (k : ∫⁻ f, g f ∂U lam = 0) : ∫⁻ f, g (over (l.lookup ·) f) ∂U lam = 0 := by
  induction l using List.reverseRecOn with
  | nil => exact k
  | append_singleton l e ih =>
    obtain ⟨q, r⟩ := e
    cases z : l.lookup q with
    | some _ => exact (congrArg (fun T => ∫⁻ f, g (over T f) ∂U lam) (funext fun y => by by_cases c : y = q <;> simp [List.lookup_append, List.lookup_cons, c, z, beq_false_of_ne])).trans ih
    | none =>
      replace ih := Finset.sum_eq_zero_iff.1 ((lintegral_U_resample q (m.comp (measurable_over _))).symm.trans ih) r (Finset.mem_univ _)
      refine .trans (lintegral_congr fun f => congrArg g (funext fun y => ?_)) ((mul_eq_zero.1 ih).resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
      by_cases c : y = q <;> simp [over, List.lookup_append, List.lookup_cons, c, z, beq_false_of_ne]
theorem none {α} {p : PMF α} {g : α → ℝ≥0∞} (k : ∀ a ∈ p.support, g a ≤ 0) : expect p g ≤ 0 := (ENNReal.tsum_eq_zero.2 fun a => by by_cases m : a ∈ p.support; exacts [by simp [le_zero_iff.1 (k a m)], by simp [(p.apply_eq_zero_iff a).2 m]]).le
open VerifiableInference in
/-- What is 0 at each oracle under its keys is 0 in the mean. -/
theorem never {n tI tW tV} (brief : F.Brief n) (picker : F.Picker R budget tI tW tV) {value} (k : ∀ i x keys c l f, (F.argument i x).index.run f = .pure (some keys) → value i x keys c l f ≤ 0) : mean picker value ≤ 0 := by
  rw [mean_eq]
  refine (mean_mono fun f _ => ?_).trans (mean_const 0).le
  refine none fun a _ => none fun b _ => none fun ⟨o, c⟩ m => ?_
  obtain _ | keys := o; · exact le_rfl
  simp only [Option.bind_some]
  obtain _ | second := a.1.2 b.1 keys; · exact le_rfl
  obtain ⟨_, y⟩ := ((brief _).2 b.1).2 f
  have : some keys ∈ ((F.argument _ b.1).index.run f).support := by
    rw [← RandomizedOracleAlgorithm.run_ofCommitAndProve, ← run_withQueryLog_fst, RandomizedOracleAlgorithm.run_ofCommitAndProve_withQueryLog]; exact (PMF.mem_support_bind_iff ..).2 ⟨_, m, (PMF.mem_support_pure_iff ..).2 rfl⟩
  rw [y] at this; cases (PMF.mem_support_pure_iff ..).1 this
  exact none fun e _ => k _ _ _ _ _ _ y
theorem opens {n tI tW tV} (brief : F.Brief n) (picker : F.Picker R budget tI tW tV) (each : ∀ i x m s, Pr (openExp (F.argument i x) m s) (fun _ => {some false}) ≤ 0) :
    mean picker (fun _ _ keys choice _ f => PrCoins f (openExp (.under keys) choice.model choice.safeguards) {some false}) ≤ 0 := by
  have opens {i x} {keys : (F.argument i x).Keys} {f m s} (e : (F.argument i x).index.run f = .pure (some keys)) : (openExp (.under keys) m s).run f = (openExp (F.argument i x) m s).run f := by
    simp only [openExp, Argument.withKeys, Argument.under, run_bind, e, OracleAlgorithm.run, PMF.pure_bind]
  refine (mean_le brief picker (value' := fun _ _ _ _ _ _ => 0) (d := fun _ => 0) (fun _ _ _ _ _ => measurable_prob_run ..) (fun _ _ _ _ _ => measurable_const) measurable_const fun i x keys c l _ e => ?_).trans (by rw [mean_const, add_zero]; exact never brief picker fun _ _ _ _ _ _ _ => le_rfl)
  exact (mean_mono fun f a => (congrArg (prob · _) (opens (e f a))).le).trans ((null (measurable_prob_run ..) (le_zero_iff.1 (each i x ..))).trans_le zero_le)
/-- **Perfect completeness with picks after queries.** -/
theorem completeness {n} (brief : F.Brief n) (each : ∀ i x, Preprocessing.Completeness (R i) (F.argument i x) (budget i) 0) : F.Completeness R budget 0 := fun _ _ _ picker =>
  ⟨opens brief picker fun i x => (each i x).opens, never brief picker fun i x _ c _ f y => (congrArg (prob · _) (real_under y ..)).trans_le ((each i x).serves _ _ _ _ c.fair f)⟩
end Family
end CommitAndProve.Preprocessing
