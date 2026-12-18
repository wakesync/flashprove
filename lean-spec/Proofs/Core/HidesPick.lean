-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Notion
import Proofs.Core.HidesAt
import Proofs.Wrapper.Wrap

/-! From zero knowledge after every short query log to zero knowledge with picks after queries. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open Statements Prob MeasureTheory
open HashCore.ZK (ovr measurable_ovr lintegral_resample)
variable {α β : Type} {l : Trace}

theorem measurable_at (q) {g : Digest → Hash → ℝ≥0∞} (m : ∀ r, Measurable (g r)) : Measurable fun f : Hash => g (f q) f := by
  rw [show (fun f : Hash => g (f q) f) = fun f => ∑ r, if f q = r then g r f else 0 by simp]
  exact Finset.measurable_sum _ fun r _ => .ite (measurableSet_eq_fun (measurable_pi_apply q) measurable_const) (m r) measurable_const
theorem measurable_after {g : α → Hash → ℝ≥0∞} (m : ∀ a, Measurable (g a)) : ∀ c : RandomizedAlgorithm α, Measurable fun f => expect (c.run f) (g · f)
  | .done a => by simpa [RandomizedAlgorithm.run, expect_pure] using m a
  | .query q k => measurable_at q fun r => measurable_after m (k r)
  | .sample _ k => by
    simp only [RandomizedAlgorithm.run, expect_bind]
    simp only [expect_fintype (PMF.uniformOfFintype _)]
    exact Finset.measurable_sum _ fun r _ => (measurable_after m (k r)).const_mul _
theorem measurable_event (c : RandomizedAlgorithm α) (E) : Measurable fun f => (c.run f).toOuterMeasure E := by
  simpa only [RandomizedAlgorithm.run_toSrc] using! FlashProve.Proof.measurable_run E c.toSrc
theorem mean_sum {T ι} [Fintype ι] (p : PMF ι) {g : ι → _} (m : ∀ i, Measurable (g i)) : mean T (fun f => expect p (g · f)) = expect p fun i => mean T (g i) := by
  simp only [mean, expect_fintype p]
  exact (lintegral_finset_sum _ fun r _ => ((m r).comp (measurable_ovr _)).const_mul _).trans (Finset.sum_congr rfl fun r _ => lintegral_const_mul _ ((m r).comp (measurable_ovr _)))

theorem mean_ask (q) {g : Digest → Hash → ℝ≥0∞} (m : ∀ r, Measurable (g r)) :
    mean (l.lookup ·) (fun f => g (f q) f) = mean (l.lookup ·) fun f => mean ((l ++ [(q, f q)]).lookup ·) (g (f q)) := by
  cases e : l.lookup q with
  | some r =>
    have same : (fun y => (l ++ [(q, r)]).lookup y) = (l.lookup ·) := funext fun y => by
      by_cases c : y = q; exacts [by simp [c, e, List.lookup_append], by simp [List.lookup_append, List.lookup_cons, beq_false_of_ne c]]
    have now h : ovr (l.lookup ·) h q = r := by simp [ovr, e]
    simp only [mean, now, same]; simp
  | none =>
    have same r f : ovr (l.lookup ·) (Function.update f q r) = ovr ((l ++ [(q, r)]).lookup ·) f := funext fun y => by
      by_cases c : y = q; exacts [by simp [ovr, c, e, List.lookup_append], by simp [ovr, c, List.lookup_append, List.lookup_cons, beq_false_of_ne c]]
    have now r f : ovr ((l ++ [(q, r)]).lookup ·) f q = r := by simp [ovr, e, List.lookup_append]
    refine (lintegral_resample q ((measurable_at q m).comp (measurable_ovr _))).trans (.trans ?_ (lintegral_resample q
      ((measurable_at q (g := fun r _ => mean ((l ++ [(q, r)]).lookup ·) (g r)) fun _ => measurable_const).comp (measurable_ovr _))).symm)
    simp only [Function.comp, same, now, mean]; simp

/-- After a run, the hash function is uniform apart from the answers so far. -/
theorem fresh : ∀ (c : RandomizedAlgorithm α) (l : Trace) {g : α × Trace → Hash → ℝ≥0∞}, (∀ y, Measurable (g y)) →
    mean (l.lookup ·) (fun f => expect (c.withTrace.run f) (g · f)) = mean (l.lookup ·) fun f => expect (c.withTrace.run f) fun y => mean ((l ++ y.2).lookup ·) (g y)
  | .done a, l, _, _ => by simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, expect_pure, List.append_nil, mean_const]
  | .sample _ k, l, g, m => by
    simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, expect_bind]
    rw [mean_sum _ fun _ => measurable_after m _, mean_sum _ fun _ => measurable_after (g := fun y _ => mean ((l ++ y.2).lookup ·) (g y)) (fun _ => measurable_const) _]
    exact congrArg _ (funext fun i => fresh (k i) l m)
  | .query q k, l, g, m => by
    simp only [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.run_bind, expect_bind, expect_pure]
    rw [mean_ask q (g := fun r f => expect ((k r).withTrace.run f) fun y => g (y.1, (q, r) :: y.2) f) fun _ => measurable_after (fun _ => m _) _,
      mean_ask q (g := fun r f => expect ((k r).withTrace.run f) fun y => mean ((l ++ (q, r) :: y.2).lookup ·) (g (y.1, (q, r) :: y.2))) fun _ => measurable_after (fun _ => measurable_const) _]
    refine congrArg _ (funext fun f => (fresh (k _) _ (g := fun y => g (y.1, (q, f q) :: y.2)) fun _ => m _).trans ?_)
    simp only [List.append_assoc, List.singleton_append]

def Has (h : Hash) (l : Trace) : Prop := ∀ e ∈ l, h e.1 = e.2
theorem Has.consistent {h} (k : Has h l) : l.Consistent := fun _ _ _ a b => (k _ a).symm.trans (k _ b)
theorem looked (k : l.Consistent) {q a} (m : (q, a) ∈ l) : l.lookup q = some a := by
  cases e : l.lookup q with
  | none => simpa using List.lookup_eq_none_iff.1 e _ m
  | some b => obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 e; exact congrArg _ (k q b a (c ▸ List.mem_append_right _ (.head _)) m)
theorem has_ovr (k : l.Consistent) (h) : Has (ovr (l.lookup ·) h) l := fun e m => congrArg (Option.getD · _) (looked k m)

theorem gave {h} : ∀ (c : RandomizedAlgorithm α) n, c.QueryBound n → ∀ y ∈ (c.withTrace.run h).support, y.2.length ≤ n ∧ Has h y.2 ∧ ∀ f, Has f y.2 → y.1 ∈ (c.run f).support
  | .done a, _, _, y, m => by cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨Nat.zero_le _, nofun, fun _ _ => (PMF.mem_support_pure_iff ..).2 rfl⟩
  | .sample _ k, n, b, y, m =>
    let ⟨i, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    (gave (k i) n (by cases n <;> exact b i) y m).imp_right (.imp_right fun z f e => (PMF.mem_support_bind_iff ..).2 ⟨i, u, z f e⟩)
  | .query q k, n + 1, b, y, m => by
    rw [RandomizedAlgorithm.withTrace, RandomizedAlgorithm.run, RandomizedAlgorithm.bind_eq, RandomizedAlgorithm.run_bind] at m
    obtain ⟨x, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨a, c, d⟩ := gave (k _) n (b _) x u
    refine ⟨Nat.succ_le_succ a, List.forall_mem_cons.2 ⟨rfl, c⟩, fun f e => ?_⟩
    obtain ⟨e, e'⟩ := List.forall_mem_cons.1 e
    rw [RandomizedAlgorithm.run, show f q = h q from e]; exact d f e'

theorem whole (p : PMF α) (E : Set α) : p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← p.tsum_coe]
  exact tsum_congr fun a => by by_cases c : a ∈ E <;> simp [c]

/-- **The step.** -/
theorem step (n : ℕ) (c : RandomizedAlgorithm α) (a b : α × Trace → RandomizedAlgorithm β) {ε}
    (each : ∀ h, ∀ y ∈ (c.withTrace.run h).support, Under (y.2.lookup ·) (a y).run (b y).run (ε + n * stuckAt (y.2.lookup ·))) :
    statisticalDistance (Prob (c.withTrace >>= a)) (Prob (c.withTrace >>= b)) ≤ ε + n / 2 ^ 250 := by
  have ev {γ δ : Type} (u : PMF γ) (k : γ → PMF δ) (E) : (u.bind k).toOuterMeasure E = expect u fun x => (k x).toOuterMeasure E := FlashProve.Compiler.Ride.event_bind ..
  have times (T) : mean T (fun f => n * FlashProve.Compiler.Star.At.stuck.indicator 1 f) = n * stuckAt T := lintegral_const_mul _ (measurable_stuck.comp (measurable_ovr _))
  have one E : Prob (c.withTrace >>= a) E ≤ Prob (c.withTrace >>= b) E + (ε + n / 2 ^ 250) := by
    have u := fresh c [] (g := fun y f => ((a y).run f).toOuterMeasure E) fun _ => measurable_event ..
    have u' := fresh c [] (g := fun y f => ((b y).run f).toOuterMeasure E) fun _ => measurable_event ..
    have v := fresh c [] (g := fun _ f => n * FlashProve.Compiler.Star.At.stuck.indicator 1 f) fun _ => measurable_stuck.const_mul _
    simp only [expect_const, List.nil_append, times] at u u' v
    simp only [Prob, RandomizedAlgorithm.run_bind, ev]
    refine (le_of_eq u).trans (le_trans ?_ (add_le_add u'.ge (add_le_add (mean_const (fun _ => none) ε).le (v.symm.trans_le ((mul_le_mul_right stuck_le _).trans_eq (mul_one_div ..))))))
    have w := measurable_after (g := fun (y : α × Trace) _ => n * stuckAt (y.2.lookup ·)) (fun _ => measurable_const) c.withTrace
    refine le_of_le_of_eq (lintegral_mono fun h => ?_) ((mean_add (w.const_add ε)).trans (congrArg _ (mean_add w)))
    refine (expect_mono_support _ fun y z => each _ y z E).trans_eq ?_
    simp only [expect_add, expect_const]
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (one E)) (tsub_le_iff_left.2 ?_)
  have all (d : RandomizedAlgorithm β) : Prob d E + Prob d Eᶜ = 1 :=
    (mean_add (T := fun _ => none) (g := fun h => (d.run h).toOuterMeasure E) (measurable_event _ Eᶜ)).symm.trans (by simp only [whole, mean_const])
  refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans (all (c.withTrace >>= b)).le))).1 ?_
  rw [all, add_assoc, add_comm (ε + _)]
  exact (all _).symm.trans_le (add_le_add le_rfl (one _))

theorem distance_le_one (a b : RandomizedAlgorithm α) : statisticalDistance (Prob a) (Prob b) ≤ 1 :=
  have one (d : RandomizedAlgorithm α) (E) : Prob d E ≤ 1 := (lintegral_mono fun h => (le_self_add.trans (whole _ E).le :)).trans (mean_const (fun _ => none) 1).le
  iSup_le fun E => max_le (tsub_le_self.trans (one _ E)) (tsub_le_self.trans (one _ E))

section
variable {Keys K X Pf : Type} {Z : StatefulProver Keys K X Pf} (S : StatefulSimulator Keys K X Pf)

def ideal {n k} (session : Z.Session n k) (keys : Keys) : RandomizedAlgorithm (InstanceView K X Pf) := S.start keys >>= fun x =>
  (session.verifier x.1).steps (.sample · .done) (fun state input => (S.programmed state input).elim (.query input fun a => pure (a, state)) fun a => pure (a, state))
    (fun state y _ => S.simulateProof state y) session.environment session.proofs { key := x.1 } x.2

omit S in
theorem run_steps {W State : Type} (h : Hash) (answer : State → BitString → RandomizedAlgorithm (Digest × State)) (prove : State → X → W → RandomizedAlgorithm (Pf × State)) (E : InstanceView K X Pf → Option (X × W))
    (V : InstanceVerifier X Pf) : ∀ k v s, (V.steps (.sample · .done) answer prove E k v s).run h =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun s q => (answer s q).run h) (fun s x u => (prove s x u).run h) E k v s := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps]; rfl
  | query q next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, ih]; rfl
  | sample b next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run, PMF.bind_pure, ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps]
    · rfl
    rcases E v with _ | ⟨x, u⟩
    · rfl
    simp only [RandomizedAlgorithm.run_bind, ih]; rfl

theorem run_ideal {n k} (session : Z.Session n k) (keys h) : (ideal S session keys).run h = ((S.start keys).run h).bind fun x =>
    (session.verifier x.1).steps (fun _ => PMF.uniformOfFintype _) (fun s q => PMF.pure ((S.programmed s q).getD (h q), s)) (fun s y _ => (S.simulateProof s y).run h)
      session.environment session.proofs { key := x.1 } x.2 := by
  rw [ideal, RandomizedAlgorithm.run_bind]
  refine congrArg _ (funext fun x => (run_steps ..).trans (congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _) (funext₂ fun s q => ?_)))
  cases S.programmed s q <;> rfl

variable (Z) in
/-- Zero knowledge after each query log that fixes the keys. The error reads the queries of the session, those before it and the number of proofs. -/
def HidesAfter (c : ℕ) (index : DeterministicAlgorithm (Option Keys)) (N : ℕ) (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop := ∀ n m k (session : Z.Session n (min k N)) keys (Q : Trace), Q.length ≤ m →
  (∀ h, index.evaluate (ovr (Q.lookup ·) h) = some keys) → Under (Q.lookup ·) (session.real keys).run (ideal S session keys).run (ε n m k + c * stuckAt (Q.lookup ·))
end

theorem bound_bind {a : RandomizedAlgorithm α} {f : α → RandomizedAlgorithm β} {m n} (u : a.QueryBound m) (v : ∀ x, (f x).QueryBound n) : (a >>= f).QueryBound (m + n) := by
  rw [← RandomizedAlgorithm.queryBound_toSrc] at u ⊢
  rw [RandomizedAlgorithm.toSrc_bind]
  exact VerifiableInference.ManyProofsKit.qb_bind u fun x => (RandomizedAlgorithm.queryBound_toSrc ..).2 (v x)

variable {Parameters : Type} {Keys K X Pf : Parameters → Type} {index : ∀ pp, DeterministicAlgorithm (Option (Keys pp))}
  {Z : ∀ pp, StatefulProver (Keys pp) (K pp) (X pp) (Pf pp)} {S : ∀ pp, StatefulSimulator (Keys pp) (K pp) (X pp) (Pf pp)} {N : Parameters → ℕ} {ζ : ℕ → ℕ → ℝ≥0∞}

theorem hides_iff : StatefulProver.ZeroKnowledge index Z S N ζ ↔ ∀ n₀ n₁ n₂ k (picker : ParameterAdversary Keys (fun pp => (Z pp).Session n₂ (min k (N pp))) n₀ n₁),
    let run (view : ∀ pp, (Z pp).Session n₂ (min k (N pp)) → Keys pp → RandomizedAlgorithm (InstanceView (K pp) (X pp) (Pf pp))) :
        RandomizedAlgorithm (Option (Σ pp, Keys pp × (Z pp).Session n₂ (min k (N pp)) × InstanceView (K pp) (X pp) (Pf pp))) :=
      picker.run index >>= fun y => y.1.elim (pure none) fun x => view x.1 x.2.2 x.2.1 >>= fun v => pure (some ⟨x.1, x.2.1, x.2.2, v⟩)
    statisticalDistance (Prob (run fun _ session => session.real)) (Prob (run fun pp => ideal (S pp))) ≤ ζ (n₀ + n₁ + n₂) k := by
  refine forall₅_congr fun n₀ n₁ n₂ k picker => iff_of_eq (congrArg₂ (fun a b => statisticalDistance (Prob a) (Prob b) ≤ _) ?_ ?_) <;>
    refine bind_congr fun | (none, _) => rfl | (some ⟨pp, keys, session⟩, _) => ?_
  · rfl
  simp only [Option.elim_some, ideal, bind_assoc]
  refine bind_congr fun ⟨_, _⟩ => congrArg (InstanceVerifier.steps _ · _ _ _ _ _ _ >>= _) (funext₂ fun s q => ?_)
  cases (S pp).programmed s q <;> rfl

/-- **Zero knowledge with picks after queries.** -/
theorem picked (c₀ : ℕ) {ε : ℕ → ℕ → ℕ → ℝ≥0∞} {u} (few : ∀ pp, (index pp).toRandomized.QueryBound u) (each : ∀ pp, HidesAfter (Z pp) (S pp) c₀ (index pp) (N pp) ε)
    (small : ∀ n m k, 1 ≤ ζ (m + n) k ∨ ε n (m + u) k + c₀ / 2 ^ 250 ≤ ζ (m + n) k) : StatefulProver.ZeroKnowledge index Z S N ζ := by
  refine hides_iff.2 fun n₀ n₁ n₂ k picker => ?_
  obtain big | small := small n₂ (n₀ + n₁) k
  · exact (distance_le_one ..).trans big
  let c : RandomizedAlgorithm (Option (Σ pp, Keys pp × (Z pp).Session n₂ (min k (N pp)))) := picker.1 >>= fun x => (index x.1).toRandomized >>= fun o =>
    o.elim (pure none) fun keys => (x.2 keys).1 >>= fun y => pure (some ⟨x.1, keys, y⟩)
  have e : picker.run index = c.withTrace := congrArg _ (bind_congr fun ⟨_, _⟩ => bind_congr fun | none => rfl | some _ => rfl)
  have bound : c.QueryBound (n₀ + (u + (n₁ + 0))) := bound_bind picker.2 fun x => bound_bind (few _) fun
    | none => trivial | some keys => bound_bind (x.2 keys).2 fun _ => trivial
  simp only [e]
  refine le_trans (step c₀ c _ _ ?_) small
  rintro h ⟨_ | ⟨pp, keys, session⟩, Q⟩ m
  · exact fun E => le_self_add
  obtain ⟨short, has, anew⟩ := gave c _ bound _ m
  refine (each pp _ _ k session keys Q (short.trans_eq (by omega)) fun f => ?_).map _ (fun f => RandomizedAlgorithm.run_bind ..) fun f => RandomizedAlgorithm.run_bind ..
  have := anew _ (has_ovr has.consistent f)
  simp only [c, RandomizedAlgorithm.run_bind, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind] at this
  obtain ⟨x, -, z⟩ := (PMF.mem_support_bind_iff ..).1 this
  generalize d : (index x.1).evaluate _ = o at z
  obtain _ | made := o; · cases (PMF.mem_support_pure_iff ..).1 z
  rw [Option.elim_some, RandomizedAlgorithm.run_bind] at z
  obtain ⟨y, -, z⟩ := (PMF.mem_support_bind_iff ..).1 z
  cases (PMF.mem_support_pure_iff ..).1 z; exact d

end Proofs.Core.At
