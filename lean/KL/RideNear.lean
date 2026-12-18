-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideNear.lean: a run whose start has marked steps is near the run that asks them at hidden inputs; extensions that remember; batches before the start is shown. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.RidePlays
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Prob HashCore HashCore.ZK MeasureTheory
variable {α β V : Type}
/-- Each of the first n strings is met with chance 2^-256, whatever the others are. -/
def Fresh (G : PMF (ℕ → Bytes)) (n : ℕ) : Prop := ∀ m < n, ∀ E : Set (ℕ → Bytes),
  (∀ (d : ℕ → Bytes) (s s' : Bytes), s.length = 32 → s'.length = 32 → Function.update d m s ∈ E → Function.update d m s' ∈ E → s = s') → eventProbability G E ≤ 1 / 2 ^ 256
theorem hit_le' {G} (ms : List (Mark × Digest)) (fresh : Fresh G ms.length) (x : BitString) : eventProbability G {g | x ∈ hiddenSet g ms} ≤ ms.length * (1 / 2 ^ 256) := by
  refine le_trans (event_mono _ fun g _ ⟨e, me, q⟩ => ?_) ((union_le _ ms.zipIdx (fun z => {g | z.1.1.hidden (g z.2) = x}) (ε := 1 / 2 ^ 256) fun z m => ?_).trans_eq (by simp))
  · obtain ⟨z, u, rfl⟩ := mem_entries me
    exact ⟨z, u, q⟩
  · exact fresh z.2 (by simpa using (List.mem_zipIdx m).2.1) _ fun d s s' _ _ a b => hidden_inj z.1.1 (by simpa using a.trans b.symm)
theorem unclean_le' {G} (r : Out α) (fresh : Fresh G r.2.1.length) : eventProbability G {g | ¬ Clean (hiddenAt g) 0 r} ≤ (r.2.1.length * (r.2.2.length + r.2.1.length) : ℕ) * (1 / 2 ^ 256) := by
  have a := union_le G r.2.2 (fun x => {g | x ∈ hiddenSet g r.2.1}) fun x _ => hit_le' r.2.1 fresh x
  have b := union_le G (r.2.1.zipIdx ×ˢ r.2.1.zipIdx) (fun z => {g | z.1.2 ≠ z.2.2 ∧ z.1.1.1.hidden (g z.1.2) = z.2.1.1.hidden (g z.2.2)}) (ε := 1 / 2 ^ 256)
    fun z m => fresh z.1.2 (by simpa using (List.mem_zipIdx (List.mem_product.1 m).1).2.1) _ fun d s s' _ _ a b => hidden_inj z.1.1.1 (by
      have ne := a.1.symm
      have a := a.2; have b := b.2
      simp only [Function.update_self, Function.update_of_ne ne] at a b
      exact a.trans b.symm)
  refine le_trans (event_mono _ fun g _ bad => ?_) ((MeasureTheory.measure_union_le _ _).trans ((add_le_add a b).trans_eq ?_))
  · by_contra c
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and] at c
    refine bad ⟨?_, fun e me m => c.1 _ m ⟨e, me, rfl⟩⟩
    rw [entries_eq, List.map_map]
    refine List.Nodup.map_on (fun z u z' u' q => ?_) (List.Nodup.of_map (·.2) (by simp [List.nodup_range']))
    by_contra ne
    refine c.2 (z, z') (List.mem_product.2 ⟨u, u'⟩) (fun q => ne ?_) q
    have := (List.mem_zipIdx u).2.2; have := (List.mem_zipIdx u').2.2
    ext1 <;> simp_all
  · simp only [List.length_product, List.length_zipIdx]
    push_cast
    ring
abbrev realInput : ℕ → Mark → BitString := fun _ mark => mark.real
def redirects (ghosts : ℕ → Bytes) (marks : List Mark) (i : ℕ) : List Redirect := (marks.zipIdx i).map fun (mark, j) => (mark.real, mark.hidden (ghosts j))
variable (kept : α → Prop)
def ifKept (a : ROA β) (out : α) (_ : List Mark) : ROA (Option β) := if kept out then a.bind fun b => .done (some b) else .done none
def body (input : ℕ → Mark → BitString) (a : ROA β) (r : Out α) : ROA (Option (Option β)) :=
  if Clean input 0 r then ((ifKept kept a r.1 (r.2.1.map (·.1))).withValues (table input r)).bind fun b => .done (some b) else .done none
variable {kept}
theorem body_kept {input} {a : ROA β} {r : Out α} (c : Clean input 0 r) (k : kept r.1) (h : Hash) (E : Set (Option (Option β))) :
    eventProbability ((body kept input a r).run h) E = eventProbability (a.run (hashWithValues (table input r) h)) {v | some (some v) ∈ E} := by
  rw [body, if_pos c, run_map, run_withValues, ifKept, if_pos k, run_map, event_map', event_map']; rfl
theorem body_dropped {input} {a : ROA β} {r : Out α} (c : Clean input 0 r) (k : ¬ kept r.1) (h : Hash) : (body kept input a r).run h = PMF.pure (some none) := by
  rw [body, if_pos c, run_map, run_withValues, ifKept, if_neg k]; exact PMF.pure_map _ _
variable (kept) in
/-- What holds at every hash function. -/
structure Steps (p : Marked α) (G : PMF (ℕ → Bytes)) (Foreign : BitString → Prop) (real : ROA V) (wide : (ℕ → Bytes) → ROA V) (short : (ℕ → Bytes) → DeterministicOracleAlgorithm Prop) (n asks c : ℕ) where
  rest : α → ROA V
  Extra : Type
  rest' : Extra → α → List Redirect → ROA V
  fresh : Fresh G n
  real : ∀ h, let o := ((p.asking realInput 0).evaluate h).1; kept o → real.run h = (rest o).run h
  wide : ∀ h, ∀ g ∈ G.support, let o := (p.asking (hiddenAt g) 0).evaluate h; (kept o.1 → ∃ e, (wide g).run h = (rest' e o.1 (redirects g o.2 0)).run h) ∧ (¬ kept o.1 → (short g).evaluate h)
  marks : ∀ h labels, let o := (p.given labels 0).evaluate h; o.2.length = n ∧ (o.2.map (·.real)).Nodup ∧ ∀ mark ∈ o.2, Foreign mark.real ∧ mark.real ∉ (p.given labels 0).inputs h
  few : ∀ labels, (p.given labels 0).asExperimentStep.QueryBound asks
  sim : ∀ hR hV S o g (l : List Redirect), (∀ y ∉ S, hV ((l.lookup y).getD y) = hR y) → (∀ y ∉ S, ¬ Foreign y → hV y = hR y) → Sim hR hV S (rest o) (rest' g o l) Eq
  cost : ∀ h o, cost h (fun _ => 1) (rest o) ≤ c
variable {p : Marked α} {G Foreign} {real : ROA V} {wide short} {n asks c : ℕ} (steps : Steps kept p G Foreign real wide short n asks c)
include steps
theorem together {h : Hash} {r : Out α} (mem : r ∈ (p.drawn.run h).support) (foreign : ∀ e ∈ entries realInput 0 r.2.1, Foreign e.1) (cleanX : Clean realInput 0 r) (k : kept r.1)
    {g} (long : g ∈ G.support) (clean : Clean (hiddenAt g) 0 r) (E : Set V) :
    eventProbability ((steps.rest r.1).run (hashWithValues (table realInput r) h)) E ≤ eventProbability ((wide g).run (hashWithValues (table (hiddenAt g) r) h)) E +
      cost (hashWithValues (table realInput r) h) ((hiddenSet g r.2.1).indicator 1) (steps.rest r.1) := by
  have w := (steps.wide (hashWithValues (table (hiddenAt g) r) h) g long).1
  rw [clean_asking _ mem clean] at w
  obtain ⟨more, w⟩ := w k
  have sim := steps.sim (hashWithValues (table realInput r) h) (hashWithValues (table (hiddenAt g) r) h) (hiddenSet g r.2.1) r.1 more (redirects g (r.2.1.map (·.1)) 0) (fun y off => ?_) (fun y off no => ?_)
    (E.indicator 1) (E.indicator 1) (fun _ => 0) (fun x => by by_cases c : x ∈ E <;> simp [c]) fun x y e => by simp [e]
  · rw [expect_zero, add_zero, ← event_eq, ← event_eq] at sim
    rwa [w]
  · have e : redirects g (r.2.1.map (·.1)) 0 = r.2.1.zipIdx.map fun z => (z.1.1.real, z.1.1.hidden (g z.2)) := by
      rw [redirects, List.zipIdx_map, List.map_map]; rfl
    rw [e]
    by_cases c : ∃ z ∈ r.2.1.zipIdx, z.1.1.real = y
    · obtain ⟨z, m, rfl⟩ := c
      have nd := cleanX.1
      rw [entries_eq, List.map_map] at nd
      have look := lookup_of_nodup (r.2.1.zipIdx.map fun z => (z.1.1.real, z.1.1.hidden (g z.2))) (by rw [List.map_map]; exact nd) _ (List.mem_map_of_mem m)
      rw [look, Option.getD_some]
      exact (values_at _ clean h (_, z.1.2) (by rw [entries_eq]; exact List.mem_map_of_mem m)).trans
        (values_at _ cleanX h (_, z.1.2) (by rw [entries_eq]; exact List.mem_map_of_mem m)).symm
    · rw [lookup_off fun e me q => by obtain ⟨z, m, rfl⟩ := List.mem_map.1 me; exact c ⟨z, m, q⟩, Option.getD_none,
        values_off _ fun e me q => off ⟨e, me, q⟩, values_off _ fun e me q => by obtain ⟨z, m, rfl⟩ := mem_entries me; exact c ⟨z, m, q⟩]
  · rw [values_off _ fun e me q => off ⟨e, me, q⟩, values_off _ fun e me q => no (by rw [← q]; exact foreign e me)]
theorem at_run (E : Set V) {h : Hash} {r : Out α} (mem : r ∈ (p.drawn.run h).support) :
    eventProbability ((body kept realInput real r).run h) {o | ∃ b ∈ {b | ∃ v ∈ Eᶜ, b = some v}, o = some b}ᶜ ≤
      (expect G fun g => eventProbability ((body kept (hiddenAt g) (wide g) r).run h) ({o | ∃ b ∈ {b | ∃ v ∈ E, b = some v}, o = some b} ∪ {o | ∃ b ∈ {b | b = none}, o = some b})) +
      (n * (asks + n + c) : ℕ) * (1 / 2 ^ 256) := by
  obtain ⟨labels, agrees⟩ := exists_agrees r.2.1 0
  obtain ⟨e1, e2⟩ := drawn_given _ 0 r mem agrees
  have marks := steps.marks h labels
  have asked := inputs_le h _ _ (steps.few labels)
  simp only [e1, e2, List.length_map] at marks asked
  obtain ⟨count, nd, off⟩ := marks
  have real' : ∀ e ∈ entries realInput 0 r.2.1, ∃ m ∈ r.2.1.map (·.1), e.1 = m.real := fun e me => by
    obtain ⟨z, m, rfl⟩ := mem_entries me
    exact ⟨z.1.1, List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx m), rfl⟩
  have cleanX : Clean realInput 0 r := by
    refine ⟨?_, fun e me => by obtain ⟨m, u, q⟩ := real' e me; exact q ▸ (off m u).2⟩
    have : (entries realInput 0 r.2.1).map (·.1) = (r.2.1.map (·.1)).map (·.real) := by
      rw [entries_eq, List.map_map, List.map_map]
      conv_rhs => rw [← List.zipIdx_map_fst 0 r.2.1, List.map_map]
      rfl
    rwa [this]
  have unclean := unclean_le' r (count ▸ steps.fresh)
  rw [count, event_eq] at unclean
  have hit := cost_mean (hashWithValues (table realInput r) h) G (fun g => (hiddenSet g r.2.1).indicator 1) (ε := (n : ℕ) * (1 / 2 ^ 256))
    (fun x => by have := hit_le' r.2.1 (count ▸ steps.fresh) x; rw [count, event_eq] at this; exact this) (steps.rest r.1)
  refine le_trans (le_of_eq (expect_const G _).symm) (le_trans (expect_mono_support (G := fun g => _ + (Set.indicator {g | ¬ Clean (hiddenAt g) 0 r} 1 g +
    cost (hashWithValues (table realInput r) h) ((hiddenSet g r.2.1).indicator 1) (steps.rest r.1))) _ fun g m => ?_) ((expect_add _ _ _).trans_le (add_le_add le_rfl ?_)))
  · by_cases clean : Clean (hiddenAt g) 0 r
    · by_cases k : kept r.1
      · have t := together steps mem (fun e me => by obtain ⟨m, u, q⟩ := real' e me; exact q ▸ (off m u).1) cleanX k m clean E
        have re := steps.real (hashWithValues (table realInput r) h)
        rw [clean_asking _ mem cleanX] at re
        rw [body_kept cleanX k, body_kept clean k, re k]
        refine le_trans (le_of_eq (congrArg _ (by ext; simp))) (t.trans (add_le_add (le_of_eq (congrArg _ (by ext; simp))) le_add_self))
      · rw [body_dropped clean k]
        exact (event_le_one _ _).trans (le_trans (by simp [event_eq, expect_pure]) le_self_add)
    · exact (event_le_one _ _).trans (le_trans (by rw [Set.indicator_of_mem (by exact clean)]; exact le_self_add) le_add_self)
  · rw [expect_add]
    refine (add_le_add unclean (hit.trans (mul_le_mul' le_rfl (steps.cost _ _)))).trans ?_
    rw [mul_right_comm, ← add_mul]
    exact mul_le_mul' (by exact_mod_cast (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))) le_rfl
/-- **At fixed draws** the real run lies under the wide one, but for a dropped attempt and a hidden string that is met. -/
theorem at_draw {draw : ROA (ℕ → Bytes)} (quiet : draw.QueryBound 0) (law : lawOf draw = G) (E : Set V) :
    VerifiableInference.Prob real E ≤ ((expect G fun g => VerifiableInference.Prob (wide g) E) + expect G fun g => VerifiableInference.Prob (short g).asExperimentStep {x | x}) +
      (n * (asks + n + c) : ℕ) * (1 / 2 ^ 256) := by
  have : IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  subst law
  have a : VerifiableInference.Prob (p.drawn.bind (body kept realInput real)) {o | ∃ b ∈ {b | ∃ v ∈ Eᶜ, b = some v}, o = some b} ≤ VerifiableInference.Prob real Eᶜ := by
    refine (marks_prob realInput p (ifKept kept real) _).trans (prob_mono fun h => ?_)
    rw [run_bind, run_step, PMF.pure_bind, ifKept]
    split
    · rw [run_map, event_map']; exact le_of_eq (congrArg _ (by ext; simp))
    · simp [RandomizedOracleAlgorithm.run, event_eq, expect_pure]
  have b : VerifiableInference.Prob real E ≤ VerifiableInference.Prob (p.drawn.bind (body kept realInput real)) {o | ∃ b ∈ {b | ∃ v ∈ Eᶜ, b = some v}, o = some b}ᶜ := by
    refine (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (FlashProve.Proof.prob_le_one real Eᶜ))).1 ?_
    rw [prob_compl, ← prob_compl (p.drawn.bind (body kept realInput real)) {o | ∃ b ∈ {b | ∃ v ∈ Eᶜ, b = some v}, o = some b}, add_comm]
    exact add_le_add le_rfl a
  have c' (g) (long : g ∈ (lawOf draw).support) : VerifiableInference.Prob (p.drawn.bind (body kept (hiddenAt g) (wide g)))
      ({o | ∃ b ∈ {b | ∃ v ∈ E, b = some v}, o = some b} ∪ {o | ∃ b ∈ {b | b = none}, o = some b}) ≤
      VerifiableInference.Prob (wide g) E + VerifiableInference.Prob (short g).asExperimentStep {x | x} := by
    refine (prob_union _ _ _).trans (add_le_add ((marks_prob (hiddenAt g) p (ifKept kept (wide g)) _).trans (prob_mono fun h => ?_)) ((marks_prob (hiddenAt g) p (ifKept kept (wide g)) _).trans (prob_mono fun h => ?_)))
    · rw [run_bind, run_step, PMF.pure_bind, ifKept]
      split
      · rw [run_map, event_map']; exact le_of_eq (congrArg _ (by ext; simp))
      · simp [RandomizedOracleAlgorithm.run, event_eq, expect_pure]
    · rw [run_bind, run_step, PMF.pure_bind, ifKept]
      split
      · rw [run_map, event_map']; exact le_trans (le_of_eq (by simp [eventProbability, Set.preimage])) zero_le
      · next k =>
        have := (steps.wide h g long).2 k
        rw [run_step, event_eq (PMF.pure _) {x | x}, expect_pure, Set.indicator_of_mem (by exact this)]
        exact event_le_one _ _
  refine b.trans ((prob_add (draw.bind fun g => p.drawn.bind (body kept (hiddenAt g) (wide g)))
    ({o | ∃ b ∈ {b | ∃ v ∈ E, b = some v}, o = some b} ∪ {o | ∃ b ∈ {b | b = none}, o = some b}) (G := fun _ => (n * (asks + n + c) : ℕ) * (1 / 2 ^ 256)) fun h => ?_).trans (add_le_add ?_ ?_))
  · rw [run_bind, run_bind, event_bind, event_bind, run_quiet h (fun _ _ => false) _ quiet]
    simp only [run_bind, event_bind]
    refine (expect_mono_support _ fun r m => at_run steps E m).trans ?_
    rw [expect_add, expect_const, expect_swap]
    rfl
  · rw [prob_quiet quiet, ← expect_add]
    exact expect_mono_support _ c'
  · rw [lintegral_const, measure_univ, mul_one]
end FlashProve.Compiler.Ride
namespace VerifiableInference
variable {I J : Interface} {AtBatch AtPart : Type}
theorem answeredBy_map' {State α β : Type} (answer : State → BitString → PMF (Digest × State)) (f : α → β) : ∀ (x : RandomizedOracleAlgorithm α) (σ : State),
    (x.bind fun a => .done (f a)).answeredBy answer σ = (x.answeredBy answer σ).map fun s => (f s.1, s.2)
  | .done _, _ => Eq.symm (PMF.pure_map _ _)
  | .query _ next, _ => (congrArg _ (funext fun s : Digest × State => answeredBy_map' answer f (next s.1) s.2)).trans (PMF.map_bind _ _ _).symm
  | .sample _ next, σ => (congrArg _ (funext fun s => answeredBy_map' answer f (next s) σ)).trans (PMF.map_bind _ _ _).symm
theorem qb_done {α β : Type} {x : RandomizedOracleAlgorithm α} {n} (q : x.QueryBound n) (f : α → β) : (x.bind fun a => .done (f a)).QueryBound n :=
  ManyProofsKit.qb_bind (n := 0) q fun _ => trivial
theorem remembering_asks {extension : Extension I J} {b} (few : extension.AsksAtMost b) : extension.remembering.AsksAtMost b where
  start _ _ := qb_done (few.start _ _) _
  query := fun (log, state) x => by
    show RandomizedOracleAlgorithm.QueryBound ((List.lookup x log).elim _ _) 1
    cases List.lookup x log
    exacts [qb_done (few.query _ _) _, trivial]
  batch _ _ := qb_done (few.batch _ _) _
  part _ _ _ _ := qb_done (few.part _ _ _ _) _
theorem remembering_consistent (simulator : ServiceSimulator I AtBatch AtPart) (extension : Extension I J) (leak) (limits : Limits J.Mode) :
    (simulator.extend extension.remembering).AnswersConsistently leak limits := by
  intro run
  let W := (simulator.extend extension.remembering).world leak run.batchCount
  have logged {α : Type} {x : RandomizedOracleAlgorithm α} {β : Type} {f : α → β} {σ s} (m : s ∈ ((x.bind fun a => .done (f a)).answeredBy simulator.query σ).support) : ∃ a, s.1 = f a := by
    rw [answeredBy_map'] at m
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
    exact ⟨_, rfl⟩
  have steps (A : Adversary J) : ∀ n (u : ServiceView J) (σ : W.State), (∀ e ∈ u.queryLog, σ.1.1.1.lookup e.1 = some e.2) →
      ∀ v ∈ (W.steps run.scheduler A n u σ).support, v.queryLog.Consistent := by
    have stop {u v : ServiceView J} {log : QueryLog} (j : ∀ e ∈ u.queryLog, log.lookup e.1 = some e.2) (hv : v ∈ (PMF.pure u).support) : v.queryLog.Consistent :=
      (PMF.mem_support_pure_iff _ _).1 hv ▸ fun _ _ _ a b => Option.some.inj ((j _ a).symm.trans (j _ b))
    induction A with
    | stop => exact fun _ _ _ j _ hv => stop j hv
    | sample d next ih => exact fun n u σ j v hv => have ⟨_, _, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv; ih _ _ _ _ (by exact j) v k
    | query x next ih =>
      intro n u σ j v hv
      obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      obtain ⟨s', m1, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
      obtain ⟨t, m2, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m1
      replace m2 : t ∈ (RandomizedOracleAlgorithm.answeredBy _ ((List.lookup x σ.1.1.1).elim _ _) _).support := m2
      refine ih _ _ _ _ (fun e mem => ?_) v k
      cases c : List.lookup x σ.1.1.1 with
      | some d =>
        rw [c] at m2
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 m2
        exact (List.mem_append.1 mem).elim (j e) fun one => List.mem_singleton.1 one ▸ c
      | none =>
        rw [c] at m2
        obtain ⟨a, ea⟩ := logged m2
        show List.lookup e.1 t.1.2.1 = _
        rcases List.mem_append.1 mem with old | new
        · have ne : (e.1 == x) = false := by
            rw [beq_eq_false_iff_ne]; rintro rfl; exact nomatch (j e old).symm.trans c
          rw [ea, List.lookup_cons, ne]; exact j e old
        · rw [List.mem_singleton.1 new]
          show List.lookup x t.1.2.1 = some t.1.1
          rw [ea]; simp
    | askPart i a next ih =>
      intro n u σ j v hv
      obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
      refine ih _ _ _ _ ?_ v k
      refine fun e mem => Eq.trans (congrArg (List.lookup e.1) ?_) (j e mem)
      simp only [W, ServiceSimulator.world] at m
      split at m
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 m; rfl
      · obtain ⟨s', m1, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 m
        obtain ⟨_, -, m2⟩ := (PMF.mem_support_bind_iff _ _ _).1 m1
        obtain ⟨t, m3, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 m2
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
        obtain ⟨_, ea⟩ := logged m3
        exact congrArg (·.2.1) ea
    | nextBatch next ih =>
      intro n u σ j v hv
      cases n with
      | zero => exact stop j hv
      | succ n =>
        rw [World.steps] at hv
        cases c : run.scheduler u with
        | none => rw [c] at hv; exact stop j hv
        | some b =>
          rw [c] at hv
          obtain ⟨s, m, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
          refine ih _ _ _ _ ?_ v k
          refine fun e mem => Eq.trans (congrArg (List.lookup e.1) ?_) (j e mem)
          obtain ⟨_, -, m1⟩ := (PMF.mem_support_bind_iff _ _ _).1 m
          obtain ⟨s', m2, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 m1
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
          obtain ⟨_, -, m3⟩ := (PMF.mem_support_bind_iff _ _ _).1 m2
          obtain ⟨t, m4, e⟩ := (PMF.mem_support_bind_iff _ _ _).1 m3
          obtain rfl := (PMF.mem_support_pure_iff _ _).1 e
          obtain ⟨_, ea⟩ := logged m4
          exact congrArg (·.2.2.1) ea
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun v hv no => no ?_)
  obtain ⟨s, -, k⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  exact steps _ _ { commitment := s.1, published := s.2.1 } _ (fun _ mem => absurd mem List.not_mem_nil) v k
open FlashProve.Posting Extending
theorem extended {service : Service I} {X : ServiceSimulator I AtBatch AtPart} {leak error} (e : Extension I J) {bound each : ℕ} (few : e.AsksAtMost bound) (fewer : ∀ state batch ask below, (e.part state batch ask below).QueryBound each)
    (limits : Limits I.Mode) (hides : service.world.SimulatedBy X leak { limits with queries := limits.queries + (1 + limits.batches) * bound + limits.parts * each } error) :
    (service.world.extend e).SimulatedBy (X.extend e) (fun batch => leak ⟨e.mode batch.mode, batch.members⟩) (limits.on e.mode) error := by
  intro run
  have near := hides (below few fewer run)
  rw [Run.ideal, ideal X leak run.batchCount run.adversary run.bounded, real]
  simp only [Run.ideal, statisticalDistance, Prob, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back (root e run.scheduler run.adversary run.batchCount) ⁻¹' event) le_rfl).trans near
/-- Steps in turn, each on the state that the last left. -/
def inTurn {m : Type → Type} [Monad m] {M F σ : Type} (step : σ → M → m (F × σ)) : List M → σ → m (List F × σ)
  | [], s => pure ([], s)
  | a :: l, s => step s a >>= fun x => inTurn step l x.2 >>= fun y => pure (x.1 :: y.1, y.2)
abbrev Interface.ahead (I : Interface) : Interface := { I with Published := I.Published × List I.BatchFile }
variable (l : List I.Mode)
/-- The start also shows empty batches of these modes. -/
def Service.ahead (s : Service I) : Service I.ahead :=
  { s with
    start := s.start >>= fun x => inTurn (fun σ a => s.batch σ a [] >>= fun y => pure (y.1, y.2.2)) l x.2.2 >>= fun y => pure (x.1, (x.2.1, y.1), y.2)
    part := fun σ i => s.part σ (i + l.length) }
def ServiceSimulator.ahead (X : ServiceSimulator I AtBatch AtPart) (now : AtBatch) : ServiceSimulator I.ahead AtBatch AtPart :=
  { X with
    start := fun count => X.start (count + l.length) >>= fun x => inTurn (fun σ a => X.batch σ a [] now >>= fun y => pure (y.1, y.2.2)) l x.2.2 >>= fun y => pure (x.1, (x.2.1, y.1), y.2)
    part := fun σ i => X.part σ (i + l.length) }
namespace Ahead
variable (sched : ServiceView I.ahead → Option (Batch I.Mode))
def build : Adversary I.ahead → ℕ → ServiceView I.ahead → Tree I (ServiceView I.ahead)
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, n, v => .query x fun d => build (next d) n { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, n, v => .sample b fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, n + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v b fun shown => build (next shown) n { v with batches := v.batches ++ [shown] }
  | .askPart i a next, n, v => .askPart (i + l.length) a fun p => build (next p) n { v with parts := v.parts ++ [(i, a, p)] }
def first {Out : Type} (none : Out) : List I.Mode → (List I.BatchFile → Tree I Out) → Tree I Out
  | [], k => k []
  | a :: l, k => .nextBatch none ⟨a, []⟩ fun shown => first none l fun files => k (shown.2.1 :: files)
variable {l sched}
theorem bounded : ∀ (A : Adversary I.ahead) n v q p s, A.Bounded q p s → (build l sched A n v).erase.Bounded q p (s + l.length)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [build]; trivial
  | .query _ next, n, _, _, _, _, h => ⟨h.1, fun d => bounded (next d) n _ _ _ _ (h.2 d)⟩
  | .sample _ next, n, _, _, _, _, h => fun d => bounded (next d) n _ _ _ _ (h d)
  | .askPart _ _ next, n, _, _, _, _, h => ⟨h.1, Nat.add_lt_add_right h.2.1 _, fun d => bounded (next d) n _ _ _ _ (h.2.2 d)⟩
  | .nextBatch next, n + 1, v, _, _, s, h => by
    rw [build]
    cases sched v with
    | none => trivial
    | some b => exact fun d => Nat.add_right_comm s 1 _ ▸ bounded (next d) n _ _ _ _ (h d)
theorem batches {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, P b) : ∀ (A : Adversary I.ahead) n v, (build l sched A n v).Batches P
  | .stop, _, _ | .nextBatch _, 0, _ => by simp only [build]; trivial
  | .query _ next, n, _ | .sample _ next, n, _ | .askPart _ _ next, n, _ => fun d => batches fits (next d) n _
  | .nextBatch next, n + 1, v => by
    rw [build]
    cases c : sched v with
    | none => trivial
    | some b => exact ⟨fits v b c, fun d => batches fits (next d) n _⟩
theorem first_out {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) {Out : Type} (none : Out) (n : ℕ) : ∀ (l : List I.Mode) (k : List I.BatchFile → Tree I Out) σ,
    (first none l k).out W (n + l.length) σ = inTurn (fun σ a => W.batch σ ⟨a, []⟩ >>= fun y => pure (y.1.2.1, y.2)) l σ >>= fun y => (k y.1).out W n y.2
  | [], k, σ => by simp [first, inTurn]
  | a :: l, k, σ => by simp only [first, inTurn, List.length_cons, ← Nat.add_assoc, Tree.out, first_out W none n l, bind_assoc, pure_bind]
theorem build_out {m : Type → Type} [Monad m] [LawfulMonad m] (W : World m I) (W' : World m I.ahead) (f : W'.State → W.State) (draw : W'.draw = W.draw)
    (query : ∀ σ x, W.query (f σ) x = Prod.map id f <$> W'.query σ x) (batch : ∀ σ x, W.batch (f σ) x = Prod.map id f <$> W'.batch σ x)
    (part : ∀ σ i x, W.part (f σ) (i + l.length) x = Prod.map id f <$> W'.part σ i x) : ∀ (A : Adversary I.ahead) n v σ, (build l sched A n v).out W n (f σ) = W'.steps sched A n v σ
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => by simp only [build]; rfl
  | .query _ next, n, _, _ => by simp only [build, Tree.out, World.steps, query, bind_map_left]; exact bind_congr fun y => build_out W W' f draw query batch part (next _) n _ _
  | .sample _ next, n, _, _ => by simp only [build, Tree.out, World.steps, draw]; exact bind_congr fun y => build_out W W' f draw query batch part (next _) n _ _
  | .askPart _ _ next, n, _, _ => by simp only [build, Tree.out, World.steps, part, bind_map_left]; exact bind_congr fun y => build_out W W' f draw query batch part (next _) n _ _
  | .nextBatch next, n + 1, v, _ => by
    rw [build, World.steps]
    cases sched v with
    | none => rfl
    | some b => simp only [Option.elim, Tree.out, batch, bind_map_left]; exact bind_congr fun y => build_out W W' f draw query batch part (next _) n _ _
end Ahead
theorem ahead_hides {s : Service I} {X : ServiceSimulator I AtBatch AtPart} {leak error now later} (limits : Limits I.Mode) (told : ∀ a ∈ l, limits.admits a [] ∧ leak ⟨a, []⟩ = PMF.pure (now, later))
    (hides : s.world.SimulatedBy X leak { limits with batches := limits.batches + l.length } error) : (s.ahead l).world.SimulatedBy (X.ahead l now) leak limits error := by
  intro run
  let root c p := Ahead.first ⟨c, (p, []), [], [], [], []⟩ l fun files => Ahead.build l run.scheduler (run.adversary c (p, files)) run.batchCount ⟨c, (p, files), [], [], [], []⟩
  have facts {Out : Type} (none : Out) : ∀ (l : List I.Mode) (k : List I.BatchFile → Tree I Out) s, (∀ a ∈ l, limits.admits a []) →
      (∀ f, (k f).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (k f).erase.Bounded limits.queries limits.parts (s + l.length)) →
      (Ahead.first none l k).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (Ahead.first none l k).erase.Bounded limits.queries limits.parts s := fun l => by
    induction l with
    | nil => exact fun k s _ h => h []
    | cons a l ih =>
      intro k s ok h
      have := fun x : Shown I => ih (fun f => k (x.2.1 :: f)) (s + 1) (fun b m => ok b (.tail _ m)) fun f => ⟨(h _).1, Nat.add_right_comm s 1 _ ▸ (h _).2⟩
      exact ⟨⟨ok a (.head _), fun x => (this x).1⟩, fun x => (this x).2⟩
  have ok c p := facts (⟨c, (p, []), [], [], [], []⟩ : ServiceView I.ahead) l _ 0 (fun a m => (told a m).1) fun f =>
    ⟨Ahead.batches (l := l) run.fits (run.adversary c (p, f)) run.batchCount ⟨c, (p, f), [], [], [], []⟩, Ahead.bounded _ _ _ _ _ _ (run.bounded c (p, f))⟩
  have near := hides ⟨scheduler root, fun c p => (root c p).erase, run.batchCount + l.length, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, Nat.add_le_add_right run.few _⟩
  have real : (s.ahead l).world.experiment run.scheduler run.adversary run.batchCount = back root <$> s.world.experiment (scheduler root) (fun c p => (root c p).erase) (run.batchCount + l.length) := by
    have := Ahead.build_out (l := l) (sched := run.scheduler) s.world (s.ahead l).world id rfl (fun _ _ => rfl) (fun _ _ => (id_map _).symm) fun _ _ _ => (id_map _).symm
    rw [experiment_back]
    simp only [root, Ahead.first_out, World.experiment, ← this]
    simp only [Service.world, Service.ahead, bind_assoc, pure_bind]
    rfl
  have turns : ∀ (l' : List I.Mode) σ kept, (∀ a ∈ l', leak ⟨a, []⟩ = PMF.pure (now, later)) →
      inTurn (fun σ a => (X.world leak (run.batchCount + l.length)).batch σ ⟨a, []⟩ >>= fun y => pure (y.1.2.1, y.2)) l' (σ, kept) =
        inTurn (fun σ a => X.batch σ a [] now >>= fun y => pure (y.1, y.2.2)) l' σ >>= fun y => pure (y.1, (y.2, kept ++ List.replicate l'.length later)) := fun l' => by
    induction l' with
    | nil => intro σ kept _; simp [inTurn]; rfl
    | cons a l' ih =>
      intro σ kept h
      have ih σ kept := ih σ kept fun b m => h b (.tail _ m)
      have one : (X.world leak (run.batchCount + l.length)).batch (σ, kept) ⟨a, []⟩ = X.batch σ a [] now >>= fun y => pure ((a, y.1, []), y.2.2, kept ++ [later]) := by
        simp only [ServiceSimulator.world, h a (.head _)]; exact PMF.pure_bind _ _
      simp only [inTurn, one, bind_assoc, pure_bind, List.length_cons, List.replicate_succ]
      refine (bind_assoc (m := PMF) ..).trans (bind_congr (m := PMF) fun x => (pure_bind (m := PMF) ..).trans ?_)
      have := ih x.2.2 (kept ++ [later])
      simp only [List.append_assoc, List.singleton_append] at this
      exact (congrArg (· >>= _) this).trans ((bind_assoc (m := PMF) ..).trans (bind_congr (m := PMF) fun _ => pure_bind (m := PMF) ..))
  have ideal : run.ideal (X.ahead l now) leak = back root <$> (X.world leak (run.batchCount + l.length)).experiment (scheduler root) (fun c p => (root c p).erase) (run.batchCount + l.length) := by
    have := Ahead.build_out (l := l) (sched := run.scheduler) (X.world leak (run.batchCount + l.length)) ((X.ahead l now).world leak run.batchCount) (fun σ => (σ.1, List.replicate l.length later ++ σ.2)) rfl
      (fun σ x => (PMF.map_comp (fun a : Digest × X.State => (a.1, a.2, σ.2)) (X.query σ.1 x) (Prod.map id fun σ => (σ.1, List.replicate l.length later ++ σ.2))).symm) (fun σ x => by simp only [ServiceSimulator.world, map_bind, map_pure, Prod.map, id, List.append_assoc]; rfl) fun σ i x => by
        simp only [ServiceSimulator.world]
        rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel]
        cases σ.2[i]? with
        | none => exact (PMF.pure_map (Prod.map id fun σ : X.State × List AtPart => (σ.1, List.replicate l.length later ++ σ.2)) (none, σ)).symm
        | some y => exact (PMF.map_comp (fun a : Option I.Part × X.State => (a.1, a.2, σ.2)) (X.part σ.1 (i + l.length) x y) (Prod.map id fun σ => (σ.1, List.replicate l.length later ++ σ.2))).symm
    rw [experiment_back]
    simp only [root, Ahead.first_out, Run.ideal, World.experiment, ← this]
    refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.bind_map _ _ _).symm)
    refine (bind_assoc (m := PMF) ..).trans (bind_congr (m := PMF) fun x => ?_)
    refine Eq.trans ?_ (congrArg (· >>= _) (turns l x.2.2 [] fun a m => (told a m).2)).symm
    simp only [bind_assoc, pure_bind, Function.comp_def, List.nil_append, List.append_nil]
    refine (bind_assoc (m := PMF) ..).trans (Eq.trans ?_ (bind_assoc (m := PMF) ..).symm)
    exact bind_congr (m := PMF) fun _ => (pure_bind (m := PMF) ..).trans (Eq.symm (pure_bind (m := PMF) ..))
  rw [ideal, real]
  simp only [Run.ideal, statisticalDistance, Prob, Extending.run_map, eventProbability, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (back root ⁻¹' event) le_rfl).trans near
end VerifiableInference
