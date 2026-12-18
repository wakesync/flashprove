-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AheadShift.lean: answers moved off values that a first program finds. After KL/StarKeyed. -/
import KL.StarKeyed
import KL.StarKit
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ahead
open VerifiableInference Ride Counted Prob HashCore HashCore.ZK Star
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {α β : Type}
section
variable (bad : BitString → Digest → Prop)
def hit : ROA α → ROA Prop
  | .done _ => .done False
  | .query x next => .query x fun d => if bad x d then .done True else hit (next d)
  | .sample n next => .sample n fun i => hit (next i)
variable {bad}
theorem hit_le {Z : List Digest} (few : ∀ x d, bad x d → d ∈ Z) : ∀ (a : ROA α) (q : ℕ) (T : Ans), a.QueryBound q → (∀ x, ∀ d ∈ T x, ¬ bad x d) → expect (lrun (hit bad a) T) (fun p => if p then 1 else 0) ≤ q * (Z.length * (1 / 2 ^ 256))
  | .done _, _, _, _, _ => by simp [hit, lrun, expect_pure]
  | .query .., 0, _, b, _ => b.elim
  | .sample _ next, q, T, b, off => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [hit, lrun, expect_bind]
    exact (expect_mono _ fun i => hit_le few (next i) q T (b i) off).trans (expect_const ..).le
  | .query x next, q + 1, T, b, off => by
    simp only [hit, lrun, askL, Nat.cast_succ, add_mul, one_mul]
    cases c : T x with
    | some d => simp only [PMF.pure_bind, if_neg (off x d c)]; exact (hit_le few _ q T (b d) off).trans le_self_add
    | none =>
      simp only [expect_bind, expect_map]
      have rare := union_le (unif Digest) Z (fun z => {z}) (ε := 1 / 2 ^ 256) fun z _ => by simp [eventProbability, Digest]; norm_num
      refine (expect_mono (G := fun d => q * (Z.length * (1 / 2 ^ 256)) + Set.indicator {d | ∃ z ∈ Z, d ∈ ({z} : Set Digest)} 1 d) _ fun d => ?_).trans (by rw [expect_add, expect_const, ← event_eq]; exact add_le_add le_rfl rare)
      split <;> rename_i m
      · simp [lrun, expect_pure, few _ _ m]
      · refine (hit_le few _ q _ (b d) fun y e n => ?_).trans le_self_add
        by_cases u : y = x
        · simp [u] at n; exact u ▸ n ▸ m
        · exact off y e (by rwa [Function.update_of_ne u] at n)
theorem off_hit {h h' : Hash} (same : ∀ x, ¬ bad x (h x) → h' x = h x) (E) : ∀ a : ROA α, eventProbability (a.run h) E ≤ eventProbability (a.run h') E + eventProbability ((hit bad a).run h) {p | p} ∧
    eventProbability (a.run h') E ≤ eventProbability (a.run h) E + eventProbability ((hit bad a).run h) {p | p}
  | .done _ => ⟨le_self_add, le_self_add⟩
  | .query x next => by
    simp only [hit, RandomizedOracleAlgorithm.run]
    split <;> rename_i m
    · constructor <;> exact (event_le_one ..).trans (by simp [RandomizedOracleAlgorithm.run, event_eq, expect_pure])
    · rw [same x m]; exact off_hit same E _
  | .sample _ next => by
    simp only [hit, RandomizedOracleAlgorithm.run, event_bind, ← expect_add]
    exact ⟨expect_mono _ fun i => (off_hit same E _).1, expect_mono _ fun i => (off_hit same E _).2⟩
end
/-- The result, and all answers. -/
def logs : DA α → Entries → DA (α × Entries)
  | .done a, l => .done (a, l)
  | .query x next, l => .query x fun d => logs (next d) ((x, d) :: l)
theorem logs_eq (h : Hash) : ∀ (d : DA α) l, ((logs d l).evaluate h).1 = d.evaluate h ∧ ∀ z, z ∈ ((logs d l).evaluate h).2 ↔ z ∈ l ∨ z.1 ∈ d.inputs h ∧ z.2 = h z.1
  | .done _, _ => ⟨rfl, fun _ => ⟨.inl, (·.elim id (nomatch ·.1))⟩⟩
  | .query x next, l => ⟨(logs_eq h (next (h x)) ((x, h x) :: l)).1, fun z => ((logs_eq h (next (h x)) ((x, h x) :: l)).2 z).trans (by
    simp only [DeterministicOracleAlgorithm.inputs, List.mem_cons, Prod.ext_iff]
    exact ⟨fun | .inl (.inl e) => .inr ⟨.inl e.1, e.1 ▸ e.2⟩ | .inl (.inr e) => .inl e | .inr e => .inr ⟨.inr e.1, e.2⟩,
      fun | .inl e => .inl (.inr e) | .inr ⟨.inl e, u⟩ => .inl (.inl ⟨e, e ▸ u⟩) | .inr ⟨.inr e, u⟩ => .inr ⟨e, u⟩⟩)⟩
theorem logs_le {k : α × Entries → ROA β} {f c} (le : ∀ z (T : Ans), (∀ x, ∀ d ∈ T x, (x, d) ∈ z.2) → expect (lrun (k z) T) f ≤ c) : ∀ (d : DA α) l (T : Ans), (∀ x, ∀ d ∈ T x, (x, d) ∈ l) →
    expect (lrun ((logs d l).asExperimentStep.bind k) T) f ≤ c
  | .done _, _, T, u => le _ T u
  | .query x next, l, T, u => by
    show expect (lrun (.query x fun d => (logs (next d) ((x, d) :: l)).asExperimentStep.bind k) T) f ≤ c
    simp only [lrun, askL]
    cases e : T x with
    | some d => simp only [PMF.pure_bind]; exact logs_le le _ _ T fun y v m => .tail _ (u y v m)
    | none =>
      simp only [expect_bind, expect_map]
      refine (expect_mono _ fun d => logs_le le _ _ _ fun y v n => ?_).trans (expect_const ..).le
      by_cases s : y = x
      · simp [s] at n; simp [s, n]
      · exact .tail _ (u y v (by rwa [Function.update_of_ne s] at n))
theorem hits_step {Z h} : ∀ (d : DA α), (∃ x ∈ d.inputs h, h x ∈ Z) → (hits Z d.asExperimentStep).run h = PMF.pure True
  | .done _, ⟨_, m, _⟩ => nomatch m
  | .query x next, ⟨y, m, u⟩ => by
    show RandomizedOracleAlgorithm.run h (if h x ∈ Z then _ else _) = _
    split; · rfl
    exact hits_step _ ⟨y, (List.mem_cons.1 m).resolve_left fun e => ‹¬_› (e ▸ u), u⟩
theorem same_inputs {h h' : Hash} : ∀ {d : DA α}, (∀ x ∈ d.inputs h, h' x = h x) → d.evaluate h' = d.evaluate h
  | .done _, _ => rfl
  | .query x next, o => (congrArg (fun d => (next d).evaluate h') (o x (.head _))).trans (same_inputs fun z m => o z (.tail _ m))
/-- **What holds where no answer is in a list, and none at some inputs among the values that a program found at others, holds** but for a query that meets one. -/
theorem shifted {P : BitString → Prop} {Z : List Digest} {pre : DA (List Digest)} {a : ROA α} {b : ROA β} {m n q : ℕ} (u : a.QueryBound q) (v : b.QueryBound q) (w : pre.asExperimentStep.QueryBound m)
    (few : Z.length ≤ n ∧ (∀ h, (pre.evaluate h).length ≤ n) ∧ n ≤ 2 ^ 100) (found : ∀ h, ∀ e ∈ pre.evaluate h, ∃ y ∈ pre.inputs h, ¬ P y ∧ h y = e) {E F}
    (le : ∀ h : Hash, (∀ x, h x ∉ Z) → (∀ x, P x → h x ∉ pre.evaluate h) → eventProbability (a.run h) E ≤ eventProbability (b.run h) F) :
    VerifiableInference.Prob a E ≤ VerifiableInference.Prob b F + (m * m + m * n + 4 * q * n : ℕ) * (1 / 2 ^ 256) := by
  let bad (es : List Digest) x d := d ∈ Z ∨ P x ∧ d ∈ es
  let watch {γ : Type} (c : ROA γ) : ROA Prop := (logs pre []).asExperimentStep.bind fun z => if z.1.length ≤ n ∧ ∀ y ∈ z.2, ¬ bad z.1 y.1 y.2 then hit (bad z.1) c else .done False
  have rare {γ : Type} {c : ROA γ} (s : c.QueryBound q) : VerifiableInference.Prob (watch c) {p | p} ≤ q * (2 * n * (1 / 2 ^ 256)) := by
    rw [prob_eq_lrun, pr_eq_expect]
    refine le_of_eq_of_le (b := expect _ fun p => if p then 1 else 0) (by congr 1) (logs_le (fun z T t => ?_) _ _ _ (by simp))
    split; swap; · simp [lrun, expect_pure]
    rename_i k
    refine (hit_le (Z := Z ++ z.1) (fun _ _ o => List.mem_append.2 (o.imp_right (·.2))) c q T s fun x d e => k.2 _ (t x d e)).trans ?_
    gcongr; rw [List.length_append, two_mul, ← Nat.cast_add]; exact Nat.cast_le.2 (Nat.add_le_add few.1 k.1)
  obtain ⟨g, measurable, small, clash⟩ := clash_rare (a := .done ()) (d := fun _ => pre) w
  have met : VerifiableInference.Prob (hits Z pre.asExperimentStep) {p | p} ≤ m * (n * (1 / 2 ^ 256)) := by
    rw [prob_eq_lrun, pr_eq_expect]
    refine le_trans (by convert hits_le Z _ m (fun _ => none) w (by simp) using 3 <;> rfl) ?_
    gcongr; exact few.1
  let Ev {γ : Type} (c : ROA γ) (h : Hash) := eventProbability ((watch c).run h) {p | p}
  refine (prob_add b F (G := fun h => g h + (eventProbability ((hits Z pre.asExperimentStep).run h) {p | p} + (Ev a h + Ev b h))) fun h => ?_).trans (add_le_add le_rfl ?_)
  · obtain ⟨value, logged⟩ := logs_eq h pre []
    by_cases clean : ∀ y ∈ pre.inputs h, ¬ bad (pre.evaluate h) y (h y); swap
    · refine (event_le_one ..).trans (le_add_left ?_)
      obtain ⟨y, o⟩ := not_forall.1 clean; obtain ⟨s, o | ⟨p, o⟩⟩ := by simpa only [Classical.not_imp, not_not] using o
      · refine le_add_left (le_add_right ?_); rw [hits_step _ ⟨y, s, o⟩, event_eq, expect_pure]; simp
      obtain ⟨x, t, np, e⟩ := found h _ o
      refine le_add_right (le_trans ?_ (clash h))
      erw [event_eq, expect_pure, Set.indicator_of_mem (by exact ⟨x, t, y, s, fun c => np (c ▸ p), e⟩)]; rfl
    obtain ⟨d, off⟩ : ∃ d, d ∉ Z ++ pre.evaluate h := by
      by_contra! all
      have := (Finset.card_le_card (fun d _ => List.mem_toFinset.2 (all d) : Finset.univ ⊆ _)).trans (List.toFinset_card_le _)
      have k := few.2.1 h
      simp [Digest] at this; omega
    let h' : Hash := fun x => if bad (pre.evaluate h) x (h x) then d else h x
    have same x (o : ¬ bad (pre.evaluate h) x (h x)) : h' x = h x := if_neg o
    have kept : pre.evaluate h' = pre.evaluate h := same_inputs fun x o => same x (clean x o)
    have ev {γ : Type} (c : ROA γ) : Ev c h = eventProbability ((hit (bad (pre.evaluate h)) c).run h) {p | p} := by
      simp only [Ev, watch, Ride.run_bind, Ride.run_step, PMF.pure_bind, value]
      rw [if_pos ⟨few.2.1 h, fun y o => by obtain ⟨s, e⟩ := ((logged y).1 o).resolve_left nofun; rw [e]; exact clean _ s⟩]
    have good := le h' (fun x => by simp only [h']; split; exacts [fun o => off (List.mem_append_left _ o), fun o => ‹¬ bad _ _ _› (Or.inl o)])
      fun x p => by rw [kept]; simp only [h']; split; exacts [fun o => off (List.mem_append_right _ o), fun o => ‹¬ bad _ _ _› (Or.inr ⟨p, o⟩)]
    rw [ev, ev]
    refine (off_hit same E a).1.trans ((add_le_add (good.trans (off_hit same F b).2) le_rfl).trans ?_)
    rw [add_assoc]; exact add_le_add le_rfl (le_add_left (le_add_left (add_comm ..).le))
  · rw [MeasureTheory.lintegral_add_left measurable, MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run ..), MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run ..)]
    exact (add_le_add small (add_le_add met (add_le_add (rare u) (rare v)))).trans_eq (by push_cast; ring)
end FlashProve.Compiler.Ahead
