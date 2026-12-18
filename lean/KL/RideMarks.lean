-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideMarks.lean: programs with marked steps, and two runs that go together. Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part. -/
import KL.IndexValid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
def DeterministicOracleAlgorithm.inputs {α : Type} (hash : Hash) : DeterministicOracleAlgorithm α → List BitString
  | .done _ => []
  | .query input next => input :: inputs hash (next (hash input))
end VerifiableInference
namespace FlashProve.Compiler
open VerifiableInference
/-- The input that chain hashes. -/
def chainInput (state : Bytes) (label : String) (data : Bytes) : BitString :=
  let label := label.toList.map fun letter => letter.toNat.toUInt8
  hashInput 2 (state ++ littleEndian 4 label.length ++ label ++ data)
/-- An input of a real file, and the input that gave its answer in the wider proof. -/
abbrev Redirect : Type := BitString × BitString
end FlashProve.Compiler
namespace FlashProve.Compiler.Ride
open VerifiableInference Prob HashCore HashCore.ZK
variable {α β γ δ : Type}
theorem run_withValues {values} (h : Hash) : ∀ x : ROA α, (x.withValues values).run h = x.run (hashWithValues values h)
  | .done _ => rfl
  | .query i k => by
    rw [RandomizedOracleAlgorithm.withValues]
    cases e : values i with
    | some a =>
      show ((k a).withValues values).run h = (k (hashWithValues values h i)).run (hashWithValues values h)
      rw [hashWithValues, e]; exact run_withValues h (k a)
    | none =>
      show ((k (h i)).withValues values).run h = (k (hashWithValues values h i)).run (hashWithValues values h)
      rw [hashWithValues, e]; exact run_withValues h (k (h i))
  | .sample _ k => congrArg (PMF.bind _) (funext fun d => run_withValues h (k d))
/-- The input of the real file, and state and pending bytes of the wider proof. -/
structure Mark where
  real : BitString
  (state pending : Bytes)
/-- The input of the wider proof. -/
def Mark.hidden (mark : Mark) (ghost : Bytes) : BitString := chainInput mark.state "m" (mark.pending ++ ghost)
inductive Marked (α : Type) : Type
  | done (result : α)
  | query (input : BitString) (next : Digest → Marked α)
  | mark (m : Mark) (next : Digest → Marked α)
def Marked.bind : Marked α → (α → Marked β) → Marked β
  | .done result, rest => rest result
  | .query input next, rest => .query input fun answer => (next answer).bind rest
  | .mark m next, rest => .mark m fun answer => (next answer).bind rest
def Marked.lift : DeterministicOracleAlgorithm α → Marked α
  | .done result => .done result
  | .query input next => .query input fun answer => Marked.lift (next answer)
instance : Monad Marked where
  pure := .done
  bind := .bind
instance : MonadLift DeterministicOracleAlgorithm Marked := ⟨Marked.lift⟩
/-- Mark number i is asked at an input. -/
def Marked.asking (input : ℕ → Mark → BitString) : Marked α → ℕ → DeterministicOracleAlgorithm (α × List Mark)
  | .done result, _ => .done (result, [])
  | .query at_ next, i => .query at_ fun answer => (next answer).asking input i
  | .mark m next, i => .query (input i m) fun answer => ((next answer).asking input (i + 1)).bind fun rest => .done (rest.1, m :: rest.2)
/-- Mark number i gets a label. -/
def Marked.given (labels : ℕ → Digest) : Marked α → ℕ → DeterministicOracleAlgorithm (α × List Mark)
  | .done result, _ => .done (result, [])
  | .query at_ next, i => .query at_ fun answer => (next answer).given labels i
  | .mark m next, i => ((next (labels i)).given labels (i + 1)).bind fun rest => .done (rest.1, m :: rest.2)
def newState (mark : Mark) : Marked Transcript := .mark mark fun answer => .done { state := digestBytes answer }
section
theorem exists_labels (X : Type) [Fintype X] [Nonempty X] : ∃ n, Nonempty (Fin (n + 1) ≃ X) :=
  ⟨Fintype.card X - 1, ⟨(finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin X).symm⟩⟩
def labelCount : ℕ := (exists_labels Digest).choose
def labelOf : Fin (labelCount + 1) ≃ Digest := (exists_labels Digest).choose_spec.some
theorem expect_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (e : X ≃ Y) (G : Y → ℝ≥0∞) : expect (unif X) (fun i => G (e i)) = expect (unif Y) G := by
  unfold expect
  rw [← e.tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem expect_label (G : Digest → ℝ≥0∞) : expect (unif (Fin (labelCount + 1))) (fun i => G (labelOf i)) = expect (unif Digest) G := expect_equiv labelOf G
/-- The result, the marks with their labels, and the inputs that were asked. -/
abbrev Out (α : Type) : Type := α × List (Mark × Digest) × List BitString
def Marked.drawn : Marked α → ROA (Out α)
  | .done a => .done (a, [], [])
  | .query x next => .query x fun d => (next d).drawn.bind fun r => .done (r.1, r.2.1, x :: r.2.2)
  | .mark m next => .sample labelCount fun i => (next (labelOf i)).drawn.bind fun r => .done (r.1, (m, labelOf i) :: r.2.1, r.2.2)
/-- The marked inputs with their labels. -/
def entries (input : ℕ → Mark → BitString) : ℕ → List (Mark × Digest) → List (BitString × Digest)
  | _, [] => []
  | i, (m, d) :: rest => (input i m, d) :: entries input (i + 1) rest
def Clean (input : ℕ → Mark → BitString) (i : ℕ) (r : Out α) : Prop :=
  ((entries input i r.2.1).map (·.1)).Nodup ∧ ∀ e ∈ entries input i r.2.1, e.1 ∉ r.2.2
def laid (τ : Ans) (es : List (BitString × Digest)) : Ans := fun x => (τ x).or (es.lookup x)
theorem assoc {γ : Type} (f : α → ROA β) (g : β → ROA γ) : ∀ p : ROA α, (p.bind f).bind g = p.bind fun x => (f x).bind g
  | .done _ => rfl
  | .query x k => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => assoc f g (k d))
  | .sample b k => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => assoc f g (k d))
theorem step_bind (f : α → DeterministicOracleAlgorithm β) : ∀ p : DeterministicOracleAlgorithm α, (p.bind f).asExperimentStep = p.asExperimentStep.bind fun a => (f a).asExperimentStep
  | .done _ => rfl
  | .query x next => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => step_bind f (next d))
theorem lrun_mono {γ : Type} {f : γ → ℝ≥0∞} {k k' : α → ROA γ} (le : ∀ a U, expect (lrun (k a) U) f ≤ expect (lrun (k' a) U) f) (a : ROA α) (T : Ans) :
    expect (lrun (a.bind k) T) f ≤ expect (lrun (a.bind k') T) f := by
  rw [Twin2.AtStart.lrun_made, Twin2.AtStart.lrun_made, expect_bind, expect_bind]
  exact expect_mono _ fun z => le _ _
theorem lrun_values (τ T : Ans) (a : ROA β) (f : β → ℝ≥0∞) : expect (lrun (a.withValues τ) T) f = expect (lrun a fun x => (τ x).or (T x)) f := by
  rw [expect_lrun, expect_lrun]
  refine MeasureTheory.lintegral_congr fun h => ?_
  rw [run_withValues]
  congr 2
  funext x
  simp only [hashWithValues, ovr]
  cases τ x <;> rfl
theorem lrun_some (a : ROA β) (T : Ans) (f : β → ℝ≥0∞) : expect (lrun (a.bind fun b => .done (some b)) T) (fun o => o.elim 0 f) = expect (lrun a T) f := by
  induction a generalizing T with
  | done b => simp [RandomizedOracleAlgorithm.bind, lrun, expect_pure]
  | query x k ih => simp only [RandomizedOracleAlgorithm.bind, lrun, expect_bind, ih]
  | sample b k ih => simp only [RandomizedOracleAlgorithm.bind, lrun, expect_bind, ih]
variable (input : ℕ → Mark → BitString)
/-- What follows a run with labels, given the tables before it. -/
def cont (k : α → List Mark → ROA β) (i : ℕ) (T τ : Ans) (r : Out α) : ROA (Option β) :=
  if Clean input i r ∧ (∀ e ∈ entries input i r.2.1, T e.1 = none ∧ τ e.1 = none) ∧ ∀ x ∈ r.2.2, τ x = none then
    ((k r.1 (r.2.1.map (·.1))).withValues (laid τ (entries input i r.2.1))).bind fun b => .done (some b)
  else .done none
theorem zero {γ : Type} (f : β → ℝ≥0∞) (a : ROA γ) (T : Ans) : expect (lrun (a.bind fun _ => .done none) T) (fun o => o.elim 0 f) = 0 := by
  rw [Twin2.AtStart.lrun_made, expect_bind]
  exact (expect_congr _ fun z => by simp [lrun, expect_pure]).trans (expect_zero _)
theorem marks_le (f : β → ℝ≥0∞) : ∀ (p : Marked α) (k : α → List Mark → ROA β) (i : ℕ) (T τ : Ans),
    expect (lrun (p.drawn.bind (cont input k i T τ)) T) (fun o => o.elim 0 f) ≤
      expect (lrun ((p.asking input i).asExperimentStep.bind fun r => k r.1 r.2) fun x => (τ x).or (T x)) f
  | .done a, k, i, T, τ => by
    have e : laid τ [] = τ := funext fun x => by simp [laid]
    show expect (lrun (cont input k i T τ (a, [], [])) T) _ ≤ expect (lrun (k a []) _) f
    rw [cont, if_pos ⟨⟨List.nodup_nil, by simp [entries]⟩, by simp [entries], by simp⟩, lrun_some, lrun_values]
    simp only [entries, e, List.map_nil, le_refl]
  | .query x next, k, i, T, τ => by
    have step (d : Digest) (U : Ans) (hU : ∀ y, y ≠ x → T y = none → U y = none) :
        expect (lrun (((next d).drawn.bind fun r => .done (r.1, r.2.1, x :: r.2.2)).bind (cont input k i T τ)) U) (fun o => o.elim 0 f) ≤
        expect (lrun ((next d).drawn.bind (cont input k i U τ)) U) (fun o => o.elim 0 f) := by
      rw [assoc]
      refine lrun_mono (fun r V => ?_) _ _
      show expect (lrun (cont input k i T τ (r.1, r.2.1, x :: r.2.2)) V) _ ≤ _
      unfold cont
      split
      · next c =>
        rw [if_pos ⟨⟨c.1.1, fun e m n => c.1.2 e m (List.mem_cons_of_mem _ n)⟩,
          fun e m => ⟨hU _ (fun q => c.1.2 e m (q ▸ List.mem_cons_self)) (c.2.1 e m).1, (c.2.1 e m).2⟩, fun y m => c.2.2 y (List.mem_cons_of_mem _ m)⟩]
      · simp [lrun, expect_pure]
    cases hτ : τ x with
    | some d =>
      refine le_trans (le_of_eq (Eq.trans ?_ (zero f (.query x fun d => (next d).drawn) T))) zero_le
      congr 2
      refine congrArg (RandomizedOracleAlgorithm.query x) (funext fun d' => (assoc _ _ _).trans (congrArg _ (funext fun r => ?_)))
      exact if_neg fun c => by simpa [hτ] using c.2.2 x List.mem_cons_self
    | none =>
      show expect ((askL T x).bind _) _ ≤ expect ((askL _ x).bind _) _
      unfold askL
      cases hT : T x with
      | some d =>
        simp only [hτ, hT, Option.none_or, PMF.pure_bind]
        exact (step d T fun _ _ h => h).trans (marks_le f (next d) k i T τ)
      | none =>
        simp only [hτ, hT, Option.none_or, expect_bind, expect_map]
        refine expect_mono _ fun d => ((step d _ fun y ne h => by rw [Function.update_of_ne ne, h]).trans (marks_le f (next d) k i _ τ)).trans (le_of_eq ?_)
        congr 2
        funext y
        by_cases c : y = x
        · subst c; simp [hτ]
        · simp [Function.update_of_ne c]
  | .mark m next, k, i, T, τ => by
    by_cases fresh : τ (input i m) = none ∧ T (input i m) = none
    · show expect ((unif _).bind _) _ ≤ expect ((askL _ (input i m)).bind _) _
      unfold askL
      simp only [fresh.1, fresh.2, Option.none_or, expect_bind, expect_map]
      rw [← expect_label]
      refine expect_mono _ fun j => ?_
      generalize labelOf j = d
      have ih := marks_le f (next d) (fun a ms => k a (m :: ms)) (i + 1) T (Function.update τ (input i m) (some d))
      refine le_trans ?_ (ih.trans (le_of_eq ?_))
      · rw [assoc]
        refine lrun_mono (fun r V => ?_) _ _
        show expect (lrun (cont input k i T τ (r.1, (m, d) :: r.2.1, r.2.2)) V) _ ≤ _
        unfold cont
        split
        · next c =>
          obtain ⟨⟨nd, off⟩, t, a⟩ := c
          simp only [entries, List.map_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at nd off t a
          have ne : ∀ e ∈ entries input (i + 1) r.2.1, e.1 ≠ input i m := fun e me q => nd.1 (q ▸ List.mem_map_of_mem me)
          rw [if_pos ⟨⟨nd.2, off.2⟩, fun e me => ⟨(t.2 e me).1, by rw [Function.update_of_ne (ne e me), (t.2 e me).2]⟩,
            fun y my => by rw [Function.update_of_ne (fun q : y = input i m => off.1 (q ▸ my)), a y my]⟩]
          refine le_of_eq ?_
          congr 4
          funext y
          by_cases c : y = input i m
          · subst c; simp [laid, entries, fresh.1]
          · simp [laid, entries, Function.update_of_ne c, List.lookup_cons, beq_eq_false_iff_ne.2 c]
        · simp [lrun, expect_pure]
      · rw [step_bind, assoc]
        congr 2
        funext y
        by_cases c : y = input i m
        · subst c; simp
        · simp [Function.update_of_ne c]
    · refine le_trans (le_of_eq (Eq.trans ?_ (zero f (.sample labelCount fun j => (next (labelOf j)).drawn) T))) zero_le
      congr 2
      refine congrArg (RandomizedOracleAlgorithm.sample labelCount) (funext fun j => (assoc _ _ _).trans (congrArg _ (funext fun r => ?_)))
      exact if_neg fun c => fresh (c.2.1 _ List.mem_cons_self).symm
/-- The table of the marked inputs. -/
def table (r : Out α) : Ans := fun x => (entries input 0 r.2.1).lookup x
/-- **The lemma on marks.** -/
theorem marks_prob (p : Marked α) (k : α → List Mark → ROA β) (E : Set β) :
    VerifiableInference.Prob (p.drawn.bind fun r => if Clean input 0 r then ((k r.1 (r.2.1.map (·.1))).withValues (table input r)).bind fun b => .done (some b) else .done none)
      {o | ∃ b ∈ E, o = some b} ≤ VerifiableInference.Prob ((p.asking input 0).asExperimentStep.bind fun r => k r.1 r.2) E := by
  have h := marks_le input (E.indicator 1) p k 0 (fun _ => none) fun _ => none
  rw [prob_eq_lrun, prob_eq_lrun, pr_eq_expect, pr_eq_expect]
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    · congr 2
      funext r
      simp only [cont, and_self, implies_true, and_true]
      rfl
    · funext o
      cases o <;> simp [Set.indicator]
  · congr 1
/-! ## At a hash function -/
theorem run_bind (h : Hash) (f : α → ROA β) : ∀ a : ROA α, (a.bind f).run h = (a.run h).bind fun x => (f x).run h
  | .done a => (PMF.pure_bind a fun x => (f x).run h).symm
  | .query x k => run_bind h f (k (h x))
  | .sample b k => by simp only [RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, run_bind h f]
theorem run_step (h : Hash) : ∀ a : DeterministicOracleAlgorithm α, a.asExperimentStep.run h = PMF.pure (a.evaluate h)
  | .done _ => rfl
  | .query x k => run_step h (k (h x))
theorem eval_bind (h : Hash) (f : α → DeterministicOracleAlgorithm β) : ∀ a : DeterministicOracleAlgorithm α, (a.bind f).evaluate h = (f (a.evaluate h)).evaluate h
  | .done _ => rfl
  | .query x k => eval_bind h f (k (h x))
theorem inputs_bind (h : Hash) (f : α → DeterministicOracleAlgorithm β) : ∀ a : DeterministicOracleAlgorithm α, (a.bind f).inputs h = a.inputs h ++ (f (a.evaluate h)).inputs h
  | .done _ => rfl
  | .query x k => congrArg (x :: ·) (inputs_bind h f (k (h x)))
theorem same_of_inputs {h h' : Hash} : ∀ a : DeterministicOracleAlgorithm α, (∀ x ∈ a.inputs h, h' x = h x) → a.evaluate h' = a.evaluate h ∧ a.inputs h' = a.inputs h
  | .done _, _ => ⟨rfl, rfl⟩
  | .query x k, same => by
    have e := same x List.mem_cons_self
    have ih := same_of_inputs (k (h x)) fun y m => same y (List.mem_cons_of_mem _ m)
    exact ⟨by simp only [DeterministicOracleAlgorithm.evaluate, e, ih.1], by simp only [DeterministicOracleAlgorithm.inputs, e, ih.2]⟩
theorem inputs_le (h : Hash) : ∀ (a : DeterministicOracleAlgorithm α) (q : ℕ), a.asExperimentStep.QueryBound q → (a.inputs h).length ≤ q
  | .done _, _, _ => Nat.zero_le _
  | .query _ _, 0, b => b.elim
  | .query x k, q + 1, b => Nat.succ_le_succ (inputs_le h (k (h x)) q (b _))
def Agrees (labels : ℕ → Digest) : ℕ → List (Mark × Digest) → Prop
  | _, [] => True
  | i, (_, d) :: rest => labels i = d ∧ Agrees labels (i + 1) rest
theorem exists_agrees : ∀ (ms : List (Mark × Digest)) (i : ℕ), ∃ labels, Agrees labels i ms := by
  have upd : ∀ (ms : List (Mark × Digest)) (i j : ℕ) (labels : ℕ → Digest) (d), j < i → Agrees labels i ms → Agrees (Function.update labels j d) i ms := by
    intro ms
    induction ms with
    | nil => intros; trivial
    | cons m rest ih => intro i j labels d lt a; exact ⟨by rw [Function.update_of_ne lt.ne']; exact a.1, ih _ _ _ _ (by omega) a.2⟩
  intro ms
  induction ms with
  | nil => exact fun _ => ⟨fun _ => default, trivial⟩
  | cons m rest ih => intro i; obtain ⟨l, a⟩ := ih (i + 1); exact ⟨Function.update l i m.2, by simp, upd _ _ _ _ _ (by omega) a⟩
theorem mem_map_run {h : Hash} {a : ROA α} {g : α → β} {y : β} (m : y ∈ ((a.bind fun r => .done (g r)).run h).support) : ∃ r ∈ (a.run h).support, y = g r := by
  rw [run_bind] at m
  obtain ⟨r, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  exact ⟨r, u, (PMF.mem_support_pure_iff ..).1 m⟩
theorem drawn_given {h : Hash} {labels : ℕ → Digest} : ∀ (p : Marked α) (i : ℕ) (r : Out α), r ∈ (p.drawn.run h).support → Agrees labels i r.2.1 →
    (p.given labels i).evaluate h = (r.1, r.2.1.map (·.1)) ∧ (p.given labels i).inputs h = r.2.2
  | .done a, _, r, m, _ => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, rfl⟩
  | .query x next, i, r, m, a => by
    obtain ⟨s, u, rfl⟩ := mem_map_run (a := (next (h x)).drawn) m
    have ih := drawn_given (next (h x)) i s u a
    exact ⟨ih.1, congrArg (x :: ·) ih.2⟩
  | .mark mk next, i, r, m, a => by
    obtain ⟨j, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨s, u, rfl⟩ := mem_map_run m
    have ih := drawn_given (next (labelOf j)) (i + 1) s u a.2
    simp only [Marked.given, show labels i = labelOf j from a.1, eval_bind, inputs_bind, ih.1, ih.2]
    exact ⟨rfl, List.append_nil _⟩
theorem drawn_asking {h h' : Hash} : ∀ (p : Marked α) (i : ℕ) (r : Out α), r ∈ (p.drawn.run h).support → (∀ x ∈ r.2.2, h' x = h x) → (∀ e ∈ entries input i r.2.1, h' e.1 = e.2) →
    (p.asking input i).evaluate h' = (r.1, r.2.1.map (·.1))
  | .done a, _, r, m, _, _ => by obtain rfl := (PMF.mem_support_pure_iff ..).1 m; rfl
  | .query x next, i, r, m, a, b => by
    obtain ⟨s, u, rfl⟩ := mem_map_run (a := (next (h x)).drawn) m
    have ih := drawn_asking (next (h x)) i s u (fun y m => a y (List.mem_cons_of_mem _ m)) b
    simp only [Marked.asking, DeterministicOracleAlgorithm.evaluate, a x List.mem_cons_self, ih]
  | .mark mk next, i, r, m, a, b => by
    obtain ⟨j, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain ⟨s, u, rfl⟩ := mem_map_run m
    have ih := drawn_asking (next (labelOf j)) (i + 1) s u a fun e m => b e (List.mem_cons_of_mem _ m)
    simp only [Marked.asking, DeterministicOracleAlgorithm.evaluate, show h' (input i mk) = labelOf j from b _ List.mem_cons_self, eval_bind, ih]
    rfl
theorem lookup_of_nodup {X Y : Type} [BEq X] [LawfulBEq X] : ∀ (l : List (X × Y)), (l.map (·.1)).Nodup → ∀ e ∈ l, l.lookup e.1 = some e.2
  | (x, y) :: l, nd, e, m => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.1 m with rfl | m
    · simp
    · have : e.1 ≠ x := fun q => nd.1 (List.mem_map.2 ⟨e, m, q⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]
      exact lookup_of_nodup l nd.2 e m
theorem lookup_off {X Y : Type} [BEq X] [LawfulBEq X] {l : List (X × Y)} {x : X} (off : ∀ e ∈ l, e.1 ≠ x) : l.lookup x = none :=
  List.lookup_eq_none_iff.2 fun e m => by simpa using (off e m).symm
theorem values_off {r : Out α} {h : Hash} {x : BitString} (off : ∀ e ∈ entries input 0 r.2.1, e.1 ≠ x) : hashWithValues (table input r) h x = h x := by
  simp [hashWithValues, table, lookup_off off]
theorem values_at {r : Out α} (c : Clean input 0 r) (h : Hash) : ∀ e ∈ entries input 0 r.2.1, hashWithValues (table input r) h e.1 = e.2 := fun e m => by
  simp [hashWithValues, table, lookup_of_nodup _ c.1 e m]
theorem clean_asking {h : Hash} {p : Marked α} {r : Out α} (m : r ∈ (p.drawn.run h).support) (c : Clean input 0 r) :
    (p.asking input 0).evaluate (hashWithValues (table input r) h) = (r.1, r.2.1.map (·.1)) :=
  drawn_asking input p 0 r m (fun _ mx => values_off input fun e me q => c.2 e me (q ▸ mx)) (values_at input c h)
end
section
def cost (h : Hash) (w : BitString → ℝ≥0∞) : ROA α → ℝ≥0∞
  | .done _ => 0
  | .query x k => w x + cost h w (k (h x))
  | .sample b k => expect (unif (Fin (b + 1))) fun i => cost h w (k i)
theorem cost_bind (h : Hash) (w) (k : α → ROA β) : ∀ a : ROA α, cost h w (a.bind k) = cost h w a + expect (a.run h) fun x => cost h w (k x)
  | .done a => by simp [RandomizedOracleAlgorithm.bind, cost, RandomizedOracleAlgorithm.run, expect_pure]
  | .query x next => by simp only [RandomizedOracleAlgorithm.bind, cost, RandomizedOracleAlgorithm.run, cost_bind h w k, add_assoc]
  | .sample b next => by simp only [RandomizedOracleAlgorithm.bind, cost, RandomizedOracleAlgorithm.run, cost_bind h w k, expect_add, expect_bind]
theorem cost_le (h : Hash) : ∀ (a : ROA α) (q : ℕ), a.QueryBound q → cost h (fun _ => 1) a ≤ q
  | .done _, _, _ => zero_le
  | .query _ _, 0, b => b.elim
  | .query x k, q + 1, b => by rw [cost, Nat.cast_succ, add_comm]; exact add_le_add (cost_le h _ q (b _)) le_rfl
  | .sample _ k, q, b => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    exact (expect_mono _ fun i => cost_le h (k i) q (b i)).trans (expect_const _ _).le
theorem expect_swap (p : PMF α) (q : PMF β) (F : α → β → ℝ≥0∞) : (expect p fun a => expect q fun b => F a b) = expect q fun b => expect p fun a => F a b := by
  unfold expect
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => mul_left_comm _ _ _
theorem cost_mean (h : Hash) {G : Type} (p : PMF G) (w : G → BitString → ℝ≥0∞) {ε : ℝ≥0∞} (small : ∀ x, expect p (fun g => w g x) ≤ ε) :
    ∀ a : ROA α, expect p (fun g => cost h (w g) a) ≤ ε * cost h (fun _ => 1) a
  | .done _ => by simp [cost, expect_zero]
  | .query x k => by simp only [cost, expect_add, mul_add, mul_one]; exact add_le_add (small x) (cost_mean h p w small _)
  | .sample b k => by
    simp only [cost]
    rw [expect_swap, ← expect_const_mul]
    exact expect_mono _ fun i => cost_mean h p w small _
theorem one_le_cost (h : Hash) {w : BitString → ℝ≥0∞} {x} (hx : 1 ≤ w x) : ∀ d : DeterministicOracleAlgorithm α, x ∈ d.inputs h → 1 ≤ cost h w d.asExperimentStep
  | .query y k, m => by
    rcases List.mem_cons.1 m with rfl | m
    · exact hx.trans le_self_add
    · exact (one_le_cost h hx _ m).trans le_add_self
theorem expect_le_one (p : PMF α) {F : α → ℝ≥0∞} (le : ∀ x, F x ≤ 1) : expect p F ≤ 1 := (expect_mono _ le).trans (expect_const _ _).le
variable (h h' : Hash) (S : Set BitString)
/-- The first run, at h, goes with the second, at h', along R, but for its questions in S. -/
def Sim (a : ROA α) (b : ROA β) (R : α → β → Prop) : Prop :=
  ∀ (F : α → ℝ≥0∞) (G : β → ℝ≥0∞) (C : α → ℝ≥0∞), (∀ x, F x ≤ 1) → (∀ x y, R x y → F x ≤ G y + C x) →
    expect (a.run h) F ≤ expect (b.run h') G + (cost h (S.indicator 1) a + expect (a.run h) C)
variable {h h' S}
theorem Sim.bind {a : ROA α} {b : ROA β} {R} (s : Sim h h' S a b R) {k : α → ROA γ} {k' : β → ROA δ} {R'} (t : ∀ x y, R x y → Sim h h' S (k x) (k' y) R') :
    Sim h h' S (a.bind k) (b.bind k') R' := fun F G C one le => by
  have := s (fun x => expect ((k x).run h) F) (fun y => expect ((k' y).run h') G) (fun x => cost h (S.indicator 1) (k x) + expect ((k x).run h) C)
    (fun _ => expect_le_one _ one) fun x y r => t x y r F G C one le
  simpa only [run_bind, expect_bind, cost_bind, expect_add, add_assoc] using this
theorem Sim.done {x : α} {y : β} {R : α → β → Prop} (r : R x y) : Sim h h' S (.done x) (.done y) R := fun F G C _ le => by
  simpa [RandomizedOracleAlgorithm.run, expect_pure, cost] using le x y r
theorem Sim.right {a : ROA α} {b b' : ROA β} {R} (s : Sim h h' S a b R) (e : b'.run h' = b.run h') : Sim h h' S a b' R := fun F G C one le => e ▸ s F G C one le
theorem run_quiet (h h' : Hash) : ∀ a : ROA α, a.QueryBound 0 → a.run h = a.run h'
  | .done _, _ => rfl
  | .query _ _, b => b.elim
  | .sample _ k, b => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    exact congrArg (PMF.bind _) (funext fun i => run_quiet h h' (k i) (b i))
theorem Sim.quiet {a : ROA α} (b : a.QueryBound 0) : Sim h h' S a a fun x y => x = y ∧ x ∈ (lawOf a).support := fun F G C _ le => by
  rw [run_quiet h' h a b, add_left_comm, ← expect_add]
  refine le_trans (expect_mono_support _ fun x m => le x x ⟨rfl, ?_⟩) le_add_self
  rwa [lawOf, run_quiet _ h a b]
theorem Sim.step {d : DeterministicOracleAlgorithm α} {d' : DeterministicOracleAlgorithm β} {R : α → β → Prop}
    (r : (∀ x ∈ d.inputs h, x ∉ S) → R (d.evaluate h) (d'.evaluate h')) : Sim h h' S d.asExperimentStep d'.asExperimentStep R := fun F G C one le => by
  simp only [run_step, expect_pure]
  by_cases c : ∀ x ∈ d.inputs h, x ∉ S
  · exact (le _ _ (r c)).trans (add_le_add le_rfl le_add_self)
  · push Not at c
    obtain ⟨x, m, s⟩ := c
    exact (one _).trans ((one_le_cost h (by simp [s]) d m).trans (le_self_add.trans le_add_self))
theorem Sim.query {x : BitString} {k : Digest → α} {b : ROA β} {y : β} {R : α → β → Prop} (e : b.run h' = PMF.pure y) (r : x ∉ S → R (k (h x)) y) :
    Sim h h' S (.query x fun d => .done (k d)) b R := fun F G C one le => by
  simp only [e, RandomizedOracleAlgorithm.run, expect_pure, cost, add_zero]
  by_cases c : x ∈ S
  · exact (one _).trans (by simp only [Set.indicator_of_mem c, Pi.one_apply]; exact le_self_add.trans le_add_self)
  · exact (le _ _ (r c)).trans (add_le_add le_rfl le_add_self)
variable {I : Interface} {W W' : World RandomizedOracleAlgorithm I} {ok : VerifiableInference.Batch I.Mode → Prop} {scheduler : ServiceView I → Option (VerifiableInference.Batch I.Mode)}
theorem Sim.steps {R : W.State → W'.State → Prop} (draw : ∀ b, W.draw b = .sample b .done ∧ W'.draw b = .sample b .done)
    (query : ∀ s s', R s s' → ∀ x, Sim h h' S (W.query s x) (W'.query s' x) fun a b => a.1 = b.1 ∧ R a.2 b.2)
    (batch : ∀ s s', R s s' → ∀ x, ok x → Sim h h' S (W.batch s x) (W'.batch s' x) fun a b => a.1 = b.1 ∧ R a.2 b.2)
    (part : ∀ s s', R s s' → ∀ n x, Sim h h' S (W.part s n x) (W'.part s' n x) fun a b => a.1 = b.1 ∧ R a.2 b.2)
    (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) remaining view s s', R s s' → Sim h h' S (W.steps scheduler adversary remaining view s) (W'.steps scheduler adversary remaining view s') Eq
  | .stop, _, _, _, _, _ => Sim.done rfl
  | .query x next, n, view, s, s', r => (query s s' r x).bind fun a b ⟨e, r⟩ => by
    obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; obtain rfl : a = b := e
    exact Sim.steps draw query batch part fits (next a) n _ t t' r
  | .sample b next, n, view, s, s', r => by
    simp only [World.steps, (draw b).1, (draw b).2]
    exact (Sim.quiet (a := .sample b .done) fun _ => trivial).bind fun i j ⟨e, _⟩ => e ▸ Sim.steps draw query batch part fits (next i) n _ s s' r
  | .nextBatch _, 0, _, _, _, _ => Sim.done rfl
  | .nextBatch next, n + 1, view, s, s', r => by
    simp only [World.steps]
    cases c : scheduler view with
    | none => exact Sim.done rfl
    | some x =>
      refine (batch s s' r x (fits view x c)).bind fun a b ⟨e, r⟩ => ?_
      obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; obtain rfl : a = b := e
      exact Sim.steps draw query batch part fits (next a) n _ t t' r
  | .askPart i x next, n, view, s, s', r => (part s s' r i x).bind fun a b ⟨e, r⟩ => by
    obtain ⟨a, t⟩ := a; obtain ⟨b, t'⟩ := b; obtain rfl : a = b := e
    exact Sim.steps draw query batch part fits (next a) n _ t t' r
/-- At most c questions in the mean, and every result has the property. -/
def CountedAt (h : Hash) (a : ROA α) (c : ℕ) (P : α → Prop) : Prop := cost h (fun _ => 1) a ≤ c ∧ ∀ x ∈ (a.run h).support, P x
theorem CountedAt.then {a : ROA α} {c P} (s : CountedAt h a c P) {k : α → ROA β} {c' : ℝ≥0∞} (t : ∀ x, P x → cost h (fun _ => 1) (k x) ≤ c') : cost h (fun _ => 1) (a.bind k) ≤ c + c' := by
  rw [cost_bind]
  exact add_le_add s.1 ((expect_mono_support _ fun x m => t x (s.2 x m)).trans (expect_const _ _).le)
theorem steps_cost {P : W.State → Prop} {turn : ℕ} (draw : ∀ b, W.draw b = .sample b .done)
    (query : ∀ s, P s → ∀ x, CountedAt h (W.query s x) 1 (P ·.2)) (batch : ∀ s, P s → ∀ x, ok x → CountedAt h (W.batch s x) turn (P ·.2))
    (part : ∀ s, P s → ∀ n x, CountedAt h (W.part s n x) 0 (P ·.2)) (fits : ∀ view, ∀ b ∈ scheduler view, ok b) :
    ∀ (adversary : Adversary I) remaining view s q p seen, P s → adversary.Bounded q p seen →
      cost h (fun _ => 1) (W.steps scheduler adversary remaining view s) ≤ (q + remaining * turn : ℕ)
  | .stop, _, _, _, _, _, _, _, _ => zero_le
  | .query x next, n, view, s, q, p, seen, r, b => by
    refine ((query s r x).then fun a r => steps_cost draw query batch part fits (next a.1) n _ a.2 _ _ _ r (b.2 _)).trans ?_
    have := b.1
    exact_mod_cast (by omega : 1 + (q - 1 + n * turn) ≤ q + n * turn)
  | .sample c next, n, view, s, q, p, seen, r, b => by
    simp only [World.steps, draw]
    exact (expect_mono _ fun i => steps_cost draw query batch part fits (next i) n _ s _ _ _ r (b i)).trans (expect_const _ _).le
  | .nextBatch _, 0, _, _, _, _, _, _, _ => zero_le
  | .nextBatch next, n + 1, view, s, q, p, seen, r, b => by
    simp only [World.steps]
    cases c : scheduler view with
    | none => exact zero_le
    | some x =>
      refine ((batch s r x (fits view x c)).then fun a r => steps_cost draw query batch part fits (next a.1) n _ a.2 _ _ _ r (b _)).trans ?_
      exact_mod_cast (by rw [Nat.succ_mul]; omega : turn + (q + n * turn) ≤ q + (n + 1) * turn)
  | .askPart i x next, n, view, s, q, p, seen, r, b => by
    refine ((part s r i x).then fun a r => steps_cost draw query batch part fits (next a.1) n _ a.2 _ _ _ r (b.2.2 _)).trans ?_
    simp
/-! ## Probabilities -/
theorem prob_compl (a : ROA α) (E : Set α) : VerifiableInference.Prob a E + VerifiableInference.Prob a Eᶜ = 1 := by
  rw [prob_eq_lrun, prob_eq_lrun, pr_eq_expect, pr_eq_expect, ← expect_add]
  exact (expect_congr _ fun x => by by_cases c : x ∈ E <;> simp [c]).trans (expect_const _ 1)
theorem distance_le {a b : ROA α} {ε : ℝ≥0∞} (le : ∀ E, VerifiableInference.Prob a E ≤ VerifiableInference.Prob b E + ε) :
    statisticalDistance (VerifiableInference.Prob a) (VerifiableInference.Prob b) ≤ ε := by
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (le E)) (tsub_le_iff_left.2 ?_)
  have fin : VerifiableInference.Prob b Eᶜ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (FlashProve.Proof.prob_le_one _ _)
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  rw [prob_compl, ← prob_compl a E, add_assoc, add_comm ε]
  exact add_le_add le_rfl (le _)
theorem prob_quiet {a : ROA α} (b : a.QueryBound 0) (k : α → ROA β) (E : Set β) :
    VerifiableInference.Prob (a.bind k) E = expect (lawOf a) fun x => VerifiableInference.Prob (k x) E := by
  simp only [prob_eq_lrun, pr_eq_expect]
  induction a with
  | done x => simp [RandomizedOracleAlgorithm.bind, lawOf, RandomizedOracleAlgorithm.run, expect_pure]
  | query x k => exact b.elim
  | sample c next ih =>
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [RandomizedOracleAlgorithm.bind, lrun, lawOf, RandomizedOracleAlgorithm.run, expect_bind]
    exact expect_congr _ fun i => ih i (b i)
theorem event_eq (p : PMF α) (E : Set α) : eventProbability p E = expect p (E.indicator 1) := by
  rw [show eventProbability p E = pr p E from rfl, pr_eq_expect]; rfl
theorem prob_mono {a : ROA α} {b : ROA β} {E F} (le : ∀ h, eventProbability (a.run h) E ≤ eventProbability (b.run h) F) : VerifiableInference.Prob a E ≤ VerifiableInference.Prob b F :=
  MeasureTheory.lintegral_mono le
end
open HashCore.Hide.Twin2 (drawList_fresh lawOf_then)
theorem union_le (p : PMF α) {ι : Type} (l : List ι) (E : ι → Set α) {ε : ℝ≥0∞} (small : ∀ i ∈ l, eventProbability p (E i) ≤ ε) : eventProbability p {a | ∃ i ∈ l, a ∈ E i} ≤ l.length * ε := by
  induction l with
  | nil => simp [eventProbability]
  | cons i l ih =>
    have : {a | ∃ j ∈ i :: l, a ∈ E j} = E i ∪ {a | ∃ j ∈ l, a ∈ E j} := by ext; simp
    rw [this, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (MeasureTheory.measure_union_le _ _).trans (add_le_add (small i List.mem_cons_self) (ih fun j m => small j (List.mem_cons_of_mem _ m)))
theorem event_mono (p : PMF α) {E F : Set α} (le : ∀ a ∈ p.support, a ∈ E → a ∈ F) : eventProbability p E ≤ eventProbability p F := by
  rw [event_eq, event_eq]
  exact expect_mono_support _ fun a m => by by_cases c : a ∈ E <;> simp [c, le a m]
theorem event_bind (p : PMF α) (k : α → PMF β) (E : Set β) : eventProbability (p.bind k) E = expect p fun a => eventProbability (k a) E := by
  simp only [event_eq, expect_bind]
theorem event_map' (p : PMF α) (f : α → β) (E : Set β) : eventProbability (p.map f) E = eventProbability p (f ⁻¹' E) := PMF.toOuterMeasure_map_apply ..
/-! ## Hidden strings -/
theorem hidden_inj (m : Mark) {a b : Bytes} (e : m.hidden a = m.hidden b) : a = b := by
  have := congrArg Game.unH (bitsOfBytes_injective e)
  rw [Twin2.unH_tagged (by norm_num), Twin2.unH_tagged (by norm_num)] at this
  simpa using this
theorem mem_entries {input : ℕ → Mark → BitString} : ∀ {ms : List (Mark × Digest)} {i : ℕ} {e}, e ∈ entries input i ms → ∃ z ∈ ms.zipIdx i, e = (input z.2 z.1.1, z.1.2)
  | (m, d) :: rest, i, e, me => by
    rcases List.mem_cons.1 me with rfl | me
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨z, u, rfl⟩ := mem_entries me
      exact ⟨z, List.mem_cons_of_mem _ u, rfl⟩
theorem entries_eq (input : ℕ → Mark → BitString) : ∀ (ms : List (Mark × Digest)) (i : ℕ), entries input i ms = (ms.zipIdx i).map fun z => (input z.2 z.1.1, z.1.2)
  | [], _ => rfl
  | (_, _) :: rest, i => congrArg (_ :: ·) (entries_eq input rest (i + 1))
abbrev hiddenAt (ghosts : ℕ → Bytes) : ℕ → Mark → BitString := fun i mark => mark.hidden (ghosts i)
def hiddenSet (ghosts : ℕ → Bytes) (ms : List (Mark × Digest)) : Set BitString := {x | ∃ e ∈ entries (hiddenAt ghosts) 0 ms, e.1 = x}
theorem mem_mapM {γ : Type} (a : ROA α) : ∀ (l : List γ) {xs}, xs ∈ (lawOf (l.mapM fun _ => a)).support → xs.length = l.length ∧ ∀ x ∈ xs, x ∈ (lawOf a).support := by
  have : LawfulMonad RandomizedOracleAlgorithm := LawfulMonad.mk' _ (id_map := fun x => HashCore.Hide.Twin2.roa_done x) (pure_bind := fun _ _ => rfl) (bind_assoc := fun x f g => assoc f g x)
  intro l
  induction l with
  | nil => intro xs m; obtain rfl := (PMF.mem_support_pure_iff ..).1 m; simp
  | cons b l ih =>
    intro xs m
    rw [List.mapM_cons] at m
    change xs ∈ (lawOf (a.bind fun x => (l.mapM fun _ => a).bind fun xs => .done (x :: xs))).support at m
    simp only [lawOf_then, PMF.mem_support_bind_iff] at m
    obtain ⟨x, u, ys, v, m⟩ := m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m
    exact ⟨by simp [(ih v).1], List.forall_mem_cons.2 ⟨u, (ih v).2⟩⟩
theorem ghost_length {count : ℕ} {g} (m : g ∈ (lawOf (drawList count 32)).support) : ∀ i < count, (g i).length = 32 := fun i lt => by
  change g ∈ (lawOf (((List.range count).mapM fun _ => drawBytes 32).bind fun drawn => .done (drawn.getD · []))).support at m
  simp only [lawOf_then, PMF.mem_support_bind_iff] at m
  obtain ⟨xs, u, m⟩ := m
  obtain rfl := (PMF.mem_support_pure_iff ..).1 m
  have := mem_mapM _ _ u
  have lt : i < xs.length := by simpa [this.1] using lt
  simp only [List.getD_eq_getElem _ _ lt]
  exact Twin.drawBytes_length (this.2 _ (List.getElem_mem lt))
theorem qb_mono : ∀ (a : ROA α) {p q : ℕ}, a.QueryBound p → p ≤ q → a.QueryBound q
  | .done _, _, _, _, _ => trivial
  | .query _ _, 0, _, b, _ => b.elim
  | .query _ _, _ + 1, 0, _, le => absurd le (by omega)
  | .query _ k, _ + 1, _ + 1, b, le => fun d => qb_mono (k d) (b d) (by omega)
  | .sample _ k, _, _, b, le => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b ⊢
    exact fun i => qb_mono (k i) (b i) le
theorem qb_bind {f : α → DeterministicOracleAlgorithm β} {q : ℕ} (rest : ∀ x, (f x).asExperimentStep.QueryBound q) :
    ∀ (a : DeterministicOracleAlgorithm α) (p : ℕ), a.asExperimentStep.QueryBound p → (a.bind f).asExperimentStep.QueryBound (p + q)
  | .done x, _, _ => qb_mono _ (rest x) (by omega)
  | .query _ _, 0, b => b.elim
  | .query _ k, p + 1, b => by rw [Nat.add_right_comm]; exact fun d => qb_bind rest (k d) p (b d)
theorem qb_mapM {f : α → DeterministicOracleAlgorithm β} {q : ℕ} (each : ∀ x, (f x).asExperimentStep.QueryBound q) : ∀ l : List α, (l.mapM f).asExperimentStep.QueryBound (l.length * q)
  | [] => by rw [List.mapM_nil]; trivial
  | x :: l => by
    rw [List.mapM_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact qb_bind (fun y => qb_bind (q := 0) (f := fun ys => .done (y :: ys)) (fun _ => trivial) _ _ (qb_mapM each l)) _ _ (each x)
theorem qb_hash (x : Bytes) : (Compiler.hash x).asExperimentStep.QueryBound 1 := fun _ => trivial
theorem prob_add {γ : Type} (a : ROA α) (E : Set α) {b : ROA γ} {F} {G : Hash → ℝ≥0∞} (le : ∀ h, eventProbability (b.run h) F ≤ eventProbability (a.run h) E + G h) :
    VerifiableInference.Prob b F ≤ VerifiableInference.Prob a E + ∫⁻ h, G h ∂uniformRandomOracle :=
  (MeasureTheory.lintegral_mono le).trans_eq (MeasureTheory.lintegral_add_left (FlashProve.Proof.measurable_run E a) _)
theorem prob_union (a : ROA α) (E F : Set α) : VerifiableInference.Prob a (E ∪ F) ≤ VerifiableInference.Prob a E + VerifiableInference.Prob a F :=
  prob_add a E fun _ => MeasureTheory.measure_union_le _ _
theorem run_map {α β : Type} (h : Hash) (a : ROA α) (g : α → β) : (a.bind fun x => .done (g x)).run h = (a.run h).map g := by
  rw [run_bind]; rfl
theorem event_le_one {α : Type} (p : PMF α) (E : Set α) : eventProbability p E ≤ 1 := by
  rw [event_eq]; exact expect_le_one _ fun x => by by_cases c : x ∈ E <;> simp [c]
theorem corrupted_eq {M B : Type} (batch : VerifiableInference.Batch M) (package : ℕ → B) :
    batch.corrupted = ((batch.members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, package member.2)).map (·.1) := by
  rw [VerifiableInference.Batch.corrupted, List.map_map]
  have : ∀ (l : List (ClientRequest × Bool)) k, (l.filter (·.2)).map (·.1) = ((l.zipIdx k).filter (·.1.2)).map (·.1.1) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro k; rw [List.zipIdx_cons, List.filter_cons, List.filter_cons]; split <;> simp [ih (k + 1)]
  exact this _ 0
theorem Sim.assoc {α β γ δ : Type} {h h' S} {a : ROA α} {b : ROA β} {f : β → ROA γ} {g : γ → ROA δ} {R} (s : Sim h h' S a (b.bind fun x => (f x).bind g) R) : Sim h h' S a ((b.bind f).bind g) R :=
  Ride.assoc f g b ▸ s
theorem always_of_quiet {α : Type} (h : Hash) {a : ROA α} (b : a.QueryBound 0) {x} (m : x ∈ (a.run h).support) : x ∈ (lawOf a).support := by
  rwa [lawOf, run_quiet _ h a b]
theorem mem_bind {α β : Type} {h : Hash} {a : ROA α} {k : α → ROA β} {y} (m : y ∈ ((a.bind k).run h).support) : ∃ x ∈ (a.run h).support, y ∈ ((k x).run h).support := by
  rw [run_bind] at m
  exact (PMF.mem_support_bind_iff ..).1 m
end FlashProve.Compiler.Ride
