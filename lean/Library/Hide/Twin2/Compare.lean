-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Compare.lean: two ways to compare how often worlds abort. (1) If B's steps, seen through a map of states, lie under A's seen through another, A aborts no more
often than B. (2) A test whose firing leaves a lasting mark costs no more than the mass of runs that end marked. About definitions, not programs.
-/
import Hide.Twin2.Tested
import Hide.Twin2.Traced
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {I : Interface} {α β γ : Type}

theorem tsum_map_some (p : PMF (Option α)) (ψ : α → γ) (f : γ → ℝ≥0∞) : ∑' c, (p.map (Option.map ψ)) (some c) * f c = ∑' a, p (some a) * f (ψ a) := by
  simp only [map_some, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (ψ a)]
  · simp
  · intro c hc; simp [hc]

/-- One step: q, seen through χ, lies under p seen through ψ; what follows aborts no more often after p than after q where they are seen alike. -/
theorem less_step {p : PMF (Option α)} {q : PMF (Option β)} {ψ : α → γ} {χ : β → γ} (h : UnderA (q.map (Option.map χ)) (p.map (Option.map ψ)))
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (one : ∀ a, f a ≤ 1) (ih : ∀ a b, p (some a) ≠ 0 → q (some b) ≠ 0 → ψ a = χ b → f a ≤ g b) :
    p none + ∑' a, p (some a) * f a ≤ q none + ∑' b, q (some b) * g b := by
  set F : γ → ℝ≥0∞ := fun c => ⨆ a, ⨆ _ : p (some a) ≠ 0 ∧ ψ a = c, f a with hF
  have F1 : ∀ c, F c ≤ 1 := fun c => iSup₂_le fun a _ => one a
  set P := p.map (Option.map ψ)
  set Q := q.map (Option.map χ)
  have e1 : ∑' a, p (some a) * f a ≤ ∑' c, P (some c) * F c := by
    rw [tsum_map_some]
    exact ENNReal.tsum_le_tsum fun a => by
      by_cases h0 : p (some a) = 0
      · simp [h0]
      · exact mul_le_mul' le_rfl (le_iSup₂ (f := fun a (_ : p (some a) ≠ 0 ∧ ψ a = ψ _) => f a) a ⟨h0, rfl⟩)
  have e2 : ∑' c, Q (some c) * F c ≤ ∑' b, q (some b) * g b := by
    rw [tsum_map_some]
    exact ENNReal.tsum_le_tsum fun b => by
      by_cases h0 : q (some b) = 0
      · simp [h0]
      · exact mul_le_mul' le_rfl (iSup₂_le fun a ha => ih a b ha.1 h0 ha.2)
  have fin : ∑' c, Q (some c) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans (tsum_some Q).le)
  have mid : P none + ∑' c, P (some c) * F c ≤ Q none + ∑' c, Q (some c) * F c := by
    refine (ENNReal.add_le_add_iff_right fin).1 ?_
    have gap : (∑' c, P (some c) * F c) + ∑' c, Q (some c) ≤ (∑' c, P (some c)) + ∑' c, Q (some c) * F c := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun c => ?_
      obtain ⟨d, hd⟩ := exists_add_of_le (h c)
      rw [hd, add_mul]
      calc Q (some c) * F c + d * F c + Q (some c) ≤ Q (some c) * F c + d * 1 + Q (some c) := by gcongr; exact F1 c
        _ = _ := by ring
    calc P none + (∑' c, P (some c) * F c) + ∑' c, Q (some c) = P none + ((∑' c, P (some c) * F c) + ∑' c, Q (some c)) := by ring
      _ ≤ P none + ((∑' c, P (some c)) + ∑' c, Q (some c) * F c) := by gcongr
      _ = ((∑' c, P (some c)) + P none) + ∑' c, Q (some c) * F c := by ring
      _ = ((∑' c, Q (some c)) + Q none) + ∑' c, Q (some c) * F c := by rw [tsum_some, tsum_some]
      _ = _ := by ring
  have pn : P none = p none := map_none p ψ
  have qn : Q none = q none := map_none q χ
  calc _ ≤ P none + ∑' c, P (some c) * F c := by rw [pn]; gcongr
    _ ≤ Q none + ∑' c, Q (some c) * F c := mid
    _ ≤ _ := by rw [qn]; gcongr

/-- B's steps lie under A's, both seen through maps of their states into C, at the pairs of states of rel. -/
structure Less (A B : World (OptionT PMF) I) {C : Type} (ψ : A.State → C) (χ : B.State → C) (inv : A.State → B.State → Prop) (ok : Batch I.Mode → Prop) : Prop where
  start : UnderA (B.start.run.map (Option.map fun x => (x.1, x.2.1, χ x.2.2))) (A.start.run.map (Option.map fun x => (x.1, x.2.1, ψ x.2.2)))
  started : ∀ x y, A.start.run (some x) ≠ 0 → B.start.run (some y) ≠ 0 → ψ x.2.2 = χ y.2.2 → inv x.2.2 y.2.2
  draw : ∀ bound, UnderA (B.draw bound).run (A.draw bound).run
  query : ∀ s t, inv s t → ∀ x, UnderA ((B.query t x).run.map (Option.map fun y => (y.1, χ y.2))) ((A.query s x).run.map (Option.map fun y => (y.1, ψ y.2)))
  queried : ∀ s t, inv s t → ∀ x a b, (A.query s x).run (some a) ≠ 0 → (B.query t x).run (some b) ≠ 0 → ψ a.2 = χ b.2 → inv a.2 b.2
  batch : ∀ s t, inv s t → ∀ x, ok x → UnderA ((B.batch t x).run.map (Option.map fun y => (y.1, χ y.2))) ((A.batch s x).run.map (Option.map fun y => (y.1, ψ y.2)))
  batched : ∀ s t, inv s t → ∀ x, ok x → ∀ a b, (A.batch s x).run (some a) ≠ 0 → (B.batch t x).run (some b) ≠ 0 → ψ a.2 = χ b.2 → inv a.2 b.2
  part : ∀ s t, inv s t → ∀ n x, UnderA ((B.part t n x).run.map (Option.map fun y => (y.1, χ y.2))) ((A.part s n x).run.map (Option.map fun y => (y.1, ψ y.2)))
  parted : ∀ s t, inv s t → ∀ n x a b, (A.part s n x).run (some a) ≠ 0 → (B.part t n x).run (some b) ≠ 0 → ψ a.2 = χ b.2 → inv a.2 b.2

variable {A B : World (OptionT PMF) I} {C : Type} {ψ : A.State → C} {χ : B.State → C} {inv : A.State → B.State → Prop} {ok : Batch I.Mode → Prop}
  {scheduler : ServiceView I → Option (Batch I.Mode)}

theorem Less.steps (h : Less A B ψ χ inv ok) (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) :
    ∀ (n : ℕ) (view : ServiceView I) (s : A.State) (t : B.State), inv s t →
      (A.steps scheduler adversary n view s).run none ≤ (B.steps scheduler adversary n view t).run none := by
  induction adversary with
  | stop => intro n view s t _; exact le_rfl
  | query x next ih =>
    intro n view s t hi
    simp only [World.steps, run_bind, obind_none]
    refine less_step (h.query s t hi x) (fun _ => PMF.coe_le_one _ _) fun a b ha hb e => ?_
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1]
    exact ih a.1 n _ a.2 b.2 (h.queried s t hi x a b ha hb e2)
  | sample bound next ih =>
    intro n view s t hi
    simp only [World.steps, run_bind, obind_none]
    refine less_step (ψ := id) (χ := id) (by simpa only [Option.map_id_fun, id, PMF.map_id] using h.draw bound) (fun _ => PMF.coe_le_one _ _) fun a b _ _ e => ?_
    obtain rfl : a = b := e
    exact ih a n _ s t hi
  | askPart i ask next ih =>
    intro n view s t hi
    simp only [World.steps, run_bind, obind_none]
    refine less_step (h.part s t hi i ask) (fun _ => PMF.coe_le_one _ _) fun a b ha hb e => ?_
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [← e1]
    exact ih a.1 n _ a.2 b.2 (h.parted s t hi i ask a b ha hb e2)
  | nextBatch next ih =>
    intro n view s t hi
    cases n with
    | zero => exact le_rfl
    | succ n =>
      simp only [World.steps]
      cases hv : scheduler view with
      | none => exact le_rfl
      | some bt =>
        simp only [run_bind, obind_none]
        refine less_step (h.batch s t hi bt (fits view bt hv)) (fun _ => PMF.coe_le_one _ _) fun a b ha hb e => ?_
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [← e1]
        exact ih a.1 n _ a.2 b.2 (h.batched s t hi bt (fits view bt hv) a b ha hb e2)

/-- **A aborts no more often than B.** -/
theorem Less.experiment (h : Less A B ψ χ inv ok) (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Commitment → I.Published → Adversary I) (n : ℕ) :
    (A.experiment scheduler adversary n).run none ≤ (B.experiment scheduler adversary n).run none := by
  simp only [World.experiment, run_bind, obind_none]
  refine less_step h.start (fun _ => PMF.coe_le_one _ _) fun a b ha hb e => ?_
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨e2, e3⟩ := Prod.mk.inj e2
  rw [← e1, ← e2]
  exact h.steps fits _ n _ a.2.2 b.2.2 (h.started a b ha hb e3)

/-! ## A test that leaves a mark -/

variable {W : World (OptionT PMF) I}

/-- Where the test fires the state is marked, and marks last. -/
structure Marks (t : Test W) (marked : W.State → Prop) : Prop where
  query : ∀ s x y, (W.query s x).run (some y) ≠ 0 → t.query s x y ∨ marked s → marked y.2
  batch : ∀ s x y, (W.batch s x).run (some y) ≠ 0 → t.batch s x y ∨ marked s → marked y.2
  part : ∀ s n x y, (W.part s n x).run (some y) ≠ 0 → t.part s n x y ∨ marked s → marked y.2

/-- The mass of runs that end marked. -/
def endsMarked (W : World (OptionT PMF) I) (marked : W.State → Prop) (scheduler : ServiceView I → Option (Batch I.Mode)) (adversary : Adversary I) (n : ℕ)
    (view : ServiceView I) (s : W.State) : ℝ≥0∞ := ∑' z, (traced W scheduler adversary n view s).run (some z) * if marked z.2 then 1 else 0

theorem tsum_obind (p : PMF (Option α)) (k : α → PMF (Option β)) (f : β → ℝ≥0∞) : ∑' b, obind p k (some b) * f b = ∑' a, p (some a) * ∑' b, k a (some b) * f b := by
  simp only [obind_some, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_congr fun b => by ring

variable {t : Test W} {marked : W.State → Prop}

theorem fired_step {p : PMF (Option α)} {bad : α → Prop} {c n e : α → ℝ≥0∞} (ih : ∀ a, p (some a) ≠ 0 → (if bad a then 1 else c a) ≤ n a + e a) :
    p none + ∑' a, p (some a) * (if bad a then 1 else c a) ≤ (p none + ∑' a, p (some a) * n a) + ∑' a, p (some a) * e a := by
  rw [add_assoc, ← ENNReal.tsum_add]
  gcongr with a
  rw [← mul_add]
  by_cases h0 : p (some a) = 0
  · simp [h0]
  · exact mul_le_mul' le_rfl (ih a h0)

/-- **A test that leaves a lasting mark costs at most the mass of the runs that end marked.** From a marked state a run aborts or ends marked. -/
theorem Marks.steps (h : Marks t marked) (adversary : Adversary I) : ∀ (n : ℕ) (view : ServiceView I) (s : W.State),
    ((World.tested W t).steps scheduler adversary n view s).run none ≤ (W.steps scheduler adversary n view s).run none + endsMarked W marked scheduler adversary n view s ∧
    (marked s → 1 ≤ (W.steps scheduler adversary n view s).run none + endsMarked W marked scheduler adversary n view s) := by
  have fin : ∀ (view : ServiceView I) (s : W.State), marked s →
      1 ≤ (pure view : OptionT PMF _).run none + ∑' z, (pure (view, s) : OptionT PMF (ServiceView I × W.State)).run (some z) * if marked z.2 then 1 else 0 := fun view s m => by
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (ENNReal.le_tsum (view, s))
    show 1 ≤ (PMF.pure (some (view, s))) (some (view, s)) * _
    simp [m]
  have sure : ∀ {Z : Type} {p : PMF (Option Z)} {n e : Z → ℝ≥0∞}, (∀ a, p (some a) ≠ 0 → 1 ≤ n a + e a) →
      1 ≤ (p none + ∑' a, p (some a) * n a) + ∑' a, p (some a) * e a := fun {Z p n e} ih => by
    have := fired_step (p := p) (bad := fun _ => True) (c := fun _ => 0) (n := n) (e := e) fun a ha => by simpa using ih a ha
    simp only [if_true, mul_one] at this
    rwa [add_comm (p none), tsum_some] at this
  induction adversary with
  | stop => intro n view s; exact ⟨le_self_add, fin view s⟩
  | query x next ih =>
    intro n view s
    simp only [World.steps, endsMarked, traced, run_bind, tsum_obind]
    rw [obind_none (W.query s x).run]
    refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2).2 (h.query s x a ha (.inr m))⟩
    split
    · exact (ih a.1 n _ a.2).2 (h.query s x a ha (.inl ‹_›))
    · exact (ih a.1 n _ a.2).1
  | sample bound next ih =>
    intro n view s
    simp only [World.steps, endsMarked, traced, run_bind, tsum_obind]
    rw [obind_none (W.draw bound).run]
    refine ⟨?_, fun m => sure fun a _ => (ih a n _ s).2 m⟩
    show obind (W.draw bound).run _ none ≤ _
    rw [obind_none, add_assoc, ← ENNReal.tsum_add]
    refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun a => ?_)
    rw [← mul_add]
    exact mul_le_mul' le_rfl (ih a n _ s).1
  | askPart i ask next ih =>
    intro n view s
    simp only [World.steps, endsMarked, traced, run_bind, tsum_obind]
    rw [obind_none (W.part s i ask).run]
    refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2).2 (h.part s i ask a ha (.inr m))⟩
    split
    · exact (ih a.1 n _ a.2).2 (h.part s i ask a ha (.inl ‹_›))
    · exact (ih a.1 n _ a.2).1
  | nextBatch next ih =>
    intro n view s
    cases n with
    | zero => exact ⟨le_self_add, fin view s⟩
    | succ n =>
      simp only [World.steps, endsMarked, traced]
      cases hv : scheduler view with
      | none => exact ⟨le_self_add, fin view s⟩
      | some bt =>
        simp only [Option.elim, run_bind, tsum_obind]
        rw [obind_none (W.batch s bt).run]
        refine ⟨le_trans (le_of_eq (failing_none _ _ _)) (fired_step fun a ha => ?_), fun m => sure fun a ha => (ih a.1 n _ a.2).2 (h.batch s bt a ha (.inr m))⟩
        split
        · exact (ih a.1 n _ a.2).2 (h.batch s bt a ha (.inl ‹_›))
        · exact (ih a.1 n _ a.2).1

end FlashProve.Compiler.Twin
