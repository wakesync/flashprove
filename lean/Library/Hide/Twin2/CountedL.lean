-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CountedL.lean: Hide/Twin2/Counted's «step by step» through the wrapper with links (Hide/Twin2/WithLinks), and: a world of programs with salted commitments, wrapped and
then run step by step, has the experiments of the world of laws, wrapped. Generic: no service, no prover.
-/
import Hide.Twin2.WithLinks
import Hide.Twin2.Counted
import Hide.Twin2.SealedWorld
import FaceProof.GradingLift

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin

variable {I : Interface} {LinkFile : Type}

theorem under_both {A A' B C C' D : Type} {p : PMF (Option A)} {q : PMF A'} {ψ : A → B} {π : A' → B} (h : Under (p.map (Option.map ψ)) (q.map π))
    (f : A → C) (g : C → D) (f' : A' → C') (g' : C' → D) (k : B → D) (e : ∀ a, g (f a) = k (ψ a)) (e' : ∀ a, g' (f' a) = k (π a)) :
    Under ((p.map (Option.map f)).map (Option.map g)) ((q.map f').map g') := by
  have : (q.map f').map g' = (q.map π).map k := by
    rw [PMF.map_comp, PMF.map_comp]; exact congrArg (PMF.map · q) (funext e')
  rw [this]; exact under_step h f g k e

section lifts
variable {below : World (OptionT PMF) I} {inv : ℕ → below.State → Prop} {ok : Batch I.Mode → Prop} {link : below.State → ℕ → OptionT PMF (LinkFile × below.State)}
  (budget : LinkBudget)

theorem queried_withLinks (h : ∀ n s, inv n s → ∀ input x, (below.query s input).run (some x) ≠ 0 → inv n x.2) (n : ℕ) (s : List Served × below.State) (hs : inv n s.2)
    (input x) (hx : ((below.withLinks link budget).query s input).run (some x) ≠ 0) : inv n x.2.2 := by
  have hx : (below.query s.2 input >>= fun a => pure (a.1, s.1, a.2)).run (some x) ≠ 0 := hx
  rw [run_then] at hx
  obtain ⟨y, hy, rfl⟩ := map_support hx
  exact h n s.2 hs input y hy

theorem batched_withLinks (h : ∀ n s, inv (n + 1) s → ∀ b, ok b → ∀ x, (below.batch s b).run (some x) ≠ 0 → inv n x.2) (mono : ∀ n s, inv (n + 1) s → inv n s)
    (linked : ∀ n s number x, inv (n + 1) s → (link s number).run (some x) ≠ 0 → inv n x.2) (n : ℕ) (s : List Served × below.State) (hs : inv (n + 1) s.2)
    (b) (hb : okWithLinks ok b) (x) (hx : ((below.withLinks link budget).batch s b).run (some x) ≠ 0) : inv n x.2.2 := by
  obtain ⟨move, members⟩ := b
  by_cases allowed : budget.Allows s.1 move
  · cases move with
    | none =>
      rw [run_link below link budget s members allowed] at hx
      obtain ⟨y, hy, rfl⟩ := map_support hx
      exact linked n s.2 _ y hs hy
    | some mode =>
      rw [run_batch below link budget s members allowed] at hx
      obtain ⟨y, hy, rfl⟩ := map_support hx
      exact h n s.2 hs _ (hb mode rfl) y hy
  · rw [withLinks_refused below link budget s members allowed] at hx
    obtain rfl := Option.some.inj (pure_mass hx)
    exact mono n _ hs

theorem parted_withLinks (h : ∀ n s, inv n s → ∀ i ask x, (below.part s i ask).run (some x) ≠ 0 → inv n x.2) (n : ℕ) (s : List Served × below.State) (hs : inv n s.2)
    (i ask x) (hx : ((below.withLinks link budget).part s i ask).run (some x) ≠ 0) : inv n x.2.2 := by
  cases c : batchAt s.1 i with
  | none =>
    rw [withLinks_part_none below link budget s c] at hx
    obtain rfl := Option.some.inj (pure_mass hx)
    exact hs
  | some batch =>
    rw [run_part below link budget s c] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h n s.2 hs batch ask y hy

/-- Under, with two maps of states, goes through the wrapper. A link or a refusal uses up a turn. -/
theorem stepsUnder_withLinks {above : World PMF I} {M : Type} {φ : below.State → M} {π : above.State → M} {live : Prop}
    (h : StepsUnder below above φ π inv ok live) (mono : ∀ n s, inv (n + 1) s → inv n s) {link' : above.State → ℕ → PMF (LinkFile × above.State)}
    (under : ∀ n s t number, inv (n + 1) s → φ s = π t →
      Under ((link s number).run.map (Option.map fun x => (x.1, φ x.2))) ((link' t number).map fun x => (x.1, π x.2)))
    (linked : ∀ n s number x, inv (n + 1) s → (link s number).run (some x) ≠ 0 → inv n x.2) :
    StepsUnder (below.withLinks link budget) (above.withLinks link' budget) (fun s => (s.1, φ s.2)) (fun t => (t.1, π t.2)) (fun n s => inv n s.2) (okWithLinks ok) live where
  draw := h.draw
  query n s t hs e input := by
    obtain ⟨turns, s⟩ := s
    obtain ⟨turns', t⟩ := t
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    show Under ((below.query s input >>= fun a => pure _).run.map _) ((above.query t input >>= fun a => pure _).map _)
    rw [run_then, pmf_then]
    exact under_both (h.query n s t hs e input) _ _ _ _ (fun x => (x.1, turns, x.2)) (fun _ => rfl) fun _ => rfl
  queried := queried_withLinks budget h.queried
  batch n s t hs e b hb := by
    obtain ⟨turns, s⟩ := s
    obtain ⟨turns', t⟩ := t
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows turns move
    · cases move with
      | none =>
        rw [run_link below link budget (turns, s) members allowed, law_link above link' budget (turns, t) members allowed]
        exact under_both (under n s t _ hs e) _ _ _ _
          (fun x => ((none, some (.inr x.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), turns ++ [.link], x.2)) (fun _ => rfl) fun _ => rfl
      | some mode =>
        rw [run_batch below link budget (turns, s) members allowed, law_batch above link' budget (turns, t) members allowed]
        exact under_both (h.batch n s t hs e _ (hb mode rfl)) _ _ _ _
          (fun x => ((some mode, some (.inl x.1.2.1), x.1.2.2.map fun own => (own.1, some own.2)), turns ++ [.batch], x.2)) (fun _ => rfl) fun _ => rfl
    · rw [withLinks_refused below link budget (turns, s) members allowed, withLinks_refused above link' budget (turns, t) members allowed]
      show Under ((PMF.pure (some _)).map _) ((PMF.pure _).map _)
      rw [PMF.pure_map, PMF.pure_map]
      simp only [Option.map_some, e]
      exact Under.pure _
  batched := batched_withLinks budget h.batched mono linked
  part lv n s t hs e i ask := by
    obtain ⟨turns, s⟩ := s
    obtain ⟨turns', t⟩ := t
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    cases c : batchAt turns i with
    | none =>
      rw [withLinks_part_none below link budget (turns, s) c, withLinks_part_none above link' budget (turns, t) c]
      show Under ((PMF.pure (some _)).map _) ((PMF.pure _).map _)
      rw [PMF.pure_map, PMF.pure_map]
      simp only [Option.map_some, e]
      exact Under.pure _
    | some batch =>
      rw [run_part below link budget (turns, s) c, law_part above link' budget (turns, t) c]
      exact under_both (h.part lv n s t hs e batch ask) _ _ _ _ (fun x => (x.1, turns, x.2)) (fun _ => rfl) fun _ => rfl
  parted lv := parted_withLinks budget (h.parted lv)

/-- The same under a world that may abort. -/
theorem stepsUnderA_withLinks {above : World (OptionT PMF) I} {φ : below.State → above.State} {live : Prop}
    (h : StepsUnderA below above φ inv ok live) (mono : ∀ n s, inv (n + 1) s → inv n s) {link' : above.State → ℕ → OptionT PMF (LinkFile × above.State)}
    (under : ∀ n s number, inv (n + 1) s → UnderA ((link s number).run.map (Option.map fun x => (x.1, φ x.2))) (link' (φ s) number).run)
    (linked : ∀ n s number x, inv (n + 1) s → (link s number).run (some x) ≠ 0 → inv n x.2) :
    StepsUnderA (below.withLinks link budget) (above.withLinks link' budget) (fun s => (s.1, φ s.2)) (fun n s => inv n s.2) (okWithLinks ok) live where
  draw := h.draw
  query n s hs input := by
    show UnderA ((below.query s.2 input >>= fun a => pure _).run.map _) (above.query (φ s.2) input >>= fun a => pure _).run
    rw [run_then, run_then]
    exact underA_step (h.query n s.2 hs input) _ _ _ fun _ => rfl
  queried := queried_withLinks budget h.queried
  batch n s hs b hb := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link below link budget s members allowed, run_link above link' budget (s.1, φ s.2) members allowed]
        exact underA_step (under n s.2 _ hs) _ _ _ fun _ => rfl
      | some mode =>
        rw [run_batch below link budget s members allowed, run_batch above link' budget (s.1, φ s.2) members allowed]
        exact underA_step (h.batch n s.2 hs _ (hb mode rfl)) _ _ _ fun _ => rfl
    · rw [withLinks_refused below link budget s members allowed, withLinks_refused above link' budget (s.1, φ s.2) members allowed]
      show UnderA ((PMF.pure (some _)).map _) (PMF.pure (some _))
      rw [PMF.pure_map]; exact UnderA.refl _
  batched := batched_withLinks budget h.batched mono linked
  part lv n s hs i ask := by
    cases c : batchAt s.1 i with
    | none =>
      rw [withLinks_part_none below link budget s c, withLinks_part_none above link' budget (s.1, φ s.2) c]
      show UnderA ((PMF.pure (some _)).map _) (PMF.pure (some _))
      rw [PMF.pure_map]; exact UnderA.refl _
    | some batch =>
      rw [run_part below link budget s c, run_part above link' budget (s.1, φ s.2) c]
      exact underA_step (h.part lv n s.2 hs batch ask) _ _ _ fun _ => rfl
  parted lv := parted_withLinks budget (h.parted lv)

end lifts

/-! ## The wrapper and the runs -/

variable {ι S Θ : Type} {J : ∀ α : Type, G ι S α → Θ → PMF (α × Θ)}

/-- A link's program, run from the state that the steps before have left. -/
def ranLink (W : World (OptionT (G ι S)) I) (link : W.State → ℕ → OptionT (G ι S) (LinkFile × W.State)) (J : ∀ α : Type, G ι S α → Θ → PMF (α × Θ))
    (s : W.State × Θ) (number : ℕ) : OptionT PMF (LinkFile × W.State × Θ) :=
  OptionT.mk ((J _ (link s.1 number).run s.2).map fun z => z.1.map fun r => (r.1, r.2, z.2))

theorem ran_then (runs : Runner J) {A B : Type} (x : OptionT (G ι S) A) (f : A → B) (θ : Θ) :
    J _ (x >>= fun a => pure (f a)).run θ = (J _ x.run θ).map fun z => (z.1.map f, z.2) := by
  rw [runG_bind, runs.bind, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun z => ?_)
  obtain ⟨o, θ'⟩ := z
  cases o <;> exact runs.done _ _

/-- One step, run and then wrapped, or wrapped and then run. -/
theorem ran_step (runs : Runner J) {A B C D E : Type} (x : OptionT (G ι S) A) (θ : Θ) (f : A → B) (g : B → Θ → C) (h : C → E) (f' : A → Θ → D) (g' : D → E)
    (e : ∀ a θ', h (g (f a) θ') = g' (f' a θ')) :
    (((J _ x.run θ).map fun z => z.1.map fun r => f' r z.2).map (Option.map g')) =
      ((J _ (x >>= fun a => pure (f a)).run θ).map fun z => z.1.map fun r => g r z.2).map (Option.map h) := by
  rw [ran_then runs, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun z => ?_)
  obtain ⟨o, θ'⟩ := z
  cases o with
  | none => rfl
  | some a => exact congrArg some (e a θ').symm

theorem ran_pair (runs : Runner J) {A A' B B' E : Type} (x : OptionT (G ι S) (A × A')) (θ : Θ) (f : A × A' → B × B') (h : B × B' × Θ → E) (g' : A × A' × Θ → E)
    (e : ∀ a θ', h ((f a).1, (f a).2, θ') = g' (a.1, a.2, θ')) :
    (((J _ x.run θ).map fun z => z.1.map fun r => (r.1, r.2, z.2)).map (Option.map g')) =
      ((J _ (x >>= fun a => pure (f a)).run θ).map fun z => z.1.map fun r => (r.1, r.2, z.2)).map (Option.map h) :=
  ran_step runs x θ f (fun r θ => (r.1, r.2, θ)) h (fun r θ => (r.1, r.2, θ)) g' e

theorem ran_pure (runs : Runner J) {B B' E : Type} (b : B × B') (θ : Θ) (h : B × B' × Θ → E) :
    ((J _ (pure b : OptionT (G ι S) (B × B')).run θ).map fun z => z.1.map fun r => (r.1, r.2, z.2)).map (Option.map h) = PMF.pure (some (h (b.1, b.2, θ))) := by
  rw [show (pure b : OptionT (G ι S) (B × B')).run = G.done (some b) from rfl, runs.done, PMF.pure_map, PMF.pure_map]
  rfl

/-- **Wrapped and run, or run and wrapped.** -/
theorem ran_withLinks (runs : Runner J) (W : World (OptionT (G ι S)) I) (link : W.State → ℕ → OptionT (G ι S) (LinkFile × W.State)) (budget : LinkBudget) (θ₀ : Θ)
    (scheduler adversary) (count : ℕ) :
    (ranWorld (W.withLinks link budget) J θ₀).experiment scheduler adversary count =
      ((ranWorld W J θ₀).withLinks (ranLink W link J) budget).experiment scheduler adversary count := by
  refine FlashProve.Grading.experiment_along ((ranWorld W J θ₀).withLinks (ranLink W link J) budget) (ranWorld (W.withLinks link budget) J θ₀)
    (fun s => (s.1.1, s.1.2, s.2)) ?_ ?_ (fun _ => rfl) ?_ scheduler ?_ adversary count
  · refine OptionT.ext ?_
    rw [map_run]
    refine (run_then _ _).trans ?_
    exact ran_step runs W.start θ₀ (fun a => (a.1, a.2.1, ([] : List Served), a.2.2)) (fun x θ => (x.1, x.2.1, x.2.2, θ)) _ (fun x θ => (x.1, x.2.1, x.2.2, θ)) _ fun _ _ => rfl
  · rintro ⟨⟨turns, s⟩, θ⟩ x
    refine OptionT.ext ?_
    rw [map_run]
    refine (run_then _ _).trans ?_
    exact ran_pair runs (W.query s x) θ _ _ _ fun _ _ => rfl
  · rintro ⟨⟨turns, s⟩, θ⟩ i ask
    refine OptionT.ext ?_
    rw [map_run]
    show _ = ((J _ ((W.withLinks link budget).part (turns, s) i ask).run θ).map _).map _
    cases c : batchAt turns i with
    | none =>
      rw [withLinks_part_none (ranWorld W J θ₀) (ranLink W link J) budget (turns, s, θ) c, withLinks_part_none W link budget (turns, s) c]
      refine Eq.trans ?_ (ran_pure runs _ θ _).symm
      rfl
    | some batch =>
      rw [run_part (ranWorld W J θ₀) (ranLink W link J) budget (turns, s, θ) c, withLinks_part W link budget (turns, s) c]
      exact ran_pair runs (W.part s batch ask) θ _ _ _ fun _ _ => rfl
  · rintro - ⟨move, members⟩ - ⟨⟨turns, s⟩, θ⟩
    refine OptionT.ext ?_
    rw [map_run]
    show _ = ((J _ ((W.withLinks link budget).batch (turns, s) ⟨move, members⟩).run θ).map _).map _
    by_cases allowed : budget.Allows turns move
    · cases move with
      | none =>
        rw [run_link (ranWorld W J θ₀) (ranLink W link J) budget (turns, s, θ) members allowed, withLinks_link W link budget (turns, s) members allowed]
        exact ran_pair runs (link s _) θ _ _ _ fun _ _ => rfl
      | some mode =>
        rw [run_batch (ranWorld W J θ₀) (ranLink W link J) budget (turns, s, θ) members allowed, withLinks_batch W link budget (turns, s) members allowed]
        exact ran_pair runs (W.batch s _) θ _ _ _ fun _ _ => rfl
    · rw [withLinks_refused (ranWorld W J θ₀) (ranLink W link J) budget (turns, s, θ) members allowed, withLinks_refused W link budget (turns, s) members allowed]
      refine Eq.trans ?_ (ran_pure runs _ θ _).symm
      rfl

end FlashProve.Compiler.Twin2.Seals
