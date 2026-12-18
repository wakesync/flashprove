-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LessL.lean: the comparisons of aborts through the wrapper for links: Less, tests that read states alone, marked worlds. About definitions, not programs.
-/
import Hide.Twin2.WithLinks
import Hide.Twin2.GhostL
import Hide.Twin2.LooseI
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {I : Interface} {LinkFile : Type}

theorem underA_two {A B C D E F : Type} {p : PMF (Option A)} {q : PMF (Option B)} {χ : A → C} {ψ : B → C} (h : UnderA (p.map (Option.map χ)) (q.map (Option.map ψ)))
    (f : A → D) (g : D → F) (f' : B → E) (g' : E → F) (k : C → F) (e : ∀ a, g (f a) = k (χ a)) (e' : ∀ b, g' (f' b) = k (ψ b)) :
    UnderA ((p.map (Option.map f)).map (Option.map g)) ((q.map (Option.map f')).map (Option.map g')) := by
  rw [maps_eq p e, maps_eq q e']
  exact UnderA.map h k

theorem run_start (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) :
    (W.withLinks link budget).start.run = W.start.run.map (Option.map fun x => (x.1, x.2.1, [], x.2.2)) := run_then _ _

theorem run_question (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State) (x : BitString) :
    ((W.withLinks link budget).query s x).run = (W.query s.2 x).run.map (Option.map fun y => (y.1, s.1, y.2)) := run_then _ _

theorem run_refused (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State)
    (members) {move : Option I.Mode} (h : ¬ budget.Allows s.1 move) : ((W.withLinks link budget).batch s ⟨move, members⟩).run =
      PMF.pure (some ((move, none, (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.refused], s.2)) :=
  congrArg OptionT.run (withLinks_refused W link budget s members h)

theorem run_part_none (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State)
    {turn : ℕ} (h : batchAt s.1 turn = none) (ask : I.Ask) : ((W.withLinks link budget).part s turn ask).run = PMF.pure (some (none, s)) :=
  congrArg OptionT.run (withLinks_part_none W link budget s h ask)

section less
variable {A B : World (OptionT PMF) I} {C : Type} {ψ : A.State → C} {χ : B.State → C} {inv : A.State → B.State → Prop} {ok : Batch I.Mode → Prop}

/-- **Less goes through the wrapper**, given the link's step. -/
theorem less_withLinks (h : Less A B ψ χ inv ok) (seen : ∀ s t, inv s t → ψ s = χ t) {la : A.State → ℕ → OptionT PMF (LinkFile × A.State)} {lb : B.State → ℕ → OptionT PMF (LinkFile × B.State)}
    (budget : LinkBudget)
    (link : ∀ s t, inv s t → ∀ n, 1 ≤ n → n ≤ budget.links → UnderA ((lb t n).run.map (Option.map fun y => (y.1, χ y.2))) ((la s n).run.map (Option.map fun y => (y.1, ψ y.2))))
    (linked : ∀ s t, inv s t → ∀ n, 1 ≤ n → n ≤ budget.links → ∀ a b, (la s n).run (some a) ≠ 0 → (lb t n).run (some b) ≠ 0 → ψ a.2 = χ b.2 → inv a.2 b.2) :
    Less (A.withLinks la budget) (B.withLinks lb budget) (fun s => (s.1, ψ s.2)) (fun s => (s.1, χ s.2)) (fun s t => s.1 = t.1 ∧ inv s.2 t.2) (okWithLinks ok) where
  start := by
    rw [run_start, run_start]
    exact underA_two h.start _ _ _ _ (fun z => (z.1, z.2.1, ([] : List Served), z.2.2)) (fun _ => rfl) fun _ => rfl
  started x y hx hy e := by
    rw [run_start] at hx hy
    obtain ⟨a, ha, rfl⟩ := map_support hx
    obtain ⟨b, hb, rfl⟩ := map_support hy
    exact ⟨rfl, h.started a b ha hb (Prod.mk.inj e).2⟩
  draw := h.draw
  query s t hi x := by
    rw [run_question, run_question, hi.1]
    exact underA_two (h.query _ _ hi.2 x) _ _ _ _ (fun z => (z.1, t.1, z.2)) (fun _ => rfl) fun _ => rfl
  queried s t hi x a b ha hb e := by
    rw [run_question] at ha hb
    obtain ⟨a', ha', rfl⟩ := map_support ha
    obtain ⟨b', hb', rfl⟩ := map_support hb
    exact ⟨hi.1, h.queried _ _ hi.2 x a' b' ha' hb' (Prod.mk.inj e).2⟩
  batch s t hi := fun ⟨move, members⟩ okb => by
    by_cases allow : budget.Allows s.1 move
    · have allow' : budget.Allows t.1 move := hi.1 ▸ allow
      cases move with
      | none =>
        rw [run_link A la budget s members allow, run_link B lb budget t members allow', hi.1]
        exact underA_two (link _ _ hi.2 _ (link_range allow').1 (link_range allow').2) _ _ _ _
          (fun z => ((none, some (.inr z.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), t.1 ++ [Served.link], z.2)) (fun _ => rfl) fun _ => rfl
      | some mode =>
        rw [run_batch A la budget s members allow, run_batch B lb budget t members allow', hi.1]
        exact underA_two (h.batch _ _ hi.2 _ (okb mode rfl)) _ _ _ _
          (fun z => ((some mode, some (.inl z.1.2.1), z.1.2.2.map fun own => (own.1, some own.2)), t.1 ++ [Served.batch], z.2)) (fun _ => rfl) fun _ => rfl
    · rw [run_refused A la budget s members allow, run_refused B lb budget t members (hi.1 ▸ allow)]
      refine le_of_eq_underA ((PMF.pure_map _ _).trans (Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm))
      exact congrArg some (Prod.ext rfl (Prod.ext (congrArg (· ++ [Served.refused]) hi.1.symm) (seen _ _ hi.2).symm))
  batched s t hi := fun ⟨move, members⟩ okb a b ha hb e => by
    refine ⟨(Prod.mk.inj e).1, ?_⟩
    by_cases allow : budget.Allows s.1 move
    · have allow' : budget.Allows t.1 move := hi.1 ▸ allow
      cases move with
      | none =>
        rw [run_link A la budget s members allow] at ha
        rw [run_link B lb budget t members allow', ← hi.1] at hb
        obtain ⟨a', ha', rfl⟩ := map_support ha
        obtain ⟨b', hb', rfl⟩ := map_support hb
        exact linked _ _ hi.2 _ (link_range allow).1 (link_range allow).2 a' b' ha' hb' (Prod.mk.inj e).2
      | some mode =>
        rw [run_batch A la budget s members allow] at ha
        rw [run_batch B lb budget t members allow'] at hb
        obtain ⟨a', ha', rfl⟩ := map_support ha
        obtain ⟨b', hb', rfl⟩ := map_support hb
        exact h.batched _ _ hi.2 _ (okb mode rfl) a' b' ha' hb' (Prod.mk.inj e).2
    · rw [run_refused A la budget s members allow] at ha
      rw [run_refused B lb budget t members (hi.1 ▸ allow)] at hb
      obtain rfl := Option.some.inj (pure_mass ha)
      obtain rfl := Option.some.inj (pure_mass hb)
      exact hi.2
  part s t hi n ask := by
    cases at_ : batchAt s.1 n with
    | none =>
      rw [run_part_none A la budget s at_, run_part_none B lb budget t (hi.1 ▸ at_)]
      refine le_of_eq_underA ((PMF.pure_map _ _).trans (Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm))
      exact congrArg some (Prod.ext rfl (Prod.ext hi.1.symm (seen _ _ hi.2).symm))
    | some b =>
      rw [run_part A la budget s at_, run_part B lb budget t (hi.1 ▸ at_), hi.1]
      exact underA_two (h.part _ _ hi.2 b ask) _ _ _ _ (fun z => (z.1, t.1, z.2)) (fun _ => rfl) fun _ => rfl
  parted s t hi n ask a b ha hb e := by
    refine ⟨(Prod.mk.inj e).1, ?_⟩
    cases at_ : batchAt s.1 n with
    | none =>
      rw [run_part_none A la budget s at_] at ha
      rw [run_part_none B lb budget t (hi.1 ▸ at_)] at hb
      obtain rfl := Option.some.inj (pure_mass ha)
      obtain rfl := Option.some.inj (pure_mass hb)
      exact hi.2
    | some k =>
      rw [run_part A la budget s at_] at ha
      rw [run_part B lb budget t (hi.1 ▸ at_)] at hb
      obtain ⟨a', ha', rfl⟩ := map_support ha
      obtain ⟨b', hb', rfl⟩ := map_support hb
      exact h.parted _ _ hi.2 k ask a' b' ha' hb' (Prod.mk.inj e).2

end less

/-! ## Tests that read states alone -/

/-- Tests on the state before and after a step. -/
structure Watch (S : Type) where
  start : S → Prop
  query : S → S → Prop
  file : S → S → Prop

noncomputable def Watch.test (W : World (OptionT PMF) I) (w : Watch W.State) : Test W where
  start y := w.start y.2.2
  query s _ y := w.query s y.2
  batch s _ y := w.file s y.2

/-- The same with links: a link is watched as a batch is, a refused turn isn't. -/
noncomputable def Watch.linked (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (w : Watch W.State) : Test (W.withLinks link budget) where
  start y := w.start y.2.2.2
  query s _ y := w.query s.2 y.2.2
  batch s b y := budget.Allows s.1 b.mode ∧ w.file s.2 y.2.2

theorem failing_map {X Y : Type} (p : PMF (Option X)) (f : X → Y) (bad : Y → Prop) (bad' : X → Prop) (e : ∀ x, bad (f x) ↔ bad' x) :
    failing bad (p.map (Option.map f)) = (failing bad' p).map (Option.map f) := by
  unfold failing
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · p) (funext fun o => ?_)
  cases o with
  | none => rfl
  | some x => by_cases h : bad' x <;> simp [h, e]

theorem failing_idle {X : Type} (p : PMF (Option X)) (bad : X → Prop) (no : ∀ x, ¬ bad x) : failing bad p = p := by
  unfold failing
  refine (congrArg (PMF.map · p) (funext fun o => ?_)).trans (PMF.map_id p)
  cases o <;> simp [no]

/-- **Watching the world with links is adding watched links to the watched world.** -/
theorem tested_withLinks (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (w : Watch W.State) :
    World.tested _ (w.linked W link budget) = (World.tested W (w.test W)).withLinks (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget := by
  unfold World.tested
  refine congr (congr (congr (congr (congrArg (World.mk (List Served × W.State)) ?_) rfl) (funext₂ fun s x => ?_)) (funext₂ fun s ⟨move, members⟩ => ?_)) (funext₃ fun s n ask => ?_)
  · exact (congrArg (failing _) (run_start W link budget)).trans ((failing_map _ _ _ _ fun _ => Iff.rfl).trans (run_then _ _).symm)
  · exact (congrArg (failing _) (run_question W link budget s x)).trans ((failing_map _ _ _ _ fun _ => Iff.rfl).trans (run_then _ _).symm)
  · by_cases allow : budget.Allows s.1 move
    · cases move with
      | none =>
        refine (congrArg (failing _) (run_link W link budget s members allow)).trans (Eq.trans ?_ (run_link (World.tested W (w.test W)) (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget s members allow).symm)
        exact failing_map _ _ _ _ fun _ => and_iff_right allow
      | some mode =>
        refine (congrArg (failing _) (run_batch W link budget s members allow)).trans (Eq.trans ?_ (run_batch (World.tested W (w.test W)) (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget s members allow).symm)
        exact failing_map _ _ _ _ fun _ => and_iff_right allow
    · exact (failing_idle _ _ fun _ h => allow h.1).trans ((run_refused W link budget s members allow).trans
        (run_refused (World.tested W (w.test W)) (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget s members allow).symm)
  · refine (failing_idle _ _ fun _ h => h).trans ?_
    obtain at_ | ⟨b, at_⟩ := Option.eq_none_or_eq_some (batchAt s.1 n)
    · exact (run_part_none W link budget s at_ ask).trans
        (run_part_none (World.tested W (w.test W)) (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget s at_ ask).symm
    · exact (run_part W link budget s at_ ask).trans ((congrArg (PMF.map _) (failing_idle _ _ fun _ h => h).symm).trans
        (run_part (World.tested W (w.test W)) (fun s n => OptionT.mk (failing (fun y => w.file s y.2) (link s n).run)) budget s at_ ask).symm)

/-! ## Marked worlds with links -/

/-- A marked world with links: a link may abort, ask and hide as a batch does; a refused turn does nothing. -/
def markedWithLinks (W : Marked I) (link : W.State → ℕ → PMF (Option ((LinkFile × W.State) × List BitString × Set BitString))) (budget : LinkBudget) : Marked (I.withLinks LinkFile) where
  State := List Served × W.State
  start := W.start.map (Option.map fun x => ((x.1.1, x.1.2.1, [], x.1.2.2), x.2))
  query s x := (W.query s.2 x).map fun y => (y.1, s.1, y.2)
  batch s b := if budget.Allows s.1 b.mode then match b.mode with
      | none => (link s.2 (s.1.count .link + 1)).map (Option.map fun y => (((none, some (.inr y.1.1), b.corrupted.map (·, none)), s.1 ++ [.link], y.1.2), y.2))
      | some mode => (W.batch s.2 ⟨mode, b.members⟩).map (Option.map fun y => (((some mode, some (.inl y.1.1.2.1), y.1.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], y.1.2), y.2))
    else PMF.pure (some (((b.mode, none, b.corrupted.map (·, none)), s.1 ++ [.refused], s.2), [], ∅))
  part s turn ask := (batchAt s.1 turn).elim (PMF.pure (none, s)) fun batch => (W.part s.2 batch ask).map fun y => (y.1, s.1, y.2)

section marked
variable (W : Marked I) (link : W.State → ℕ → PMF (Option ((LinkFile × W.State) × List BitString × Set BitString))) (budget : LinkBudget)

theorem marked_link (s : List Served × W.State) (members) (h : budget.Allows s.1 (none : Option I.Mode)) : (markedWithLinks W link budget).batch s ⟨none, members⟩ =
    (link s.2 (s.1.count .link + 1)).map (Option.map fun y =>
      (((none, some (.inr y.1.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.link], y.1.2), y.2)) := if_pos h

theorem marked_batch (s : List Served × W.State) (members) {mode : I.Mode} (h : budget.Allows s.1 (some mode)) : (markedWithLinks W link budget).batch s ⟨some mode, members⟩ =
    (W.batch s.2 ⟨mode, members⟩).map (Option.map fun y =>
      (((some mode, some (.inl y.1.1.2.1), y.1.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [.batch], y.1.2), y.2)) := if_pos h

theorem marked_refused (s : List Served × W.State) (members) {move : Option I.Mode} (h : ¬ budget.Allows s.1 move) : (markedWithLinks W link budget).batch s ⟨move, members⟩ =
    PMF.pure (some (((move, none, (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [.refused], s.2), [], ∅)) := if_neg h

theorem three_maps {X A B A' B' Z : Type} (p : PMF X) {f₁ : X → A} {f₂ : A → B} {f₃ : B → Z} {g₁ : X → A'} {g₂ : A' → B'} {g₃ : B' → Z}
    (h : ∀ x, f₃ (f₂ (f₁ x)) = g₃ (g₂ (g₁ x))) : ((p.map f₁).map f₂).map f₃ = ((p.map g₁).map g₂).map g₃ := by
  simp only [PMF.map_comp]
  exact congrArg (PMF.map · p) (funext h)

/-- The marked world's world with haunted links aborts no more often than the world of the marked world with links. -/
theorem less_markedWithLinks : Less (W.world.withLinks (fun s n => OptionT.mk ((link s.1 n).map (haunt s.2))) budget) (markedWithLinks W link budget).world
    (fun s => ((s.1, s.2.1), s.2.2)) id (fun s t => t = ((s.1, s.2.1), s.2.2)) fun _ => True where
  start := by
    rw [run_start]
    refine le_of_eq_underA ?_
    show ((W.start.map _).map _).map _ = ((W.start.map _).map _).map _
    exact three_maps _ fun o => by cases o <;> rfl
  started _ _ _ _ e := e.symm
  draw _ := fun _ => le_rfl
  query s t hi x := by
    subst hi
    rw [run_question]
    refine le_of_eq_underA ?_
    show PMF.map _ (if x ∈ s.2.2 then PMF.pure none else ((W.query s.2.1 x).map _).map _) = PMF.map _ (PMF.map _ (if x ∈ s.2.2 then PMF.pure none else (W.query s.2.1 x).map _))
    split
    · refine (PMF.pure_map _ _).trans (Eq.symm ?_)
      exact (congrArg (PMF.map _) (PMF.pure_map _ none)).trans (PMF.pure_map _ none)
    · exact three_maps _ fun _ => rfl
  queried _ _ _ _ _ _ _ _ e := e.symm
  batch s t hi := fun ⟨move, members⟩ _ => by
    subst hi
    refine le_of_eq_underA ?_
    show (((markedWithLinks W link budget).batch (s.1, s.2.1) ⟨move, members⟩).map (haunt s.2.2)).map _ = _
    by_cases allow : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [marked_link W link budget (s.1, s.2.1) members allow, run_link W.world _ budget s members allow]
        refine three_maps _ fun o => ?_
        cases o with
        | none => rfl
        | some y =>
          show Option.map _ (if ∃ input ∈ y.2.1, input ∈ s.2.2 then none else _) = Option.map _ (Option.map _ (if ∃ input ∈ y.2.1, input ∈ s.2.2 then none else _))
          by_cases hit : ∃ input ∈ y.2.1, input ∈ s.2.2
          · rw [if_pos hit, if_pos hit]; rfl
          · rw [if_neg hit, if_neg hit]; rfl
      | some mode =>
        rw [marked_batch W link budget (s.1, s.2.1) members allow, run_batch W.world _ budget s members allow]
        refine three_maps _ fun o => ?_
        cases o with
        | none => rfl
        | some y =>
          show Option.map _ (if ∃ input ∈ y.2.1, input ∈ s.2.2 then none else _) = Option.map _ (Option.map _ (if ∃ input ∈ y.2.1, input ∈ s.2.2 then none else _))
          by_cases hit : ∃ input ∈ y.2.1, input ∈ s.2.2
          · rw [if_pos hit, if_pos hit]; rfl
          · rw [if_neg hit, if_neg hit]; rfl
    · rw [marked_refused W link budget (s.1, s.2.1) members allow, run_refused W.world _ budget s members allow]
      refine (congrArg (PMF.map _) (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans (Eq.trans (congrArg PMF.pure ?_) (PMF.pure_map _ _).symm))
      show Option.map _ (if ∃ input ∈ ([] : List BitString), input ∈ s.2.2 then none else some (_, _, s.2.2 ∪ ∅)) = _
      rw [if_neg (by simp), Set.union_empty]
      rfl
  batched _ _ _ _ _ _ _ _ _ e := e.symm
  part s t hi n ask := by
    subst hi
    refine le_of_eq_underA ?_
    show ((((batchAt s.1 n).elim (PMF.pure (none, (s.1, s.2.1))) fun batch => (W.part s.2.1 batch ask).map fun y => (y.1, s.1, y.2)).map _).map _) = _
    cases at_ : batchAt s.1 n with
    | none =>
      rw [run_part_none W.world _ budget s at_]
      refine (congrArg (PMF.map _) (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans (Eq.symm ?_))
      exact PMF.pure_map _ (some (none, s))
    | some b =>
      rw [run_part W.world _ budget s at_]
      exact three_maps _ fun _ => rfl
  parted _ _ _ _ _ _ _ _ _ e := e.symm

theorem emits_map {A A' : Type} {law : PMF (Option (A × List BitString × Set BitString))} {each : ℕ} {ε δ : ℝ≥0∞} (h : Emits law each ε δ) (f : A → A') :
    Emits (law.map (Option.map fun y => (f y.1, y.2))) each ε δ where
  abort := (map_none _ _).trans_le h.abort
  guess g := by
    refine le_trans (le_of_eq ?_) (h.guess (g ∘ f))
    have e := tsum_map_some law (fun y => (f y.1, y.2)) fun x => if g x.1 ∈ x.2.2 then 1 else 0
    simpa only [mul_ite, mul_one, mul_zero, Function.comp] using e
  asked x hx := by obtain ⟨y, hy, rfl⟩ := map_support hx; exact h.asked y hy

variable {W link budget} {inv : ℕ → W.State → Prop} {ok : Batch I.Mode → Prop} {each grow each' grow' t₀ : ℕ} {δ₀ ε δ ε' δ' : ℝ≥0∞}

/-- **The bounds with links**, from those without and a link's. -/
theorem kinds_of (h : W.Counted (fun _ t s => inv t s) ok each grow t₀ δ₀ ε δ) (mono : ∀ t u s, t ≤ u → inv t s → inv u s) (le : each' ≤ grow')
    (emits : ∀ t s n, inv t s → 1 ≤ n → n ≤ budget.links → Emits (link s n) each' ε' (δ + δ' + t * ε'))
    (linked : ∀ t s n x, inv t s → 1 ≤ n → n ≤ budget.links → link s n (some x) ≠ 0 → inv (t + grow') x.1.2) :
    (markedWithLinks W link budget).Kinds (fun _ k t s => inv t s.2 ∧ budget.links ≤ s.1.count .link + k) (okWithLinks ok) each grow each' grow' budget.links t₀ δ₀ ε δ ε' δ' where
  start := (map_none _ _).trans_le h.start
  dark x hx := by obtain ⟨y, hy, rfl⟩ := map_support hx; exact h.dark y hy
  started n x hx := by obtain ⟨y, hy, rfl⟩ := map_support hx; exact ⟨h.started n y hy, Nat.le_add_left _ _⟩
  queried n k t s input x hs hx := by
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show x ∈ ((W.query s.2 input).map _).support from hx)
    exact ⟨h.queried n t _ input y hs.1 hy, hs.2⟩
  parted n k t s b ask x hs hx := by
    have hx : ((batchAt s.1 b).elim (PMF.pure (none, s)) fun batch => (W.part s.2 batch ask).map fun y => (y.1, s.1, y.2)) x ≠ 0 := hx
    cases at_ : batchAt s.1 b with
    | none => rw [at_] at hx; obtain rfl := pure_mass hx; exact hs
    | some c =>
      rw [at_] at hx
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show x ∈ ((W.part s.2 c ask).map _).support from hx)
      exact ⟨h.parted n t _ c ask y hs.1 hy, hs.2⟩
  batch n k t s := fun ⟨move, members⟩ hs okb => by
    by_cases allow : budget.Allows s.1 move
    · cases move with
      | none =>
        have lt : s.1.count .link < budget.links := allow
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hs.2; omega⟩
        rw [marked_link W link budget s members allow]
        refine .inr ⟨k, rfl, emits_map (emits t _ _ hs.1 (by omega) lt)
          (A' := Shown (I.withLinks LinkFile) × List Served × W.State) fun y => ((none, some (.inr y.1), (Batch.corrupted (⟨none, members⟩ : Batch (Option I.Mode))).map (·, none)), s.1 ++ [Served.link], y.2), fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := map_support hx
        refine ⟨linked t _ _ y hs.1 (by omega) lt hy, ?_⟩
        have := hs.2
        simp only [List.count_append, List.count_singleton, beq_self_eq_true, if_true]
        omega
      | some mode =>
        rw [marked_batch W link budget s members allow]
        refine .inl ⟨emits_map (h.batch n t _ _ hs.1 (okb mode rfl))
          (A' := Shown (I.withLinks LinkFile) × List Served × W.State) fun y : Shown I × W.State => ((some mode, some (.inl y.1.2.1), y.1.2.2.map fun own => (own.1, some own.2)), s.1 ++ [Served.batch], y.2), fun x hx => ?_⟩
        obtain ⟨y, hy, rfl⟩ := map_support hx
        exact ⟨h.batched n t _ _ hs.1 (okb mode rfl) y hy, hs.2.trans (by simp)⟩
    · rw [marked_refused W link budget s members allow]
      refine .inl ⟨⟨le_of_eq_of_le (PMF.pure_apply_of_ne _ _ nofun) bot_le, fun g => le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun x => ?_) bot_le, fun x hx => ?_⟩, fun x hx => ?_⟩
      · split
        · next m => exact by_contra fun ne => by obtain rfl := Option.some.inj (pure_mass ne); exact m
        · rfl
      · obtain rfl := Option.some.inj (pure_mass hx); exact Nat.zero_le _
      · obtain rfl := Option.some.inj (pure_mass hx); exact ⟨mono _ _ _ (Nat.le_add_right _ _) hs.1, hs.2.trans (by simp)⟩
  le := h.le
  le' := le

end marked

end FlashProve.Compiler.Twin2
