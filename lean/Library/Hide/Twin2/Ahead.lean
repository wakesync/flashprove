-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Ahead.lean: the draws of links, made ahead. A world whose link with number n draws a value and goes on by it has the law of the world that carries a list
of values from the start and reads the n-th at its n-th link, if the list's law has a fresh value at each number (steps_ahead). So world I over a maker that
draws all links' values at its start, and may cut there, lies under world I that draws each at its turn (ahead_underA). Generic; nothing is bounded.
-/
import Hide.Twin2.WithLinks

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {I : Interface} {LinkFile X A B G : Type}

theorem bind_obind (ν : PMF G) (p : PMF (Option A)) (F : G → A → PMF (Option B)) : (ν.bind fun g => obind p (F g)) = obind p fun a => ν.bind fun g => F g a := by
  unfold obind
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind p) (funext fun o => ?_)
  cases o with
  | none => exact PMF.bind_const _ _
  | some a => rfl

theorem obind_bind (p : PMF G) (f : G → PMF (Option A)) (F : A → PMF (Option B)) : obind (p.bind f) F = p.bind fun g => obind (f g) F := PMF.bind_bind _ _ _

/-- The value at the number m is fresh: drawn again, the law is the same. -/
def FreshAt (μ : ℕ → PMF X) (ν : PMF (ℕ → X)) (m : ℕ) : Prop := (ν.bind fun g => (μ m).map (Function.update g m)) = ν

theorem FreshAt.update {μ : ℕ → PMF X} {ν : PMF (ℕ → X)} {m n : ℕ} (h : FreshAt μ ν m) (ne : n ≠ m) (x : X) :
    FreshAt μ (ν.map fun g => Function.update g n x) m := by
  unfold FreshAt
  conv_rhs => rw [← h]
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind ν) (funext fun g => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  exact Function.update_comm ne x y g

/-- A world that carries a value through all steps of another. -/
structure Carries (W W' : World (OptionT PMF) I) (ψ : W.State → G → W'.State) : Prop where
  draw : W'.draw = W.draw
  query : ∀ s g x, (W'.query (ψ s g) x).run = (W.query s x).run.map (Option.map fun r => (r.1, ψ r.2 g))
  batch : ∀ s g b, (W'.batch (ψ s g) b).run = (W.batch s b).run.map (Option.map fun r => (r.1, ψ r.2 g))
  part : ∀ s g n a, (W'.part (ψ s g) n a).run = (W.part s n a).run.map (Option.map fun r => (r.1, ψ r.2 g))

theorem run_asked (W : World (OptionT PMF) I) (link : W.State → ℕ → OptionT PMF (LinkFile × W.State)) (budget : LinkBudget) (s : List Served × W.State) (x : BitString) :
    ((W.withLinks link budget).query s x).run = (W.query s.2 x).run.map (Option.map fun a => (a.1, s.1, a.2)) := run_then _ _

theorem obind_pure (a : A) (F : A → PMF (Option B)) : obind (PMF.pure (some a)) F = F a := PMF.pure_bind _ _

section steps
variable {A' C C' : Type}

theorem step_carried (ν : PMF G) (p : PMF (Option A)) (lift : G → A → A') (f' : A' → C') (f : A → C) (K' : C' → PMF (Option B)) (K : C → PMF (Option B))
    (e : ∀ a, (ν.bind fun g => K' (f' (lift g a))) = K (f a)) :
    (ν.bind fun g => obind ((p.map (Option.map (lift g))).map (Option.map f')) K') = obind (p.map (Option.map f)) K := by
  simp only [obind_mapped]
  rw [bind_obind]
  exact congrArg _ (funext e)

theorem step_pure (ν : PMF G) (c' : G → C') (c : C) (K' : C' → PMF (Option B)) (K : C → PMF (Option B)) (e : (ν.bind fun g => K' (c' g)) = K c) :
    (ν.bind fun g => obind (PMF.pure (some (c' g))) K') = obind (PMF.pure (some c)) K := by
  simp only [obind_pure]
  exact e

theorem step_link (μ : ℕ → PMF X) (ν : PMF (ℕ → X)) (n : ℕ) (fresh : FreshAt μ ν n) (k : X → PMF (Option A)) (lift : (ℕ → X) → A → A') (f' : A' → C') (f : A → C)
    (K' : C' → PMF (Option B)) (K : C → PMF (Option B)) (e : ∀ x a, ((ν.map fun g => Function.update g n x).bind fun g => K' (f' (lift g a))) = K (f a)) :
    (ν.bind fun g => obind (((k (g n)).map (Option.map (lift g))).map (Option.map f')) K') = obind (((μ n).bind k).map (Option.map f)) K := by
  simp only [obind_mapped]
  conv_lhs => rw [← fresh]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, Function.update_self]
  rw [PMF.bind_comm, obind_bind]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [bind_obind]
  exact congrArg (obind _) (funext fun a => (PMF.bind_map ν (fun g => Function.update g n x) fun g => K' (f' (lift g a))).symm.trans (e x a))

end steps

/-- **Drawn ahead or at the turn: the same steps.** -/
theorem steps_ahead {W W' : World (OptionT PMF) I} {ψ : W.State → (ℕ → X) → W'.State} (h : Carries W W' ψ) (μ : ℕ → PMF X)
    (k : W.State → ℕ → X → PMF (Option (LinkFile × W.State))) {link : W.State → ℕ → OptionT PMF (LinkFile × W.State)} {link' : W'.State → ℕ → OptionT PMF (LinkFile × W'.State)}
    (late : ∀ s n, (link s n).run = (μ n).bind (k s n)) (early : ∀ s g n, (link' (ψ s g) n).run = (k s n (g n)).map (Option.map fun r => (r.1, ψ r.2 g)))
    (budget : LinkBudget) (scheduler) (adversary : Adversary (I.withLinks LinkFile)) :
    ∀ (n : ℕ) (view) (turns : List Served) (s : W.State) (ν : PMF (ℕ → X)), (∀ m, turns.count .link < m → m ≤ budget.links → FreshAt μ ν m) →
      (ν.bind fun g => ((W'.withLinks link' budget).steps scheduler adversary n view (turns, ψ s g)).run) =
        ((W.withLinks link budget).steps scheduler adversary n view (turns, s)).run := by
  induction adversary with
  | stop => exact fun _ _ _ _ _ _ => PMF.bind_const _ _
  | query x next ih =>
    intro n view turns s ν fresh
    simp only [World.steps, Twin.run_bind, run_asked, h.query]
    refine step_carried ν _ _ _ _ _ _ fun r => ?_
    dsimp only
    exact ih r.1 n _ turns r.2 ν fresh
  | sample b next ih =>
    intro n view turns s ν fresh
    simp only [World.steps, Twin.run_bind]
    have e : (W'.withLinks link' budget).draw b = (W.withLinks link budget).draw b := congrFun h.draw b
    rw [e, bind_obind]
    exact congrArg (obind _) (funext fun d => ih d n _ turns s ν fresh)
  | askPart i a next ih =>
    intro n view turns s ν fresh
    simp only [World.steps, Twin.run_bind]
    cases e : batchAt turns i with
    | none =>
      have one : ∀ g, ((W'.withLinks link' budget).part (turns, ψ s g) i a).run = PMF.pure (some (none, turns, ψ s g)) := fun g =>
        congrArg OptionT.run (withLinks_part_none W' link' budget (turns, ψ s g) e a)
      have two : ((W.withLinks link budget).part (turns, s) i a).run = PMF.pure (some (none, turns, s)) :=
        congrArg OptionT.run (withLinks_part_none W link budget (turns, s) e a)
      simp only [one, two]
      refine step_pure ν _ _ _ _ ?_
      dsimp only
      exact ih none n _ turns s ν fresh
    | some batch =>
      have one := fun g => run_part W' link' budget (turns, ψ s g) e a
      simp only [one, run_part W link budget (turns, s) e a, h.part]
      refine step_carried ν _ _ _ _ _ _ fun r => ?_
      dsimp only
      exact ih r.1 n _ turns r.2 ν fresh
  | nextBatch next ih =>
    intro n view turns s ν fresh
    cases n with
    | zero => exact PMF.bind_const _ _
    | succ n =>
      simp only [World.steps]
      cases scheduler view with
      | none => exact PMF.bind_const _ _
      | some b =>
        obtain ⟨move, members⟩ := b
        simp only [Twin.run_bind]
        by_cases allowed : budget.Allows turns move
        · cases move with
          | none =>
            have one := fun g => (run_link W' link' budget (turns, ψ s g) members allowed).trans (congrArg (PMF.map _) (early s g (turns.count .link + 1)))
            have two := (run_link W link budget (turns, s) members allowed).trans (congrArg (PMF.map _) (late s (turns.count .link + 1)))
            simp only [one, two]
            refine step_link μ ν (turns.count .link + 1) (fresh (turns.count .link + 1) (by omega) (link_range allowed).2) (k s (turns.count .link + 1))
              (fun g r => (r.1, ψ r.2 g)) _ _ _ _ fun x r => ?_
            dsimp only
            refine ih _ n _ (turns ++ [.link]) r.2 (ν.map fun g => Function.update g (turns.count .link + 1) x) fun m lt le => ?_
            have lt' : turns.count .link + 1 < m := by simpa using lt
            exact (fresh m (by omega) le).update (by omega) x
          | some mode =>
            have one := fun g => (run_batch W' link' budget (turns, ψ s g) members allowed).trans (congrArg (PMF.map _) (h.batch s g ⟨mode, members⟩))
            simp only [one, run_batch W link budget (turns, s) members allowed]
            refine step_carried ν (W.batch s ⟨mode, members⟩).run (fun g r => (r.1, ψ r.2 g)) _ _ _ _ fun r => ?_
            dsimp only
            exact ih _ n _ (turns ++ [.batch]) r.2 ν fun m lt le => fresh m (by simpa using lt) le
        · have one : ∀ g, ((W'.withLinks link' budget).batch (turns, ψ s g) ⟨move, members⟩).run = PMF.pure (some ((move, none,
              (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), turns ++ [.refused], ψ s g)) := fun g =>
            congrArg OptionT.run (withLinks_refused W' link' budget (turns, ψ s g) members allowed)
          have two : ((W.withLinks link budget).batch (turns, s) ⟨move, members⟩).run = PMF.pure (some ((move, none,
              (Batch.corrupted (⟨move, members⟩ : Batch (Option I.Mode))).map (·, none)), turns ++ [.refused], s)) :=
            congrArg OptionT.run (withLinks_refused W link budget (turns, s) members allowed)
          simp only [one, two]
          refine step_pure ν _ _ _ _ ?_
          dsimp only
          exact ih _ n _ (turns ++ [.refused]) s ν fun m lt le => fresh m (by simpa using lt) le

/-! ## World I with the links' draws ahead -/

variable {C P K α Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- A start with a value drawn beside it and kept. -/
def withAhead (law : FileLaw (C × P × K)) (ν : PMF G) : FileLaw (C × P × K × G) := ν.bind fun g => mapFile (fun r => (r.1, r.2.1, r.2.2, g)) law

/-- The maker that keeps the values of all links beside what is kept, from a given start. -/
def MakerI.ahead (M : MakerI Mode Published Outcome Report) (G : Type) (start : FileLaw (Commitment × Published × M.Kept × G)) : MakerI Mode Published Outcome Report :=
  ⟨M.Kept × G, start, fun k => M.draft k.1⟩

/-- The link with a number, from the value that was drawn for it. -/
def linkAhead (linkAt : K → ℕ → X → Option (DeterministicOracleAlgorithm (Filed (LinkFile × K)))) (k : K × (ℕ → X)) (n : ℕ) : FileLaw (LinkFile × K × (ℕ → X)) :=
  mapFile (fun r => (r.1, r.2, k.2)) (PMF.pure (linkAt k.1 n (k.2 n)))

theorem fileI_mono {law law' : FileLaw α} (h : UnderA law law') (programmed : BitString → Prop) (t : Table) (hidden : Entries) :
    UnderA (fileI programmed t hidden law) (fileI programmed t hidden law') := UnderA.bind h fun _ _ => UnderA.refl _

theorem fileI_bind (programmed : BitString → Prop) (t : Table) (hidden : Entries) (p : PMF G) (f : G → FileLaw α) :
    fileI programmed t hidden (p.bind f) = p.bind fun c => fileI programmed t hidden (f c) := obind_bind _ _ _

theorem bitCheck_carried (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (slots : ℕ) (s : StateI K Outcome Report) (g : G) (n : ℕ) (later : List Report) :
    bitCheckI drafter slots (⟨s.table, s.hidden, (s.kept, g), s.drafts, s.reports⟩ : StateI (K × G) Outcome Report) n later =
      (bitCheckI drafter slots s n later).map fun r => (r.1, ⟨r.2.table, r.2.hidden, (r.2.kept, g), r.2.drafts, r.2.reports⟩) := by
  rcases hd : s.drafts[n]? with _ | ⟨draft, _ | files⟩
  · rw [bitCheckI_none drafter slots n later s hd, bitCheckI_none drafter slots n later (⟨s.table, s.hidden, (s.kept, g), s.drafts, s.reports⟩ : StateI (K × G) Outcome Report) hd, PMF.pure_map]
  · rw [bitCheckI_new drafter slots n later s hd, bitCheckI_new drafter slots n later (⟨s.table, s.hidden, (s.kept, g), s.drafts, s.reports⟩ : StateI (K × G) Outcome Report) hd, PMF.map_comp]
    rfl
  · rw [bitCheckI_old drafter slots n later s hd, bitCheckI_old drafter slots n later (⟨s.table, s.hidden, (s.kept, g), s.drafts, s.reports⟩ : StateI (K × G) Outcome Report) hd, PMF.pure_map]

/-- **World I with all links' values drawn at the start, cut there or not, lies under world I that draws each at its turn.** -/
theorem ahead_underA (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (M : MakerI Mode Published Outcome Report)
    (μ : ℕ → PMF X) (linkAt : M.Kept → ℕ → X → Option (DeterministicOracleAlgorithm (Filed (LinkFile × M.Kept)))) (budget : LinkBudget)
    {ν : PMF (ℕ → X)} (fresh : ∀ m, 1 ≤ m → m ≤ budget.links → FreshAt μ ν m)
    {start : FileLaw (Commitment × Published × M.Kept × (ℕ → X))} (under : UnderA start (withAhead M.start ν)) (table slotsOf slots scheduler adversary n) :
    UnderA (((draftedI drafter programmed (M.ahead _ start) table slotsOf slots).withLinks (linkI programmed (linkAhead linkAt)) budget).experiment scheduler adversary n).run
      (((draftedI drafter programmed M table slotsOf slots).withLinks (linkI programmed fun k m => (μ m).map (linkAt k m)) budget).experiment scheduler adversary n).run := by
  let ψ (s : StateI M.Kept Outcome Report) (g : ℕ → X) : StateI (M.Kept × (ℕ → X)) Outcome Report := ⟨s.table, s.hidden, (s.kept, g), s.drafts, s.reports⟩
  have carries : Carries (draftedI drafter programmed M table slotsOf slots) (draftedI drafter programmed (M.ahead _ start) table slotsOf slots) ψ :=
    { draw := rfl
      query := fun s g x => Eq.symm ((maps_one (askI s.table s.hidden x) _ _).trans rfl)
      batch := fun s g b => Eq.symm ((maps_one (fileI programmed s.table s.hidden (M.draft s.kept b)) _ _).trans rfl)
      part := fun s g i a => by
        show (match s.reports[i]? with | none => _ | some later => _) = PMF.map _ (match s.reports[i]? with | none => _ | some later => _)
        cases s.reports[i]? with
        | none => exact Eq.symm ((PMF.pure_map _ (some (none, s))).trans rfl)
        | some later =>
          show (bitCheckI drafter slots (ψ s g) i later).map some = ((bitCheckI drafter slots s i later).map some).map _
          rw [show bitCheckI drafter slots (ψ s g) i later = _ from bitCheck_carried drafter slots s g i later, PMF.map_comp, PMF.map_comp]
          rfl }
  have steps := steps_ahead (link := linkI programmed fun k m => (μ m).map (linkAt k m)) (link' := linkI programmed (linkAhead linkAt)) carries μ
    (fun s m x => (fileI programmed s.table s.hidden (PMF.pure (linkAt s.kept m x))).map (Option.map fun made =>
      (made.1.1, (⟨made.2.1, made.2.2, made.1.2, s.drafts, s.reports⟩ : StateI M.Kept Outcome Report))))
    (fun s m => by
      show (fileI programmed s.table s.hidden ((μ m).bind _)).map _ = _
      rw [fileI_bind, PMF.map_bind]
      rfl)
    (fun s g m => by
      show (fileI programmed s.table s.hidden (mapFile _ _)).map _ = _
      rw [fileI_mapFile]
      exact maps_eq _ fun _ => rfl) budget scheduler
  have first : ∀ (N : MakerI Mode Published Outcome Report) (link : N.Kept → ℕ → FileLaw (LinkFile × N.Kept)),
      (((draftedI drafter programmed N table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run =
        obind (fileI programmed table [] N.start) fun made => (((draftedI drafter programmed N table slotsOf slots).withLinks (linkI programmed link) budget).steps scheduler
          (adversary made.1.1 made.1.2.1) n { commitment := made.1.1, published := made.1.2.1 } ([], ⟨made.2.1, made.2.2, made.1.2.2, [], []⟩)).run := fun N link => by
    have e : ((draftedI drafter programmed N table slotsOf slots).withLinks (linkI programmed link) budget).start.run = _ := run_then _ _
    refine (Twin.run_bind _ _).trans ?_
    rw [e]
    exact (obind_mapped _ _ _).trans (obind_mapped _ _ _)
  rw [first, first]
  refine UnderA.trans (UnderA.bind (fileI_mono under programmed table []) fun _ _ => UnderA.refl _) (le_of_eq_underA ?_)
  unfold withAhead
  rw [fileI_bind, obind_bind]
  simp only [fileI_mapFile, obind_mapped]
  rw [bind_obind]
  exact congrArg (obind _) (funext fun made => steps _ n _ [] ⟨made.2.1, made.2.2, made.1.2.2, [], []⟩ ν fun m lt le => fresh m lt le)

end FlashProve.Compiler.Twin2
