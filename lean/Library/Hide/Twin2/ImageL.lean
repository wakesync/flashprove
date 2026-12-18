-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/ImageL.lean: images of worlds with links. If one aborting world is the image of another under a map of states, step by step at the states of an invariant,
and so are their links, the two wrappings have one experiment (Image.withLinks). For world I: a maker that keeps an image of what another keeps (draftedI_imageL).
-/
import Hide.Twin2.Ahead
import Hide.Twin2.AgainHolds

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {I : Interface} {LinkFile A B C : Type}

/-- W is the image of W' under φ, at the states of inv. -/
structure Image (W' W : World (OptionT PMF) I) (φ : W'.State → W.State) (inv : W'.State → Prop) : Prop where
  start : W'.start.run.map (Option.map fun x => (x.1, x.2.1, φ x.2.2)) = W.start.run
  started : ∀ x, W'.start.run (some x) ≠ 0 → inv x.2.2
  draw : W'.draw = W.draw
  query : ∀ s, inv s → ∀ x, (W'.query s x).run.map (Option.map fun r => (r.1, φ r.2)) = (W.query (φ s) x).run
  queried : ∀ s, inv s → ∀ x r, (W'.query s x).run (some r) ≠ 0 → inv r.2
  batch : ∀ s, inv s → ∀ b, (W'.batch s b).run.map (Option.map fun r => (r.1, φ r.2)) = (W.batch (φ s) b).run
  batched : ∀ s, inv s → ∀ b r, (W'.batch s b).run (some r) ≠ 0 → inv r.2
  part : ∀ s, inv s → ∀ n a, (W'.part s n a).run.map (Option.map fun r => (r.1, φ r.2)) = (W.part (φ s) n a).run
  parted : ∀ s, inv s → ∀ n a r, (W'.part s n a).run (some r) ≠ 0 → inv r.2

theorem obind_along {p : PMF (Option A)} {q : PMF (Option B)} {ψ : A → B} (h : p.map (Option.map ψ) = q) {K' : A → PMF (Option C)} {K : B → PMF (Option C)}
    (e : ∀ a, p (some a) ≠ 0 → K' a = K (ψ a)) : obind p K' = obind q K := by
  rw [← h, obind_mapped]
  exact obind_congr_mass e

variable {W' W : World (OptionT PMF) I} {φ : W'.State → W.State} {inv : W'.State → Prop}

theorem Image.steps (h : Image W' W φ inv) (scheduler) (adversary : Adversary I) :
    ∀ n view s, inv s → (W'.steps scheduler adversary n view s).run = (W.steps scheduler adversary n view (φ s)).run := by
  induction adversary with
  | stop => exact fun _ _ _ _ => rfl
  | query x next ih =>
    intro n view s hs
    simp only [World.steps, Twin.run_bind]
    exact obind_along (h.query s hs x) fun r hr => ih r.1 n _ r.2 (h.queried s hs x r hr)
  | sample b next ih =>
    intro n view s hs
    simp only [World.steps, Twin.run_bind, h.draw]
    exact congrArg (obind _) (funext fun d => ih d n _ s hs)
  | askPart i a next ih =>
    intro n view s hs
    simp only [World.steps, Twin.run_bind]
    exact obind_along (h.part s hs i a) fun r hr => ih r.1 n _ r.2 (h.parted s hs i a r hr)
  | nextBatch next ih =>
    intro n view s hs
    cases n with
    | zero => rfl
    | succ n =>
      simp only [World.steps]
      cases scheduler view with
      | none => rfl
      | some b =>
        simp only [Twin.run_bind]
        exact obind_along (h.batch s hs b) fun r hr => ih r.1 n _ r.2 (h.batched s hs b r hr)

theorem Image.experiment (h : Image W' W φ inv) (scheduler adversary n) : (W'.experiment scheduler adversary n).run = (W.experiment scheduler adversary n).run := by
  simp only [World.experiment, Twin.run_bind]
  exact obind_along h.start fun x hx => h.steps scheduler _ n _ x.2.2 (h.started x hx)

/-- **An image goes through the wrapper.** -/
theorem Image.withLinks (h : Image W' W φ inv) {link' : W'.State → ℕ → OptionT PMF (LinkFile × W'.State)} {link : W.State → ℕ → OptionT PMF (LinkFile × W.State)}
    (budget : LinkBudget)
    (same : ∀ s, inv s → ∀ n, 1 ≤ n → n ≤ budget.links → (link' s n).run.map (Option.map fun r => (r.1, φ r.2)) = (link (φ s) n).run)
    (linked : ∀ s, inv s → ∀ n r, 1 ≤ n → n ≤ budget.links → (link' s n).run (some r) ≠ 0 → inv r.2) :
    Image (W'.withLinks link' budget) (W.withLinks link budget) (fun s => (s.1, φ s.2)) fun s => inv s.2 where
  start := by
    refine (congrArg (PMF.map _) (run_then W'.start _)).trans (Eq.trans ?_ (run_then W.start _).symm)
    rw [← h.start]
    exact maps_eq _ fun _ => rfl
  started x hx := by
    have hx : (W'.start >>= fun a => pure (a.1, a.2.1, ([] : List Served), a.2.2)).run (some x) ≠ 0 := hx
    rw [run_then] at hx
    obtain ⟨y, hy, rfl⟩ := map_support hx
    exact h.started y hy
  draw := h.draw
  query s hs x := by
    refine (congrArg (PMF.map _) (run_asked W' link' budget s x)).trans (Eq.trans ?_ (run_asked W link budget (s.1, φ s.2) x).symm)
    rw [← h.query s.2 hs x]
    exact maps_eq _ fun _ => rfl
  queried s hs x r hr := by
    rw [run_asked W' link' budget s x] at hr
    obtain ⟨y, hy, rfl⟩ := map_support hr
    exact h.queried s.2 hs x y hy
  batch s hs b := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        refine (congrArg (PMF.map _) (run_link W' link' budget s members allowed)).trans (Eq.trans ?_ (run_link W link budget (s.1, φ s.2) members allowed).symm)
        rw [← same s.2 hs _ (link_range allowed).1 (link_range allowed).2]
        exact maps_eq _ fun _ => rfl
      | some mode =>
        refine (congrArg (PMF.map _) (run_batch W' link' budget s members allowed)).trans (Eq.trans ?_ (run_batch W link budget (s.1, φ s.2) members allowed).symm)
        rw [← h.batch s.2 hs ⟨mode, members⟩]
        exact maps_eq _ fun _ => rfl
    · refine (congrArg (fun x => PMF.map _ (OptionT.run x)) (withLinks_refused W' link' budget s members allowed)).trans
        (Eq.trans ?_ (congrArg OptionT.run (withLinks_refused W link budget (s.1, φ s.2) members allowed)).symm)
      exact (PMF.pure_map _ (some _)).trans rfl
  batched s hs b r hr := by
    obtain ⟨move, members⟩ := b
    by_cases allowed : budget.Allows s.1 move
    · cases move with
      | none =>
        rw [run_link W' link' budget s members allowed] at hr
        obtain ⟨y, hy, rfl⟩ := map_support hr
        exact linked s.2 hs _ y (link_range allowed).1 (link_range allowed).2 hy
      | some mode =>
        rw [run_batch W' link' budget s members allowed] at hr
        obtain ⟨y, hy, rfl⟩ := map_support hr
        exact h.batched s.2 hs _ y hy
    · rw [withLinks_refused W' link' budget s members allowed] at hr
      obtain rfl := Option.some.inj (pure_mass hr)
      exact hs
  part s hs n a := by
    cases e : batchAt s.1 n with
    | none =>
      refine (congrArg (fun x => PMF.map _ (OptionT.run x)) (withLinks_part_none W' link' budget s e a)).trans
        (Eq.trans ?_ (congrArg OptionT.run (withLinks_part_none W link budget (s.1, φ s.2) e a)).symm)
      exact (PMF.pure_map _ (some _)).trans rfl
    | some batch =>
      refine (congrArg (PMF.map _) (run_part W' link' budget s e a)).trans (Eq.trans ?_ (run_part W link budget (s.1, φ s.2) e a).symm)
      rw [← h.part s.2 hs batch a]
      exact maps_eq _ fun _ => rfl
  parted s hs n a r hr := by
    cases e : batchAt s.1 n with
    | none =>
      rw [withLinks_part_none W' link' budget s e] at hr
      obtain rfl := Option.some.inj (pure_mass hr)
      exact hs
    | some batch =>
      rw [run_part W' link' budget s e] at hr
      obtain ⟨y, hy, rfl⟩ := map_support hr
      exact h.parted s.2 hs batch a y hy

/-! ## World I -/

variable {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

theorem bitCheck_kept (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (slots : ℕ) {K K' : Type} (κ : K' → K) (s : StateI K' Outcome Report) (n : ℕ)
    (later : List Report) : (bitCheckI drafter slots s n later).map (fun r => (r.1, (⟨r.2.table, r.2.hidden, κ r.2.kept, r.2.drafts, r.2.reports⟩ : StateI K Outcome Report))) =
      bitCheckI drafter slots ⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩ n later ∧ ∀ r ∈ (bitCheckI drafter slots s n later).support, r.2.kept = s.kept := by
  rcases hd : s.drafts[n]? with _ | ⟨draft, _ | files⟩
  · rw [bitCheckI_none drafter slots n later s hd, bitCheckI_none drafter slots n later (⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩ : StateI K Outcome Report) hd, PMF.pure_map]
    exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).mp hr]⟩
  · rw [bitCheckI_new drafter slots n later s hd, bitCheckI_new drafter slots n later (⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩ : StateI K Outcome Report) hd, PMF.map_comp]
    refine ⟨rfl, fun r hr => ?_⟩
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    rfl
  · rw [bitCheckI_old drafter slots n later s hd, bitCheckI_old drafter slots n later (⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩ : StateI K Outcome Report) hd, PMF.pure_map]
    exact ⟨rfl, fun r hr => by rw [(PMF.mem_support_pure_iff _ _).mp hr]⟩

/-- **If M keeps an image of what M' keeps, and drafts and links read the image only, at what M' can keep, the two worlds with links have one experiment.** -/
theorem draftedI_imageL (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) {M' M : MakerI Mode Published Outcome Report}
    (κ : M'.Kept → M.Kept) (good : M'.Kept → Prop) {link' : M'.Kept → ℕ → FileLaw (LinkFile × M'.Kept)} {link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)} (budget : LinkBudget)
    (start : mapFile (fun r => (r.1, r.2.1, κ r.2.2)) M'.start = M.start) (started : Yields M'.start fun r => good r.2.2)
    (draft : ∀ k, good k → ∀ b, M'.draft k b = M.draft (κ k) b)
    (same : ∀ k, good k → ∀ n, 1 ≤ n → n ≤ budget.links → mapFile (fun r => (r.1, κ r.2)) (link' k n) = link (κ k) n)
    (linked : ∀ k, good k → ∀ n, 1 ≤ n → n ≤ budget.links → Yields (link' k n) fun r => good r.2) (table slotsOf slots scheduler adversary n) :
    (((draftedI drafter programmed M' table slotsOf slots).withLinks (linkI programmed link') budget).experiment scheduler adversary n).run =
      (((draftedI drafter programmed M table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run := by
  let φ (s : StateI M'.Kept Outcome Report) : StateI M.Kept Outcome Report := ⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩
  have image : Image (draftedI drafter programmed M' table slotsOf slots) (draftedI drafter programmed M table slotsOf slots) φ fun s => good s.kept :=
    { start := by
        show ((fileI programmed table [] M'.start).map _).map _ = (fileI programmed table [] M.start).map _
        rw [← start, fileI_mapFile]
        exact maps_eq _ fun _ => rfl
      started := fun x hx => by
        obtain ⟨made, hm, rfl⟩ := map_support hx
        exact started.fileI hm
      draw := rfl
      query := fun s _ x => (maps_one (askI s.table s.hidden x) _ _).trans rfl
      queried := fun s hs x r hr => by
        obtain ⟨y, -, rfl⟩ := map_support hr
        exact hs
      batch := fun s hs b => by
        show ((fileI programmed s.table s.hidden (M'.draft s.kept b)).map _).map _ = (fileI programmed s.table s.hidden (M.draft (κ s.kept) b)).map _
        rw [← draft s.kept hs b]
        exact (maps_one _ _ _).trans rfl
      batched := fun s hs b r hr => by
        obtain ⟨y, -, rfl⟩ := map_support hr
        exact hs
      part := fun s _ i a => by
        show PMF.map _ (match s.reports[i]? with | none => _ | some later => _) = (match s.reports[i]? with | none => _ | some later => _)
        cases s.reports[i]? with
        | none => exact (PMF.pure_map _ (some (none, s))).trans rfl
        | some later =>
          show ((bitCheckI drafter slots s i later).map some).map _ = (bitCheckI drafter slots (φ s) i later).map some
          rw [← (bitCheck_kept drafter slots κ s i later).1, PMF.map_comp, PMF.map_comp]
          rfl
      parted := fun s hs i a r hr => by
        have hr : (match s.reports[i]? with | none => PMF.pure (some (none, s)) | some later => (bitCheckI drafter slots s i later).map some : PMF _) (some r) ≠ 0 := hr
        cases e : s.reports[i]? with
        | none =>
          rw [e] at hr
          obtain rfl := Option.some.inj (pure_mass hr)
          exact hs
        | some later =>
          rw [e] at hr
          obtain ⟨y, hy, q⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hr)
          obtain rfl := Option.some.inj q
          show good y.2.kept
          rw [(bitCheck_kept drafter slots κ s i later).2 y hy]
          exact hs }
  refine (image.withLinks budget (fun s hs m one le => ?_) fun s hs m r one le hr => ?_).experiment scheduler adversary n
  · show ((fileI programmed s.table s.hidden (link' s.kept m)).map _).map _ = (fileI programmed s.table s.hidden (link (κ s.kept) m)).map _
    rw [← same s.kept hs m one le, fileI_mapFile]
    exact maps_eq _ fun _ => rfl
  · obtain ⟨made, hm, rfl⟩ := map_support hr
    exact (linked s.kept hs m one le).fileI hm

end FlashProve.Compiler.Twin2
