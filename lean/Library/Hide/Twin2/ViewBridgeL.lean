-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/ViewBridgeL.lean: ViewBridge with links: from world I with links to the world of honest views with links, over letters for what the files make public.
-/
import Hide.Twin2.WorldsL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome LinkFile : Type} {Tape : T.Mode → Type} {verdictOf : Report → Option Verdict}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What the files make public, from the views and the one-time proofs: kernels on the public table. -/
structure RenderL (Outcome LinkFile : Type) where
  Ahead : Type
  AheadOf : T.Mode → Type
  Kept : Type
  law : PMF Ahead
  lawAt : ∀ mode, PMF (AheadOf mode)
  coins : Ahead → ℕ → ℕ → SetupCoins
  tosses : ∀ mode, AheadOf mode → Tosses
  start : Ahead → Object honest → PMF ((Commitment × List ProofFiles × Kept) × Table)
  draft : Kept → (b : Batch T.Mode) → AheadOf b.mode → View (protocol := protocol) (Report := Report) b.mode → Table → PMF (Draft Outcome × Table)
  link : Ahead → Kept → ℕ → Object honest → Table → PMF ((LinkFile × Kept) × Table)

variable {honest} (R : RenderL honest Outcome LinkFile) (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (slots : ℕ)

@[reducible] def RenderL.frame : FrameL honest LinkFile where
  Ahead := R.Ahead
  AheadOf := R.AheadOf
  State := DraftedState R.Kept Outcome Report
  law := R.law
  lawAt := R.lawAt
  coins := R.coins
  tosses := R.tosses
  start ahead object := (R.start ahead object).map fun made => (made.1.1, made.1.2.1, (made.2, made.1.2.2, []), [])
  query s input := (s.1.1.answer input).map fun answered => (answered.1, (answered.2, s.1.2), s.2)
  batch s b own v := (R.draft s.1.2.1 b own v s.1.1).map fun made => tailP drafter slotsOf s b ((made.1, v.2.2), made.2)
  part s batch _ := (s.2[batch]?).elim (PMF.pure (none, s)) (bitCheckP drafter slots s batch)
  link ahead s number object := (R.link ahead s.1.2.1 number object s.1.1).map fun made => (made.1.1, (made.2, made.1.2, s.1.2.2), s.2)

variable {X : Type} (law : R.Ahead → PMF (Option X)) (family : R.Ahead → X → Family honest)
  (seen : R.Ahead → X → ℕ → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode)))

/-- The public side of a maker's files, links among them, is rendered from honest views. -/
structure MakerViewsL (slotsOf : T.Mode → ℕ) (M : MakerI T.Mode (List ProofFiles) Outcome Report) (link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)) (table : Table)
    (ok : Batch T.Mode → Prop) (links : ℕ) where
  pub : M.Kept → R.Kept
  origin : M.Kept → R.Ahead × X
  life : M.Kept → ℕ
  good : M.Kept → Prop
  started : ∀ r, fileP table M.start (some r) ≠ 0 → good r.1.2.2
  start : UnderA ((fileP table M.start).map (Option.map fun r => (((r.1.1, r.1.2.1, pub r.1.2.2), r.2), origin r.1.2.2, life r.1.2.2)))
    (R.law.bind fun ahead => obind (law ahead) fun x => (R.start ahead (cutAt (fun _ _ => ∅) (family ahead x 0))).map fun made => some (made, (ahead, x), 0))
  draft : ∀ k, good k → ∀ b, ok b → ∀ t, UnderA ((fileP t (M.draft k b)).map (Option.map fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2)))
    ((R.lawAt b.mode).bind fun own => obind (seen (origin k).1 (origin k).2 (life k) b (R.tosses _ own)) fun v =>
      (R.draft (pub k) b own v t).map fun made => some ((made.1, v.2.2), made.2))
  linked : ∀ k, good k → ∀ n, 1 ≤ n → n ≤ links → ∀ t r, fileP t (link k n) (some r) ≠ 0 → good r.1.2
  link : ∀ k, good k → ∀ n, 1 ≤ n → n ≤ links → ∀ t, Under ((fileP t (link k n)).map (Option.map fun r => (((r.1.1, pub r.1.2), r.2), origin r.1.2, life r.1.2)))
    ((R.link (origin k).1 (pub k) n (cutAt (fun _ _ => ∅) (family (origin k).1 (origin k).2 n)) t).map fun made => (made, origin k, n))

variable {R law family seen} {M : MakerI T.Mode (List ProofFiles) Outcome Report} {link : M.Kept → ℕ → FileLaw (LinkFile × M.Kept)} {table : Table} {ok : Batch T.Mode → Prop} {links : ℕ}

variable {slotsOf} in
def MakerViewsL.state (h : MakerViewsL R law family seen slotsOf M link table ok links) (s : StateI M.Kept Outcome Report) :
    (R.Ahead × X) × ℕ × DraftedState R.Kept Outcome Report := (h.origin s.kept, h.life s.kept, (s.table, h.pub s.kept, s.drafts.map fun d => (trim 0 d.1, d.2)), s.reports)

/-- **World I lies under the world of honest views**, step by step. -/
theorem MakerViewsL.base (programmed : BitString → Prop) (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (h : MakerViewsL R law family seen slotsOf M link table ok links) :
    WorldUnderA (draftedI drafter programmed M table slotsOf slots) ((R.frame drafter slotsOf slots).base law family seen) h.state (fun s => h.good s.kept) ok where
  start := by
    have first : UnderA ((fileI programmed table [] M.start).map (Option.map fun r => (((r.1.1, r.1.2.1, h.pub r.1.2.2), r.2.1), h.origin r.1.2.2, h.life r.1.2.2))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))).symm) _))
        (((UnderA.map (fileI_public programmed table [] M.start) fun r => (((r.1.1, r.1.2.1, h.pub r.1.2.2), r.2), h.origin r.1.2.2, h.life r.1.2.2)).trans h.start) a)
    refine (lift_stepA first _ _ (fun x => (x.1.1.1, x.1.1.2.1, x.2.1, x.2.2, ((x.1.2, x.1.1.2.2, []), []))) fun _ _ => rfl).trans (le_of_eq_underA ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ahead => (obind_map _ _ _).trans (congrArg (obind _) (funext fun randomness => ?_)))
    exact (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))
  started x ne := by
    obtain ⟨made, mass, rfl⟩ := map_support ne
    exact h.started _ (UnderA.mass (fileI_public programmed table [] M.start) (map_mass (fun r => (r.1, r.2.1)) mass))
  draw _ := UnderA.refl _
  query s _ input := by
    refine (lift_step (ψ := id) (q := s.table.answer input) (by rw [Option.map_id_fun, PMF.map_id]; exact askI_public s.table s.hidden input) _ _
      (fun z => (z.1, h.origin s.kept, h.life s.kept, (z.2, h.pub s.kept, s.drafts.map fun d => (trim 0 d.1, d.2)), s.reports)) fun _ => rfl).trans (le_of_eq_underA ?_)
    exact Eq.symm ((PMF.map_comp _ _ _).trans rfl)
  queried s good input x ne := by
    obtain ⟨made, -, rfl⟩ := map_support ne
    exact good
  batch s good b okb := by
    have first : UnderA ((fileI programmed s.table s.hidden (M.draft s.kept b)).map (Option.map fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2.1))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))).symm) _))
        (((UnderA.map (fileI_public programmed s.table s.hidden (M.draft s.kept b)) fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2)).trans (h.draft s.kept good b okb s.table)) a)
    refine (lift_stepA first _ _ (fun made => ((tailP drafter slotsOf (h.state s).2.2 b made).1, h.origin s.kept, h.life s.kept, (tailP drafter slotsOf (h.state s).2.2 b made).2))
      fun r _ => ?_).trans (le_of_eq_underA ?_)
    · simp only [tailP_trim]
      simp only [tailP, tail, MakerViewsL.state, List.map_append]
      rfl
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun own => (obind_map _ _ _).trans (congrArg (obind _) (funext fun v => ?_)))
    exact (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))
  batched s good b _ x ne := by
    obtain ⟨made, -, rfl⟩ := map_support ne
    exact good
  part s _ n ask := by
    show UnderA (PMF.map _ (match s.reports[n]? with | none => _ | some later => _)) (PMF.map _ ((s.reports[n]?).elim _ _))
    cases s.reports[n]? with
    | none => exact pure_underA _ _ _ _ rfl
    | some later =>
      refine le_of_eq_underA ((PMF.map_comp _ _ _).trans ?_)
      dsimp only [Option.elim]
      unfold bitCheckI bitCheckP
      simp only [MakerViewsL.state, List.getElem?_map]
      rcases s.drafts[n]? with _ | ⟨draft, _ | files⟩
      · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
      · simp only [Option.map_some, salts, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun salted => ?_)
        exact congrArg (fun l => some (_, h.origin s.kept, h.life s.kept, (_, h.pub s.kept, l), s.reports)) List.map_set
      · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
  parted s good n ask x ne := by
    change (match s.reports[n]? with | none => PMF.pure (some (none, s)) | some later => (bitCheckI drafter slots s n later).map some : PMF _) (some x) ≠ 0 at ne
    split at ne
    · obtain rfl := Option.some.inj (pure_mass ne); exact good
    · obtain ⟨y, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
      obtain rfl := Option.some.inj e
      unfold bitCheckI at mem
      split at mem
      · obtain rfl := pure_mass mem; exact good
      · obtain rfl := pure_mass mem; exact good
      · obtain ⟨salted, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
        exact good

/-- The same with links. -/
theorem MakerViewsL.world (programmed : BitString → Prop) (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (budget : LinkBudget)
    (h : MakerViewsL R law family seen slotsOf M link table ok budget.links) :
    WorldUnderA ((draftedI drafter programmed M table slotsOf slots).withLinks (linkI programmed link) budget) ((R.frame drafter slotsOf slots).plain budget law family seen)
      (fun s => (s.1, h.state s.2)) (fun s => h.good s.2.kept) (okWithLinks ok) := by
  refine WorldUnderA.withLinks (h.base drafter slotsOf slots programmed salts) budget (fun s good n one le => ?_) fun s good n x one le ne => ?_
  · have first : Under ((fileI programmed s.table s.hidden (link s.kept n)).map (Option.map fun r => (((r.1.1, h.pub r.1.2), r.2.1), h.origin r.1.2, h.life r.1.2))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))).symm) _))
        (((UnderA.map (fileI_public programmed s.table s.hidden (link s.kept n)) fun r => (((r.1.1, h.pub r.1.2), r.2), h.origin r.1.2, h.life r.1.2)).under (h.link s.kept good n one le s.table)) a)
    refine (lift_step first _ _ (fun x => (x.1.1.1, x.2.1, x.2.2, (x.1.2, x.1.1.2, s.drafts.map fun d => (trim 0 d.1, d.2)), s.reports)) fun _ => rfl).trans (le_of_eq_underA ?_)
    exact (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))
  · obtain ⟨made, mass, rfl⟩ := map_support ne
    exact h.linked s.kept good n one le s.table _ (UnderA.mass (fileI_public programmed s.table s.hidden _) (map_mass (fun r => (r.1, r.2.1)) mass))

end FlashProve.Compiler.Twin2
