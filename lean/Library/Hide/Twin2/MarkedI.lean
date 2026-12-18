-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/MarkedI.lean: the loose world under the test for misfits and for the hidden inputs of batches, as a marked world (Hide/Twin2/Ghost): its state holds neither the batches'
hidden entries nor records; a file that misfits aborts; it asks its questions without an answer and its own inputs, and hides the inputs of its hidden entries.
About definitions, not programs.
-/
import Hide.Twin2.LooseI
import Hide.Twin2.GhostT
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ)

/-- Kept drafts without the seats' salts, which no bit check reads. -/
def bareDrafts (drafts : List (Draft Outcome × Option (List Bytes))) : List (Draft Outcome × Option (List Bytes)) := drafts.map fun d => (trim 0 d.1, d.2)

theorem trim_trim (n : ℕ) (d : Draft Outcome) : trim 0 (trim n d) = trim 0 d := by simp [trim]

theorem bareDrafts_twice (drafts : List (Draft Outcome × Option (List Bytes))) : bareDrafts (bareDrafts drafts) = bareDrafts drafts := by
  simp [bareDrafts, Function.comp_def, trim_trim]

theorem bareDrafts_append (a b : List (Draft Outcome × Option (List Bytes))) : bareDrafts (bareDrafts a ++ b) = bareDrafts (a ++ b) := by
  simp [bareDrafts, Function.comp_def, trim_trim]

/-- A loose state without the batches' hidden entries, the seats' salts and the record. -/
def PubL.bare (p : PubL Outcome Report) : PubL Outcome Report := ⟨p.table, [], bareDrafts p.drafts, p.reports, [], [], False⟩

/-- **The marked world.** -/
def markedI : Marked (proofsOnly Mode Published Report) where
  State := PubL Outcome Report × maker.Kept × Entries
  start := (fileB table maker.start).map fun o => o.bind fun r =>
    let y := afterStart (Outcome := Outcome) (Report := Report) programmed r
    if y.2.2.1.misfit then none else some ((y.1, y.2.1, y.2.2.1.bare, y.2.2.2), ∅)
  query s x := (s.1.table.answer x).map fun r => (r.1, { s.1 with table := r.2 }, s.2)
  batch s b := (fileB s.1.table (maker.draft s.2.1 b)).map fun o => o.bind fun r =>
    let y := afterFile (Published := Published) drafter programmed slotsOf s.1 s.2 b r
    if y.2.misfit then none else some ((y.1, y.2.bare, s.2), y.2.asked ++ y.2.own, inputs r.1.shut)
  part s n ask := ((looseSteps drafter programmed maker slotsOf slots).part s.2 s.1 n ask).map fun o => (o.map fun y => (y.1, y.2.bare, s.2)).getD (none, s)

theorem bitCheckI_bare (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) {Kept : Type} (p : PubL Outcome Report) (g : Kept × Entries) (n : ℕ) (later : List Report) :
    (bitCheckI drafter slots (p.full g) n later).map (fun r => (r.1, r.2.table, bareDrafts r.2.drafts, r.2.reports)) =
      (bitCheckI drafter slots (p.bare.full g) n later).map fun r => (r.1, r.2.table, bareDrafts r.2.drafts, r.2.reports) := by
  have at_ : (p.bare.full g).drafts[n]? = (p.drafts[n]?).map fun d => (trim 0 d.1, d.2) := List.getElem?_map ..
  unfold bitCheckI
  rw [at_]
  show PMF.map _ (match p.drafts[n]? with | none => _ | some (draft, some files) => _ | some (draft, none) => _) = _
  rcases p.drafts[n]? with _ | ⟨draft, _ | files⟩
  · simp only [Option.map_none, PMF.pure_map, PubL.full, PubL.bare, bareDrafts_twice]
  · simp only [Option.map_some, PMF.map_comp, salts]
    congr 1; funext z
    simp only [Function.comp, PubL.full, PubL.bare, bareDrafts, List.map_set, List.map_map, Function.comp_def, trim_trim]
    rfl
  · simp only [Option.map_some, PMF.pure_map, PubL.full, PubL.bare, bareDrafts_twice]
    rfl

theorem under_back {X G Y Z Z' : Type} (p : PMF X) (g₁ : X → G) (g₂ : G → Option Z) (k : Z → Z') (f : X → Option Y) (bad : Y → Prop) (ψ : Y → Z')
    (h : ∀ x z, g₂ (g₁ x) = some z → ∃ y, f x = some y ∧ ¬ bad y ∧ ψ y = k z) :
    UnderA (((p.map g₁).map g₂).map (Option.map k)) ((failing bad (p.map f)).map (Option.map ψ)) := by
  unfold failing
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  refine under_common p fun x z e => ?_
  obtain ⟨z', e', rfl⟩ := Option.map_eq_some_iff.1 (show Option.map k (g₂ (g₁ x)) = some z from e)
  obtain ⟨y, hy, hb, e2⟩ := h x z' e'
  simp [Function.comp, hy, hb, e2]

theorem under_back₂ {X G F Y Z Z' : Type} (p : PMF X) (g₁ : X → G) (g₂ : G → Option Z) (k : Z → Z') (f₁ : X → Option F) (f₂ : F → Y) (bad : Y → Prop) (ψ : Y → Z')
    (h : ∀ x z, g₂ (g₁ x) = some z → ∃ y, f₁ x = some y ∧ ¬ bad (f₂ y) ∧ ψ (f₂ y) = k z) :
    UnderA (((p.map g₁).map g₂).map (Option.map k)) ((failing bad ((p.map f₁).map (Option.map f₂))).map (Option.map ψ)) := by
  rw [PMF.map_comp (p := p) (f := f₁)]
  refine under_back p g₁ g₂ k _ bad ψ fun x z e => ?_
  obtain ⟨y, hy, hb, e2⟩ := h x z e
  exact ⟨f₂ y, by simp [Function.comp, hy], hb, e2⟩

theorem less_marked (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (ok : Batch Mode → Prop) : Less (World.tested (looseI drafter programmed maker table slotsOf slots) (laterTest drafter programmed maker table slotsOf slots))
    (markedI drafter programmed maker table slotsOf slots).world (fun s => ((s.1.bare, s.2), inputs s.1.later)) id (fun s t => t = ((s.1.bare, s.2), inputs s.1.later)) ok where
  start := by
    show UnderA ((((fileB table maker.start).map _).map _).map _) ((failing _ (looseStart programmed maker table)).map _)
    rw [loose_start]
    refine under_back _ _ _ _ _ _ _ fun o z e => ?_
    cases o with
    | none => cases e
    | some r =>
      simp only [Option.bind_some] at e
      split at e
      · cases e
      · next good =>
        refine ⟨_, rfl, good, ?_⟩
        obtain rfl := Option.some.inj e
        have : inputs ([] : Entries) = ∅ := by ext x; simp [inputs, tableOf]
        simp only [afterStart, this]
        rfl
  started x y _ _ e := e.symm
  draw _ := fun _ => le_rfl
  query s t hi x := by
    subst hi
    show UnderA (PMF.map _ (if x ∈ inputs s.1.later then PMF.pure none else ((s.1.table.answer x).map _).map _)) ((failing _ (((s.1.table.answer x).map _).map _)).map _)
    split
    · rw [PMF.pure_map]; exact UnderA.abort _
    · next no =>
      refine under_back₂ _ _ _ _ _ _ _ _ fun r z e => ⟨_, rfl, ?_, ?_⟩
      · rintro ⟨a, ha, m⟩
        have : a = x := by
          have ha' : a ∈ (if s.1.table x = none then [x] else []) := ha
          split at ha' <;> simp_all
        exact no (this ▸ m)
      · obtain rfl := Option.some.inj e; rfl
  queried s t _ x a b _ _ e := e.symm
  batch s t hi b _ := by
    subst hi
    show UnderA (PMF.map _ (((fileB s.1.table (maker.draft s.2.1 b)).map _).map _))
      ((failing _ (((looseSteps drafter programmed maker slotsOf slots).batch s.2 s.1 b).map _)).map _)
    rw [loose_batch]
    refine under_back₂ _ _ _ _ _ _ _ _ fun o z e => ?_
    cases o with
    | none => cases e
    | some r =>
      simp only [Option.bind_some] at e
      by_cases fit : (afterFile (Published := Published) drafter programmed slotsOf s.1 s.2 b r).2.misfit
      · have fit' : (afterFile (Published := Published) drafter programmed slotsOf s.1.bare s.2 b r).2.misfit := fit
        simp only [fit', if_true] at e
        cases e
      · have fit' : ¬ (afterFile (Published := Published) drafter programmed slotsOf s.1.bare s.2 b r).2.misfit := fit
        simp only [fit', if_false] at e
        change (if _ then _ else _) = _ at e
        split at e
        · cases e
        · next no =>
          refine ⟨_, rfl, fun bad => bad.elim fit fun ⟨x, hx, m⟩ => no ⟨x, hx, m⟩, ?_⟩
          obtain rfl := Option.some.inj e
          have : inputs (s.1.later ++ r.1.shut) = inputs s.1.later ∪ inputs r.1.shut := Set.ext (inputs_append _ _)
          simp only [afterFile, PubL.bare, this, bareDrafts_append]
          rfl
  batched s t _ x _ a b _ _ e := e.symm
  part s t hi n ask := by
    subst hi
    show UnderA (PMF.map _ ((((looseSteps drafter programmed maker slotsOf slots).part s.2 s.1.bare n ask).map _).map _))
      ((failing _ (((looseSteps drafter programmed maker slotsOf slots).part s.2 s.1 n ask).map _)).map _)
    simp only [looseSteps]
    have hb : s.1.bare.reports = s.1.reports := rfl
    rw [hb]
    cases hr : s.1.reports[n]? with
    | none =>
      simp only [PMF.pure_map, failing, laterTest]
      refine le_of_eq_underA (congrArg PMF.pure ?_)
      simp [PubL.bare, bareDrafts_twice]
      rfl
    | some later =>
      simp only [PMF.map_comp, failing, laterTest]
      have k := bitCheckI_bare drafter slots salts s.1 s.2 n later
      refine le_of_eq_underA ?_
      have e := congrArg (PMF.map fun z : Option (ProofFiles × List Bytes × List Report) × Table × List (Draft Outcome × Option (List Bytes)) × List (List Report) =>
        (some (z.1, ((⟨z.2.1, [], z.2.2.1, z.2.2.2, [], [], False⟩ : PubL Outcome Report), s.2), inputs s.1.later) : Option _)) k
      rw [PMF.map_comp, PMF.map_comp] at e
      refine Eq.trans ?_ (e.symm.trans ?_)
      · rfl
      · congr 1
  parted s t _ n x a b _ _ e := e.symm

/-- **The same with the known inputs counted**: each pair of a batch and an input is paid once. -/
theorem later_counted (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) {inv ok each grow t₀ all δ₀ ε δ} (h : (markedI drafter programmed maker table slotsOf slots).Counted inv ok each grow t₀ δ₀ ε δ)
    {scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0)
    (room : t₀ + q + n * grow ≤ all) :
    ((World.tested _ (laterTest drafter programmed maker table slotsOf slots)).experiment scheduler adversary n).run none ≤ δ₀ + (n * δ + n * (all * ε)) :=
  ((less_marked drafter programmed maker table slotsOf slots salts ok).experiment fits adversary n).trans (h.abort fits bounded room)

end FlashProve.Compiler.Twin2
