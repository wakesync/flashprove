-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/SealedLabel.lean: the label side, a batch. The run with labels of a batch of the sealed world (Hide/Twin2/SealedBatch), written out as a law, is the law
of a batch of the drafted world of the cut maker (Hide/Twin2/Cut) once the salts in the kept drafts are forgotten (label_batch): fresh salts (Honest.Form) are drawn behind the
middle of the batch, and only those of fitted slots are read.
-/
import Hide.Twin2.Cut
import Hide.Twin2.Counted
import Hide.Twin2.Packages
import Hide.Twin2.Resalt
import Hide.Twin2.SealedLoops

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2.Seals
open VerifiableInference HashCore.ZK Prob FlashProve.Compiler.Twin HashCore.Hide.Twin2

variable {ι : Type} {Weights Safeguard Verdict : Type}

theorem idealF_sealG (protocol : Protocol Weights Safeguard Verdict) (at_ : Fin 4 → Option ι) (some_ : ∀ kind, ∃ i, at_ kind = some i) (seat : Seat) (T : Ans) :
    idealF (sealG protocol at_ seat) T = (sealP protocol.safeguard.isSome).map (·, T) := by
  obtain ⟨i0, e0⟩ := some_ 0
  obtain ⟨i1, e1⟩ := some_ 1
  obtain ⟨i2, e2⟩ := some_ 2
  obtain ⟨i3, e3⟩ := some_ 3
  unfold sealG sealP
  simp only [e0, e1, e2, e3, idealF_bind, idealF_com, PMF.bind_map, PMF.map_bind, Function.comp_def, idealF, PMF.pure_map]
  refine congrArg _ (funext fun reply => congrArg _ (funext fun request => congrArg _ (funext fun name => ?_)))
  cases protocol.safeguard.isSome
  · simp [idealF]
  · simp [idealF_com, PMF.bind_map, Function.comp_def]

theorem ix_exists {batches slots batch slot : ℕ} (hb : batch < batches) (hs : slot < slots) (kind : Fin 4) : ∃ i, (ix batch slot kind : Option (Ix batches slots)) = some i :=
  ⟨_, dif_pos ⟨hb, hs⟩⟩

variable {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- If the middle of a batch isn't cut, the masks follow. -/
theorem obind_middle_congr {δ : Type} (secrets : Secrets) (batch : Batch T.Mode) (asks : ℕ) (kept : Kept) (deal : Dealt protocol batch) (labels : List Labels) (table : Table)
    {f g : (List (List Bytes) × Written (protocol batch.mode)) × Table → PMF (Option δ)}
    (h : ∀ made, FollowsAt honest secrets batch deal made.1.2.2.2 → f made = g made) :
    obind (middle honest secrets batch asks kept deal labels table) f = obind (middle honest secrets batch asks kept deal labels table) g := by
  unfold middle obind
  simp only [PMF.bind_bind]
  refine congrArg _ (funext fun tree => congrArg _ (funext fun statements => ?_))
  split_ifs with bound
  · rw [PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun written => ?_)
    simp only [Function.comp_def]
    split_ifs with cut
    · exact h _ cut.2.2
    · rfl
  · rw [PMF.pure_bind, PMF.pure_bind]; rfl

variable (asks : ℕ) (secrets : Secrets) (batches slots : ℕ)

/-- A client's file is fitted to the slot. -/
def FitsAt (batch : Batch T.Mode) (slotOf : ℕ → ℕ) (draft : Draft (OutcomeOf protocol)) (slot : ℕ) : Prop :=
  (((fitted (tailer honest) (protocol batch.mode).slots batch.mode batch.corrupted
    ((toldAt honest secrets batch slotOf).1.1, inside (protocol batch.mode).slots (toldAt honest secrets batch slotOf).1.2) draft).lookup slot).join).isSome = true

/-- What a batch of the sealed world gives, from the tape's deal, the labels, the middle and one draw of four salts for each slot. -/
def labelOut (state : SealedState protocol Report) (batch : Batch T.Mode) (deal : Dealt protocol batch) (labels : List Labels)
    (made : (List (List Bytes) × Written (protocol batch.mode)) × Table) (σ : ℕ → Fin 4 → Salt) :
    Shown (proofsOnly T.Mode (List ProofFiles) Report) × SealedState protocol Report × Ans :=
  let mode := batch.mode
  let count := (protocol mode).slots
  let label (slot : ℕ) : Labels := labels.getD slot default
  let told := toldAt honest secrets batch deal.2
  let now := (told.1.1, inside count told.1.2)
  let blank := draftOf mode made.1.2.1 made.1.1 made.1.2.2.2 label fun _ => ([], [])
  let salts := (List.range count).map fun slot =>
    if FitsAt honest secrets batch deal.2 blank slot then (resalted (σ slot 0) (deal.1.seat slot).salt, resalted (σ slot 3) (deal.1.seat slot).replySalt) else ([], [])
  let shown := batchShown (tailer honest) count mode batch.corrupted now (draftOf mode made.1.2.1 made.1.1 made.1.2.2.2 label fun slot => salts.getD slot default)
  ((mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    { state with drafts := state.drafts ++ [(blank, none)], reports := state.reports ++ [told.2] },
    add made.2 ((List.range count).flatMap fun slot => if FitsAt honest secrets batch deal.2 blank slot then
      [(sealInput (protocol mode) (deal.1.seat slot) default 3 (σ slot 3), label slot 3), (sealInput (protocol mode) (deal.1.seat slot) (label slot 3) 0 (σ slot 0), label slot 0)]
      else []))

/-- Two openings, as one draw of four salts. -/
theorem idealF_open2 {β : Type} (i3 i0 : ι) (x3 x0 : Salt → BitString) (l3 l0 : Digest) (g : Salt → Salt → β) (T : Ans) :
    idealF ((opnAt (some i3) x3 l3).bind fun reply => (opnAt (some i0) x0 l0).bind fun request => .done (g request reply)) T =
      draw4.map fun s => (g (s 0) (s 3), add T [(x3 (s 3), l3), (x0 (s 0), l0)]) := by
  unfold draw4
  simp only [idealF_bind, idealF_opn, PMF.bind_map, PMF.map_bind, Function.comp_def, idealF, PMF.pure_map]
  refine congrArg _ (funext fun s3 => congrArg _ (funext fun s0 => ?_))
  show _ = (unif Salt).bind fun _ => (unif Salt).bind fun _ => PMF.pure (g s0 s3, add T [(x3 s3, l3), (x0 s0, l0)])
  rw [PMF.bind_const, PMF.bind_const]
  rfl

/-- **The run with labels of a batch of the sealed world.** -/
theorem sealed_batch (state : SealedState protocol Report) (batch : Batch T.Mode) (table : Table) (room : state.drafts.length < batches)
    (le : (protocol batch.mode).slots ≤ slots) :
    ((labelRun _ (sealedBatch honest asks secrets batches slots state batch).run table).map fun z => z.1.map fun r => (r.1, r.2, z.2)) =
      (tabled (honest.seededTape batch.mode) table).bind fun tape =>
        (eachP (fun _ => sealP (protocol batch.mode).safeguard.isSome) (List.range (protocol batch.mode).slots)).bind fun labels =>
          obind (middle honest secrets batch asks state.kept.1 (dealt honest secrets batch state.kept.2 tape.1) labels tape.2) fun made =>
            (draws draw4 (List.range (protocol batch.mode).slots)).map fun σ =>
              some (labelOut honest secrets state batch (dealt honest secrets batch state.kept.2 tape.1) labels made σ) := by
  have at_ : ∀ slot ∈ List.range (protocol batch.mode).slots, ∀ kind, ∃ i, (ix state.drafts.length slot kind : Option (Ix batches slots)) = some i :=
    fun slot mem kind => ix_exists room ((List.mem_range.1 mem).trans_le le) kind
  unfold labelRun sealedBatch
  dsimp only [OptionT.run, OptionT.mk]
  rw [idealF_bind, idealF_emb, PMF.map_bind]
  refine congrArg _ (funext fun tape => ?_)
  rw [idealF_bind, idealF_each_mem _ _ fun slot mem T => idealF_sealG _ _ (at_ slot mem) _ T, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun labels => ?_)
  simp only [Function.comp_def]
  unfold middle obind
  simp only [PMF.bind_bind]
  rw [idealF_bind, idealF_emb, PMF.map_bind]
  refine congrArg _ (funext fun tree => ?_)
  rw [idealF_bind, idealF_emb, PMF.map_bind]
  refine congrArg _ (funext fun statements => ?_)
  show (idealF (if ¬ (restFirst (protocol batch.mode) (dealt honest secrets batch state.kept.2 tape.1).1 state.kept.1 tree.1 statements.1).asExperimentStep.QueryBound asks
    then _ else _) _).map _ = _
  split_ifs with bound
  · rw [idealF_bind, idealF_emb, PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun written => ?_)
    simp only [Function.comp_def]
    by_cases cut : written.1.1.length = 2 ∧ written.1.2.2.2 = true ∧ FollowsAt honest secrets batch (dealt honest secrets batch state.kept.2 tape.1)
        (restFiles (protocol batch.mode) (dealt honest secrets batch state.kept.2 tape.1).1 state.kept.1 tree.1 written.1).2.2
    · rw [if_neg (not_not.2 cut)]
      split_ifs with cut'
      · let deal := dealt honest secrets batch state.kept.2 tape.1
        let made := restFiles (protocol batch.mode) deal.1 state.kept.1 tree.1 written.1
        rw [idealF_bind, idealF_each_draws (q := draw4) (d := ([], []))
          (fits := FitsAt honest secrets batch deal.2 (draftOf batch.mode made.1 tree.1 made.2.2 (fun slot => labels.getD slot default) fun _ => ([], [])))
          (g := fun slot s => (resalted (s 0) (deal.1.seat slot).salt, resalted (s 3) (deal.1.seat slot).replySalt))
          (e := fun slot s => [(sealInput (protocol batch.mode) (deal.1.seat slot) default 3 (s 3), labels.getD slot default 3),
            (sealInput (protocol batch.mode) (deal.1.seat slot) (labels.getD slot default 3) 0 (s 0), labels.getD slot default 0)])
          _ _ List.nodup_range ?_ ?_, PMF.bind_map, PMF.map_bind]
        · simp only [Function.comp_def, idealF, PMF.pure_map]
          exact PMF.bind_pure_comp _ _
        · intro slot mem T h
          refine (congrArg (idealF · T) (if_pos h)).trans ?_
          obtain ⟨i3, e3⟩ := at_ slot mem 3
          obtain ⟨i0, e0⟩ := at_ slot mem 0
          rw [e3, e0]
          exact idealF_open2 i3 i0 _ _ _ _ (fun request reply => (resalted request (deal.1.seat slot).salt, resalted reply (deal.1.seat slot).replySalt)) T
        · intro slot mem T h
          exact congrArg (idealF · T) (if_neg h)
      · exact absurd cut cut'
    · rw [if_pos cut]
      split_ifs with cut'
      · exact absurd cut' cut
      · simp only [idealF, PMF.pure_map]
        rfl
  · rw [PMF.pure_bind]
    simp only [idealF, PMF.pure_map]
    rfl

/-! ## The drafted side -/

/-- A draft without the salts of its slots. -/
def blankDraft {Outcome : Type} (draft : Draft Outcome) : Draft Outcome := { draft with slot := fun i => { draft.slot i with salt := [], replySalt := [] } }

/-- The state of the sealed world, with its table, that a state of the drafted world stands for. -/
def forget (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) : SealedState protocol Report × Ans :=
  (⟨s.1.2.1, s.1.2.2.map fun e => (blankDraft e.1, e.2), s.2⟩, s.1.1)

theorem follows_resalt (batch : Batch T.Mode) (l : List ℕ) (σ : ℕ → Fin 4 → Salt) (deal : Dealt protocol batch) (outcome : (protocol batch.mode).Outcome) :
    FollowsAt honest secrets batch (resaltOn l σ deal) outcome ↔ FollowsAt honest secrets batch deal outcome := by
  have h1 : ∀ slot, ((resaltOn l σ deal).1.seat slot).prompt = (deal.1.seat slot).prompt := fun slot => by simp only [resaltOn]; split_ifs <;> rfl
  have h2 : ∀ slot, ((resaltOn l σ deal).1.seat slot).output = (deal.1.seat slot).output := fun slot => by simp only [resaltOn]; split_ifs <;> rfl
  have h3 : ∀ slot, ((resaltOn l σ deal).1.seat slot).masks = (deal.1.seat slot).masks := fun slot => by simp only [resaltOn]; split_ifs <;> rfl
  have h4 : ∀ slot, ((resaltOn l σ deal).1.seat slot).replyMask = (deal.1.seat slot).replyMask := fun slot => by simp only [resaltOn]; split_ifs <;> rfl
  have h5 : ∀ slot, ((resaltOn l σ deal).1.seat slot).verdictMasks = (deal.1.seat slot).verdictMasks := fun slot => by simp only [resaltOn]; split_ifs <;> rfl
  simp only [FollowsAt, h1, h2, h3, h4, h5]
  rfl

/-- The middle of a batch doesn't read the salts of the seats. -/
theorem middle_resalt (batch : Batch T.Mode) (kept : Kept) (l : List ℕ) (σ : ℕ → Fin 4 → Salt) (deal : Dealt protocol batch) (labels : List Labels) (table : Table) :
    middle honest secrets batch asks kept (resaltOn l σ deal) labels table = middle honest secrets batch asks kept deal labels table := by
  unfold middle
  simp only [follows_resalt]
  rfl

theorem swap_obind {α β γ : Type} (p : PMF γ) (m : PMF (Option α)) (F : γ → α → β) :
    (p.bind fun σ => m.map (Option.map (F σ))) = obind m fun a => p.map fun σ => some (F σ a) := by
  unfold obind
  simp only [PMF.map]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun o => ?_)
  cases o with
  | none => exact PMF.bind_const p (PMF.pure none)
  | some a => rfl

/-- What a batch of the drafted world gives, its state forgotten. -/
def draftedOut (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (batch : Batch T.Mode) (deal : Dealt protocol batch) (labels : List Labels)
    (made : (List (List Bytes) × Written (protocol batch.mode)) × Table) : Shown (proofsOnly T.Mode (List ProofFiles) Report) × SealedState protocol Report × Ans :=
  let out := tail (tailer honest) (fun mode => (protocol mode).slots) s batch
    ((draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun slot => ((deal.1.seat slot).salt, (deal.1.seat slot).replySalt),
      toldAt honest secrets batch deal.2), made.2)
  (out.1, forget out.2)

theorem shown_draftOf (count : ℕ) (mode : T.Mode) (requests : List ClientRequest) (now : List Bool × List (Fin count)) (files : ProofFiles) (tree : List (List Bytes))
    (outcome : (protocol mode).Outcome) (label : ℕ → Labels) (salts : ℕ → Bytes × Bytes) :
    (batchShown (tailer honest) count mode requests now (draftOf mode files tree outcome label salts)).1 =
      (files, top tree, fun slot => (label slot 0, label slot 1, label slot 2)) := rfl

theorem blank_draftOf (mode : T.Mode) (files : ProofFiles) (tree : List (List Bytes)) (outcome : (protocol mode).Outcome) (label : ℕ → Labels) (salts : ℕ → Bytes × Bytes) :
    blankDraft (draftOf mode files tree outcome label salts) = draftOf mode files tree outcome label fun _ => ([], []) := rfl

/-- **Only the salts of the slots that are fitted are read.** -/
theorem out_eq (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (batch : Batch T.Mode) (tape : Tape batch.mode) (labels : List Labels)
    (made : (List (List Bytes) × Written (protocol batch.mode)) × Table) (σ : ℕ → Fin 4 → Salt)
    (follow : FollowsAt honest secrets batch (dealt honest secrets batch s.1.2.1.2 tape) made.1.2.2.2) :
    draftedOut honest secrets s batch (resaltOn (List.range (protocol batch.mode).slots) σ (dealt honest secrets batch s.1.2.1.2 tape)) labels made =
      labelOut honest secrets (forget s).1 batch (dealt honest secrets batch s.1.2.1.2 tape) labels made σ := by
  have follow' : honest.MasksFollow (beforeOf secrets s.1.2.1.2 batch) tape made.1.2.2.2 := follow
  have fits : ∀ slot, FitsAt honest secrets batch (honest.slot tape)
      (draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun _ => ([], [])) slot ↔ Fitted honest secrets batch tape slot :=
    fun slot => isSome_told follow' rfl slot
  have lt : ∀ slot, Fitted honest secrets batch tape slot → slot < (protocol batch.mode).slots := by
    rintro slot ⟨member, mem, rfl, -⟩
    exact (follow'.1 member (mem_shown mem)).1
  have left : ∀ slot, Fitted honest secrets batch tape slot → (draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun slot =>
      (((resaltOn (List.range (protocol batch.mode).slots) σ (dealt honest secrets batch s.1.2.1.2 tape)).1.seat slot).salt,
        ((resaltOn (List.range (protocol batch.mode).slots) σ (dealt honest secrets batch s.1.2.1.2 tape)).1.seat slot).replySalt)).slot slot =
      ⟨labels.getD slot default 0, labels.getD slot default 1, labels.getD slot default 2, labels.getD slot default 3,
        resalted (σ slot 0) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).salt,
        resalted (σ slot 3) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).replySalt, neighbours made.1.1 [slot]⟩ := fun slot h => by
    simp only [draftOf, resaltOn, List.mem_range, lt slot h, if_true]
    rfl
  have right : ∀ slot, Fitted honest secrets batch tape slot → (draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun slot =>
      ((List.range (protocol batch.mode).slots).map fun slot =>
        if FitsAt honest secrets batch (honest.slot tape)
          (draftOf batch.mode made.1.2.1 made.1.1 made.1.2.2.2 (fun slot => labels.getD slot default) fun _ => ([], [])) slot then
          (resalted (σ slot 0) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).salt,
            resalted (σ slot 3) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).replySalt) else ([], [])).getD slot default).slot slot =
      ⟨labels.getD slot default 0, labels.getD slot default 1, labels.getD slot default 2, labels.getD slot default 3,
        resalted (σ slot 0) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).salt,
        resalted (σ slot 3) ((proverOf honest secrets s.1.2.1.2 batch tape).seat slot).replySalt, neighbours made.1.1 [slot]⟩ := fun slot h => by
    have yes := (fits slot).2 h
    unfold draftOf at yes
    simp only [draftOf, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range (lt slot h), Option.map_some, Option.getD_some,
      yes, if_true]
  unfold draftedOut labelOut tail forget
  dsimp only
  rw [shown_draftOf, shown_draftOf]
  refine congrArg₂ Prod.mk (congrArg (Prod.mk _) (congrArg (Prod.mk _) ?_)) (congrArg₂ Prod.mk ?_ ?_)
  · refine (shown_told follow' rfl).trans (Eq.trans ?_ (shown_told follow' rfl).symm)
    refine List.map_congr_left fun member mem => ?_
    by_cases passes : Passes honest secrets batch member
    · have h : Fitted honest secrets batch tape (honest.slot tape member.2) := ⟨member, mem, rfl, passes⟩
      rw [if_pos passes, if_pos passes]
      exact congrArg (fun leaf => (member.1.1, honest.slot tape member.2, some (fitSeat (protocol batch.mode) leaf _ _).1)) ((left _ h).trans (right _ h).symm)
    · rw [if_neg passes, if_neg passes]
  · rw [List.map_append, List.map_singleton, blank_draftOf]
    rfl
  · refine (programAll_eq _ _).trans (congrArg (add made.2) ?_)
    refine (congrArg (List.map _) (points_told follow' rfl)).trans ?_
    rw [List.map_flatMap]
    refine List.flatMap_congr fun slot _ => ?_
    by_cases h : Fitted honest secrets batch tape slot
    · rw [if_pos h]
      refine Eq.trans ?_ (if_pos ((fits slot).2 h)).symm
      exact (congrArg (fun leaf => (fitSeat (protocol batch.mode) leaf _ slot).2.map fun point => (bits point.1, point.2)) (left slot h)).trans
        (fitSeat_entries _ _ (labels.getD slot default) _ _ _ _)
    · rw [if_neg h]
      exact (if_neg fun f => h ((fits slot).1 f)).symm

/-- **A batch**: the drafted world of the cut maker, its state forgotten, has the law of the run with labels. -/
theorem label_batch {admits sizes} (form : honest.Form admits sizes) (live : Bool) (values : Table) (first : ℕ)
    (s : DraftedState (Kept × T.Randomness) (OutcomeOf protocol) Report) (batch : Batch T.Mode) (room : s.1.2.2.length < batches) :
    (((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) first).batch s batch).run.map
        (Option.map fun x => (x.1, forget x.2))) =
      ((ranWorld (sealedWorld honest asks live secrets batches sizes.slots) labelRun values).batch (forget s) batch).run := by
  have quiet : ∀ table : Table, tabled (honest.seededTape batch.mode) table = (lawOf (honest.seededTape batch.mode)).map (·, table) :=
    fun table => answeredBy_quiet Table.answer _ _ table (form.draws.2 batch.mode)
  refine Eq.trans ?_ (sealed_batch honest asks secrets batches sizes.slots (forget s).1 batch (forget s).2 (by simpa [forget] using room) (form.slots batch.mode).2).symm
  let Φ : Dealt protocol batch → PMF (Option (Shown (proofsOnly T.Mode (List ProofFiles) Report) × SealedState protocol Report × Ans)) := fun deal =>
    (eachP (fun _ => sealP (protocol batch.mode).safeguard.isSome) (List.range (protocol batch.mode).slots)).bind fun labels =>
      (middle honest secrets batch asks s.1.2.1.1 deal labels s.1.1).map (Option.map (draftedOut honest secrets s batch deal labels))
  have left : (((draftedA (tailer honest) (serviceCut honest secrets asks) values (fun mode => (protocol mode).slots) first).batch s batch).run.map
      (Option.map fun x => (x.1, forget x.2))) = ((lawOf (honest.seededTape batch.mode)).map (dealt honest secrets batch s.1.2.1.2)).bind Φ := by
    show ((((tabled (honest.seededTape batch.mode) s.1.1).bind fun tape =>
      cutFrom honest secrets batch asks s.1.2.1.1 (dealt honest secrets batch s.1.2.1.2 tape.1) tape.2).map _).map _) = _
    rw [quiet, PMF.bind_map, PMF.bind_map, PMF.map_bind, PMF.map_bind]
    refine congrArg _ (funext fun tape => ?_)
    simp only [Function.comp_def, cutFrom, Φ, PMF.map_bind, PMF.map_comp]
    refine congrArg _ (funext fun labels => congrArg (PMF.map · _) (funext fun o => ?_))
    cases o <;> rfl
  rw [left]
  have fresh := resalt_law honest form batch.mode secrets s.1.2.1.2 (batch.members.map fun member => (member.1.prompt, member.1.output))
  rw [show (lawOf (honest.seededTape batch.mode)).map (dealt honest secrets batch s.1.2.1.2) = _ from fresh, PMF.bind_bind]
  show _ = (tabled (honest.seededTape batch.mode) s.1.1).bind _
  rw [quiet, PMF.bind_map]
  refine congrArg _ (funext fun tape => ?_)
  rw [PMF.bind_map]
  simp only [Function.comp_def, Φ]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun labels => ?_)
  refine Eq.trans (congrArg _ (funext fun σ => congrArg (PMF.map _) (middle_resalt honest asks secrets batch _ _ σ _ labels _))) ?_
  refine (swap_obind _ _ _).trans (obind_middle_congr honest secrets batch asks _ _ labels _ fun made follow => ?_)
  exact congrArg (PMF.map · _) (funext fun σ => congrArg some (out_eq honest secrets s batch tape labels made σ follow))

end FlashProve.Compiler.Twin2.Seals
