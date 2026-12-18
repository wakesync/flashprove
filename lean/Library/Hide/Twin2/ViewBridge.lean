-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/ViewBridge.lean: from world I (DraftedI) to the world of honest views (Loose), over letters for what the files make public.
-/
import Hide.Twin2.DraftedI
import Hide.Twin2.Swap
import Hide.Twin2.Loose

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β : Type}

/-- One answer for each input. -/
def Functional (entries : Entries) : Prop := ∀ e ∈ entries, ∀ e' ∈ entries, e.1 = e'.1 → e.2 = e'.2

theorem lookup_some_of_mem : ∀ {l : Entries} {x : BitString} {d : Digest}, (x, d) ∈ l → ∃ d', l.lookup x = some d'
  | (y, e) :: rest, x, d, mem => by
    by_cases same : x = y
    · exact ⟨e, by simp [same]⟩
    · rw [List.lookup_cons, beq_false_of_ne same]
      exact lookup_some_of_mem ((List.mem_cons.1 mem).resolve_left fun q => same (congrArg Prod.fst q))

/-- The order and the repeats of such entries don't matter. -/
theorem add_same {a b : Entries} (functional : Functional a) (same : ∀ e, e ∈ a ↔ e ∈ b) (t : Table) : add t a = add t b := by
  funext x
  rw [add_apply, add_apply]
  congr 1
  cases h : a.lookup x with
  | some d =>
    obtain ⟨d', h'⟩ := lookup_some_of_mem ((same _).1 (mem_of_lookup a x d h))
    exact (congrArg some (functional _ (mem_of_lookup a x d h) _ ((same _).2 (mem_of_lookup b x d' h')) rfl)).trans h'.symm
  | none =>
    cases h' : b.lookup x with
    | none => rfl
    | some d => obtain ⟨_, q⟩ := lookup_some_of_mem ((same _).2 (mem_of_lookup b x d h')); rw [h] at q; cases q

theorem Filed.Goes.functional {file : Filed α} {t : Table} (goes : file.Goes t) : Functional (file.now ++ file.again) := by
  have new (e) (mem : e ∈ file.now) : t e.1 = none := goes.1.2 e (List.mem_append_left _ mem)
  intro e mem e' mem' same
  rcases List.mem_append.1 mem with a | a <;> rcases List.mem_append.1 mem' with b | b
  · exact congrArg Prod.snd (List.inj_on_of_nodup_map goes.1.1 (List.mem_append_left _ a) (List.mem_append_left _ b) same)
  · exact absurd ((same ▸ goes.2 e' b).symm.trans (new e a)) nofun
  · exact absurd ((goes.2 e a).symm.trans (same.symm ▸ new e' b : t e.1 = none)) nofun
  · exact Option.some.inj ((goes.2 e a).symm.trans (same ▸ goes.2 e' b))

/-- A file on the public table: its questions, then what it makes public. -/
def fileP (t : Table) (law : FileLaw α) : PMF (Option (α × Table)) :=
  obind law fun program => (onTable program t).map fun r => if Functional (r.1.now ++ r.1.again) then some (r.1.result, add r.2 (r.1.now ++ r.1.again)) else none

theorem askI_public (t : Table) (hidden : Entries) (x : BitString) : Under (askI t hidden x) (t.answer x) := by
  unfold askI
  split_ifs
  exacts [Under.abort _, Under.of_map _]

theorem runI_public (hidden : Entries) : ∀ (program : DeterministicOracleAlgorithm α) (t : Table), Under (runI hidden program t) (onTable program t)
  | .done _, _ => Under.pure _
  | .query x next, t => (askI_public t hidden x).bind fun r _ => runI_public hidden (next r.1) r.2

theorem fileI_public (programmed : BitString → Prop) (t : Table) (hidden : Entries) (law : FileLaw α) :
    UnderA ((fileI programmed t hidden law).map (Option.map fun r => (r.1, r.2.1))) (fileP t law) := by
  rw [fileI, obind_map]
  refine obind_underA fun program => ?_
  rw [obind_map, ← PMF.bind_pure_comp, ← obind_map_some]
  refine UnderA.bind (toA (runI_public hidden program t)) fun r _ => ?_
  rw [PMF.pure_map]
  by_cases goes : r.1.Goes (layer r.2 (tableOf hidden)) ∧ r.1.Dark programmed
  · simp only [Function.comp, if_pos goes, if_pos goes.1.functional]
    exact UnderA.refl _
  · rw [if_neg goes]
    exact UnderA.abort _

/-! ## The same world over another record of what is kept -/

section image
variable {I : Interface} {Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

theorem steps_image {m : Type → Type} [Monad m] [LawfulMonad m] {W' W : World m I} (φ : W'.State → W.State) (draw : W'.draw = W.draw)
    (query : ∀ s x, (fun r => (r.1, φ r.2)) <$> W'.query s x = W.query (φ s) x) (batch : ∀ s b, (fun r => (r.1, φ r.2)) <$> W'.batch s b = W.batch (φ s) b)
    (part : ∀ s n a, (fun r => (r.1, φ r.2)) <$> W'.part s n a = W.part (φ s) n a) (scheduler) (adversary : Adversary I) :
    ∀ n view s, W'.steps scheduler adversary n view s = W.steps scheduler adversary n view (φ s) := by
  induction adversary with
  | stop => exact fun _ _ _ => rfl
  | query x next ih => intro n view s; simp only [World.steps, ← query, bind_map_left, ih]
  | sample b next ih => intro n view s; simp only [World.steps, draw, ih]
  | askPart i a next ih => intro n view s; simp only [World.steps, ← part, bind_map_left, ih]
  | nextBatch next ih =>
    intro n view s
    cases n with
    | zero => rfl
    | succ n =>
      simp only [World.steps]
      cases scheduler view <;> simp only [← batch, bind_map_left, ih]

theorem map_run (f : α → β) (x : OptionT PMF α) : f <$> x = OptionT.mk (x.run.map (Option.map f)) := by
  rw [← bind_pure_comp]
  refine congrArg (PMF.bind x.run) (funext fun o => ?_)
  cases o <;> rfl

/-- A law of files with a map on the results. -/
def mapFile (κ : α → β) (law : FileLaw α) : FileLaw β :=
  law.map (Option.map fun program => program.bind fun f => .done ⟨κ f.result, f.now, f.shut, f.again⟩)

theorem runI_map (hidden : Entries) (g : α → β) : ∀ (program : DeterministicOracleAlgorithm α) (t : Table),
    runI hidden (program.bind fun a => .done (g a)) t = (runI hidden program t).map (Option.map fun r => (g r.1, r.2))
  | .done a, t => (PMF.pure_map (Option.map fun r : α × Table => (g r.1, r.2)) (some (a, t))).symm
  | .query x next, t => (congrArg (obind (askI t hidden x)) (funext fun r : Digest × Table => runI_map hidden g (next r.1) r.2)).trans (obind_map _ _ _).symm

theorem obind_mapped {γ : Type} (p : PMF (Option α)) (g : α → β) (f : β → PMF (Option γ)) : obind (p.map (Option.map g)) f = obind p fun a => f (g a) :=
  (PMF.bind_map _ _ _).trans (congrArg (PMF.bind p) (funext fun o => by cases o <;> rfl))

theorem fileI_mapFile (programmed : BitString → Prop) (t : Table) (hidden : Entries) (κ : α → β) (law : FileLaw α) :
    fileI programmed t hidden (mapFile κ law) = (fileI programmed t hidden law).map (Option.map fun r => (κ r.1, r.2)) := by
  rw [fileI, mapFile, obind_mapped, fileI, obind_map]
  refine congrArg (obind law) (funext fun program => ?_)
  rw [runI_map, obind_mapped, obind_map]
  refine congrArg (obind _) (funext fun r => ?_)
  rw [PMF.pure_map]
  refine congrArg PMF.pure ?_
  by_cases goes : r.1.Goes (layer r.2 (tableOf hidden)) ∧ r.1.Dark programmed
  · exact (if_pos goes).trans (by rw [if_pos goes]; rfl)
  · exact (if_neg goes).trans (by rw [if_neg goes]; rfl)

/-- **If M keeps an image of what M' keeps, and drafts read the image only, the two worlds have one experiment.** -/
theorem draftedI_image (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) {M' M : MakerI Mode Published Outcome Report}
    (κ : M'.Kept → M.Kept) (start : mapFile (fun r => (r.1, r.2.1, κ r.2.2)) M'.start = M.start) (draft : ∀ k b, M'.draft k b = M.draft (κ k) b)
    (table slotsOf slots scheduler adversary n) :
    (draftedI drafter programmed M' table slotsOf slots).experiment scheduler adversary n = (draftedI drafter programmed M table slotsOf slots).experiment scheduler adversary n := by
  let φ (s : StateI M'.Kept Outcome Report) : StateI M.Kept Outcome Report := ⟨s.table, s.hidden, κ s.kept, s.drafts, s.reports⟩
  have both {A B C D : Type} (p : PMF (Option A)) (f : A → B) (g : B → C) (k : A → C) (e : ∀ a, g (f a) = k a) :
      (p.map (Option.map f)).map (Option.map g) = p.map (Option.map k) :=
    (PMF.map_comp _ _ _).trans (congrArg (PMF.map · p) (funext fun o => by cases o; exacts [rfl, congrArg some (e _)]))
  have steps := steps_image (W' := draftedI drafter programmed M' table slotsOf slots) (W := draftedI drafter programmed M table slotsOf slots) φ rfl
    (fun s x => (map_run _ _).trans (both (D := Unit) _ _ _ _ fun _ => rfl))
    (fun s b => (map_run _ _).trans ((both (D := Unit) _ _ _ _ fun _ => rfl).trans (by show _ = PMF.map _ (fileI programmed s.table s.hidden (M.draft (κ s.kept) b)); rw [← draft]; rfl)))
    (fun s n a => (map_run _ _).trans (by
      show PMF.map _ (match s.reports[n]? with | none => _ | some later => _) = (match s.reports[n]? with | none => _ | some later => _)
      cases s.reports[n]? with
      | none => exact PMF.pure_map _ _
      | some later =>
        refine (PMF.map_comp _ _ _).trans ?_
        unfold bitCheckI
        show PMF.map _ (match s.drafts[n]? with | none => _ | some (draft, some files) => _ | some (draft, none) => _) =
          PMF.map _ (match s.drafts[n]? with | none => _ | some (draft, some files) => _ | some (draft, none) => _)
        rcases s.drafts[n]? with _ | ⟨draft, _ | files⟩
        · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
        · exact (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))
        · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl)))) scheduler
  have first : (fun r => (r.1, r.2.1, φ r.2.2)) <$> (draftedI drafter programmed M' table slotsOf slots).start = (draftedI drafter programmed M table slotsOf slots).start := by
    refine (map_run _ _).trans ((both (D := Unit) _ _ _ _ fun _ => rfl).trans ?_)
    show _ = PMF.map _ (fileI programmed table [] M.start)
    rw [← start, fileI_mapFile]
    exact Eq.symm (both (D := Unit) _ _ _ _ fun _ => rfl)
  rw [World.experiment, World.experiment, ← first]
  exact (bind_congr fun r => steps _ _ _ _).trans (Eq.symm ((bind_map_left _ _ _).trans rfl))

end image

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome : Type} {Tape : T.Mode → Type} {verdictOf : Report → Option Verdict}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report)

/-- What the files make public, from the views: kernels on the public table. -/
structure Render (Outcome : Type) where
  Ahead : Type
  AheadOf : T.Mode → Type
  Kept : Type
  law : PMF Ahead
  lawAt : ∀ mode, PMF (AheadOf mode)
  coins : Ahead → ℕ → SetupCoins
  tosses : ∀ mode, AheadOf mode → Tosses
  start : Ahead → Object honest → PMF ((Commitment × List ProofFiles × Kept) × Table)
  draft : Kept → (b : Batch T.Mode) → AheadOf b.mode → View (protocol := protocol) (Report := Report) b.mode → Table → PMF (Draft Outcome × Table)

variable {honest} (R : Render honest Outcome) (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (slotsOf : T.Mode → ℕ) (slots : ℕ)

/-- A draft without the salts of the seats from the given slot on. -/
def trim (n : ℕ) (draft : Draft Outcome) : Draft Outcome :=
  { draft with slot := fun s => { draft.slot s with salt := if s < n then (draft.slot s).salt else [], replySalt := if s < n then (draft.slot s).replySalt else [] } }

/-- The tail; it keeps the draft without the seats' salts, which no bit check reads. -/
def tailP {Kept : Type} (s : DraftedState Kept Outcome Report) (b : Batch T.Mode) (made : (Draft Outcome × Told Report) × Table) :
    Shown (proofsOnly T.Mode (List ProofFiles) Report) × DraftedState Kept Outcome Report :=
  let r := tail drafter slotsOf s b made
  (r.1, (r.2.1.1, s.1.2.1, s.1.2.2 ++ [(trim 0 made.1.1, none)]), r.2.2)

theorem fitted_trim (n : ℕ) (mode requests now) (draft : Draft Outcome) : fitted drafter n mode requests now (trim n draft) = fitted drafter n mode requests now draft :=
  List.map_congr_left fun ((request, passes), slot) _ => by simp only [Drafter.fit, trim, if_pos slot.2]

theorem tailP_trim {Kept : Type} (s : DraftedState Kept Outcome Report) (b : Batch T.Mode) (draft told table) :
    tailP drafter slotsOf s b ((trim (slotsOf b.mode) draft, told), table) = tailP drafter slotsOf s b ((draft, told), table) := by
  simp only [tailP, tail, batchShown, batchPoints, fitted_trim]
  simp [trim]

/-- A bit check on the public table. -/
def bitCheckP {Kept : Type} (s : DraftedState Kept Outcome Report) (batch : ℕ) (reports : List Report) :
    PMF (Option (ProofFiles × List Bytes × List Report) × DraftedState Kept Outcome Report) :=
  match s.1.2.2[batch]? with
  | none => PMF.pure (none, s)
  | some (draft, some files) => PMF.pure (some (draft.files, files, reports), s)
  | some (draft, none) => (lawOf (drafter.salts draft)).map fun salted =>
    let opened := opened drafter slots draft salted.1 reports
    (some (draft.files, opened.map (·.1), reports),
      (programAll s.1.1 (opened.map (·.2) ++ salted.2), s.1.2.1, s.1.2.2.set batch (draft, some (opened.map (·.1)))), s.2)

/-- The frame: the simulator's second half over the rendered drafts. -/
@[reducible] def Render.frame : Frame honest where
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

variable (string : List Bytes) (secrets : Secrets)
  (seen : (ℕ → SetupCoins) → T.Randomness → (b : Batch T.Mode) → Tosses → PMF (Option (View (protocol := protocol) (Report := Report) b.mode)))

/-- The public side of a maker's files is rendered from honest views. -/
structure MakerViews (slotsOf : T.Mode → ℕ) (M : MakerI T.Mode (List ProofFiles) Outcome Report) (table : Table) (ok : Batch T.Mode → Prop) where
  pub : M.Kept → R.Kept
  origin : M.Kept → R.Ahead × T.Randomness
  good : M.Kept → Prop
  started : ∀ r, fileP table M.start (some r) ≠ 0 → good r.1.2.2
  start : UnderA ((fileP table M.start).map (Option.map fun r => (((r.1.1, r.1.2.1, pub r.1.2.2), r.2), origin r.1.2.2)))
    (R.law.bind fun ahead => obind (keptLaw (lawOf honest.sample) (honest.KeptOffline honest.first secrets string (R.coins ahead)) id) fun randomness =>
      (R.start ahead (cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (R.coins ahead) randomness))).map fun made => some (made, ahead, randomness))
  draft : ∀ k, good k → ∀ b, ok b → ∀ t, UnderA ((fileP t (M.draft k b)).map (Option.map fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2)))
    ((R.lawAt b.mode).bind fun own => obind (seen (R.coins (origin k).1) (origin k).2 b (R.tosses _ own)) fun v =>
      (R.draft (pub k) b own v t).map fun made => some ((made.1, v.2.2), made.2))

variable {R string secrets seen} {M : MakerI T.Mode (List ProofFiles) Outcome Report} {table : Table} {ok : Batch T.Mode → Prop}

variable {slotsOf} in
def MakerViews.state (h : MakerViews R string secrets seen slotsOf M table ok) (s : StateI M.Kept Outcome Report) :
    (R.Ahead × T.Randomness) × DraftedState R.Kept Outcome Report := (h.origin s.kept, (s.table, h.pub s.kept, s.drafts.map fun d => (trim 0 d.1, d.2)), s.reports)

/-- **World I lies under the world of honest views**, step by step. -/
theorem MakerViews.world (programmed : BitString → Prop) (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (h : MakerViews R string secrets seen slotsOf M table ok) :
    WorldUnderA (draftedI drafter programmed M table slotsOf slots) ((R.frame drafter slotsOf slots).plain string secrets seen) h.state (fun s => h.good s.kept) ok where
  start := by
    have first : UnderA ((fileI programmed table [] M.start).map (Option.map fun r => (((r.1.1, r.1.2.1, h.pub r.1.2.2), r.2.1), h.origin r.1.2.2))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))).symm) _))
        (((UnderA.map (fileI_public programmed table [] M.start) fun r => (((r.1.1, r.1.2.1, h.pub r.1.2.2), r.2), h.origin r.1.2.2)).trans h.start) a)
    refine (lift_stepA first _ _ (fun x => (x.1.1.1, x.1.1.2.1, x.2, ((x.1.2, x.1.1.2.2, []), []))) fun _ _ => rfl).trans (le_of_eq_underA ?_)
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun ahead => (obind_map _ _ _).trans (congrArg (obind _) (funext fun randomness => ?_)))
    exact (PMF.map_comp _ _ _).trans (Eq.symm ((PMF.map_comp _ _ _).trans rfl))
  started x ne := by
    obtain ⟨made, mass, rfl⟩ := map_support ne
    exact h.started _ (UnderA.mass (fileI_public programmed table [] M.start) (map_mass (fun r => (r.1, r.2.1)) mass))
  draw _ := UnderA.refl _
  query s _ input := by
    refine (lift_step (ψ := id) (q := s.table.answer input) (by rw [Option.map_id_fun, PMF.map_id]; exact askI_public s.table s.hidden input) _ _
      (fun z => (z.1, h.origin s.kept, (z.2, h.pub s.kept, s.drafts.map fun d => (trim 0 d.1, d.2)), s.reports)) fun _ => rfl).trans (le_of_eq_underA ?_)
    exact Eq.symm ((PMF.map_comp _ _ _).trans rfl)
  queried s good input x ne := by
    obtain ⟨made, -, rfl⟩ := map_support ne
    exact good
  batch s good b okb := by
    have first : UnderA ((fileI programmed s.table s.hidden (M.draft s.kept b)).map (Option.map fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2.1))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe ((PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))).symm) _))
        (((UnderA.map (fileI_public programmed s.table s.hidden (M.draft s.kept b)) fun r => ((trim (slotsOf b.mode) r.1.1, r.1.2), r.2)).trans (h.draft s.kept good b okb s.table)) a)
    refine (lift_stepA first _ _ (fun made => ((tailP drafter slotsOf (h.state s).2 b made).1, h.origin s.kept, (tailP drafter slotsOf (h.state s).2 b made).2))
      fun r _ => ?_).trans (le_of_eq_underA ?_)
    · simp only [tailP_trim]
      simp only [tailP, tail, MakerViews.state, List.map_append]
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
      simp only [MakerViews.state, List.getElem?_map]
      rcases s.drafts[n]? with _ | ⟨draft, _ | files⟩
      · exact (PMF.pure_map _ _).trans (Eq.symm ((PMF.pure_map _ _).trans rfl))
      · simp only [Option.map_some, salts, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun salted => ?_)
        exact congrArg (fun l => some (_, h.origin s.kept, (_, h.pub s.kept, l), s.reports)) List.map_set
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

variable {leak admits bounds} (hides : honest.Hides leak admits bounds) (told : Batch T.Mode → PMF (BatchLeak Report))

/-- **World I lies under J but for overload.** -/
theorem MakerViews.slack (programmed : BitString → Prop) (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (h : MakerViews R string secrets seen slotsOf M table ok) (starts : honest.Starts secrets string)
    (under : ∀ coins, ∀ randomness ∈ (lawOf honest.sample).support, honest.KeptOffline honest.first secrets string coins randomness → ∀ b, ok b → ∀ tosses,
      Under (seen coins randomness b tosses) (online hides string told (honest.offline honest.first secrets string coins randomness) b tosses))
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary) {n most : ℕ} (few : n ≤ most) (event) :
    (∑' a, Set.indicator event (fun a => ((draftedI drafter programmed M table slotsOf slots).experiment scheduler adversary n).run (some a)) a) ≤
      eventProbability (((R.frame drafter slotsOf slots).freeRun hides string told scheduler adversary n).map (·.1)) event +
        overload (protocol honest.first).model.copies bounds.serves most :=
  le_trans (ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator ((h.world drafter slotsOf slots programmed salts).experiment fits adversary n a))
    (plain_slack hides _ told fits starts under adversary few event)

end FlashProve.Compiler.Twin2
