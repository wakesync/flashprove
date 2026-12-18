-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LooseL.lean: the loose world with links (Hide/Twin2/LooseI): a link is a file whose hidden entries join the start's. World I with links aborts no more often than the loose world
under the tests, kind by kind; misfits and the hidden inputs of batches are bounded in the marked world with links. Nothing here bounds a probability of a file.
About definitions, not programs.
-/
import Hide.Twin2.LessL
import Hide.Twin2.MarkedI
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α LinkFile Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- A test that fires more often costs more. -/
theorem tested_mono {I : Interface} {W : World (OptionT PMF) I} {a b : Test W} (start : ∀ x, a.start x → b.start x) (query : ∀ s i x, a.query s i x → b.query s i x)
    (batch : ∀ s i x, a.batch s i x → b.batch s i x) (part : ∀ s n i x, a.part s n i x → b.part s n i x) (scheduler adversary n) :
    ((World.tested W a).experiment scheduler adversary n).run none ≤ ((World.tested W b).experiment scheduler adversary n).run none := by
  have step : ∀ {X Y : Type} (p : PMF (Option X)) {bad bad' : X → Prop} (f : X → Y), (∀ x, bad x → bad' x) →
      UnderA ((failing bad' p).map (Option.map f)) ((failing bad p).map (Option.map f)) := fun p bad bad' f h => by
    refine UnderA.map (under_common p fun o y e => ?_) f
    cases o with
    | none => cases e
    | some x =>
      simp only [Option.bind_some] at e ⊢
      split at e
      · cases e
      · next no => rw [if_neg fun m => no (h x m)]; exact e
  exact Less.experiment (A := World.tested W a) (B := World.tested W b) (ψ := id) (χ := id) (inv := Eq) (ok := fun _ => True) ⟨step _ _ start, fun _ _ _ _ e => e, fun _ _ => le_rfl, fun s _ e i => by subst e; exact step _ _ (query s i), fun _ _ _ _ _ _ _ _ e => e,
    fun s _ e i _ => by subst e; exact step _ _ (batch s i), fun _ _ _ _ _ _ _ _ _ e => e, fun s _ e n i => by subst e; exact step _ _ (part s n i), fun _ _ _ _ _ _ _ _ _ e => e⟩ (fun _ _ _ => trivial) adversary n

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ) (link : maker.Kept → ℕ → FileLaw (LinkFile × maker.Kept)) (budget : LinkBudget)

/-- A link's step from its file: what is kept is replaced, its hidden entries join the start's. -/
def afterLink {Kept : Type} (s : PubL Outcome Report × Kept × Entries) (r : Filed (LinkFile × Kept) × Table × List BitString) : LinkFile × PubL Outcome Report × Kept × Entries :=
  (r.1.result.1, ⟨add r.2.1 (r.1.now ++ r.1.again), s.1.later, s.1.drafts, s.1.reports, r.2.2, (r.1.now ++ r.1.shut).map (·.1),
    ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf s.2.2)) ∧ r.1.Dark programmed)⟩, r.1.result.2, s.2.2 ++ r.1.shut)

def looseLink (s : (looseI drafter programmed maker table slotsOf slots).State) (n : ℕ) : OptionT PMF (LinkFile × (looseI drafter programmed maker table slotsOf slots).State) :=
  OptionT.mk ((fileB s.1.table (link s.2.1 n)).map (Option.map (afterLink programmed s)))

/-- **The loose world with links.** -/
def looseL : World (OptionT PMF) ((proofsOnly Mode Published Report).withLinks LinkFile) :=
  (looseI drafter programmed maker table slotsOf slots).withLinks (looseLink drafter programmed maker table slotsOf slots link) budget

/-- A misfit, or a question or an own input among the hidden inputs of earlier batches. -/
def laterW {Kept : Type} : Watch (PubL Outcome Report × Kept × Entries) where
  start s := s.1.misfit
  query s y := ∃ x ∈ y.1.asked, x ∈ inputs s.1.later
  file s y := y.1.misfit ∨ ∃ x ∈ y.1.asked ++ y.1.own, x ∈ inputs s.1.later

/-- A question among those hidden inputs of the start and the links so far that a class admits. -/
def firstW {Kept : Type} (cls : Kept × Entries → BitString → Prop) : Watch (PubL Outcome Report × Kept × Entries) where
  start _ := False
  query s y := ∃ x ∈ y.1.asked, x ∈ inputs s.2.2 ∧ cls s.2 x
  file s y := ∃ x ∈ y.1.asked, x ∈ inputs s.2.2 ∧ cls s.2 x

/-- The loose world with links under a watch. -/
def watchedL (w : Watch (PubL Outcome Report × maker.Kept × Entries)) : World (OptionT PMF) ((proofsOnly Mode Published Report).withLinks LinkFile) :=
  World.tested (looseL drafter programmed maker table slotsOf slots link budget) (w.linked (looseI drafter programmed maker table slotsOf slots) (looseLink drafter programmed maker table slotsOf slots link) budget)

/-! ## World I reads its hidden entries as a table -/

def seenI {Kept : Type} (s : StateI Kept Outcome Report) : Table × Table × Kept × List (Draft Outcome × Option (List Bytes)) × List (List Report) :=
  (s.table, tableOf s.hidden, s.kept, s.drafts, s.reports)

theorem askI_congr {h h' : Entries} (e : tableOf h = tableOf h') (t : Table) (x : BitString) : askI t h x = askI t h' x := by
  have : Hit t h x = Hit t h' x := by simp only [Hit, e]
  simp only [askI, this]

theorem runI_congr {h h' : Entries} (e : tableOf h = tableOf h') : ∀ (program : DeterministicOracleAlgorithm α) (t : Table), runI h program t = runI h' program t
  | .done _, _ => rfl
  | .query x next, t => by simp only [runI, askI_congr e, runI_congr e (next _)]

theorem fileI_congr {h h' : Entries} (e : tableOf h = tableOf h') (t : Table) (law : FileLaw α) {Z : Type} (f : α × Table × Entries → Z) (g : α × Table × Entries → Z)
    (same : ∀ a u shut, f (a, u, h ++ shut) = g (a, u, h' ++ shut)) : (fileI programmed t h law).map (Option.map f) = (fileI programmed t h' law).map (Option.map g) := by
  unfold fileI
  rw [obind_map, obind_map]
  congr 1; funext program
  rw [obind_map, obind_map, runI_congr e]
  congr 1; funext r
  rw [PMF.pure_map, PMF.pure_map, e]
  split
  · exact congrArg (fun z => PMF.pure (some z)) (same _ _ _)
  · rfl

theorem lift_seen {X Y A B C : Type} {q : PMF (Option Y)} {p p' : PMF (Option X)} {χ : Y → A × B} {ι : X → A × B} (ψ : B → C) (h : UnderA (q.map (Option.map χ)) (p'.map (Option.map ι)))
    {f : X → A × C} (e : p'.map (Option.map fun x => ((ι x).1, ψ (ι x).2)) = p.map (Option.map f)) :
    UnderA (q.map (Option.map fun y => ((χ y).1, ψ (χ y).2))) (p.map (Option.map f)) := by
  have := UnderA.map h fun z => (z.1, ψ z.2)
  rw [maps_one, maps_one] at this
  exact e ▸ this

theorem tableOf_swap {a b : Entries} (apart : ∀ x ∈ b.map (·.1), x ∉ inputs a) : tableOf (a ++ b) = tableOf (b ++ a) := by
  funext x
  simp only [tableOf_append, layer]
  cases ha : tableOf a x with
  | none => simp
  | some d =>
    cases hb : tableOf b x with
    | none => simp
    | some c => exact absurd (show x ∈ inputs a by simp [inputs, ha]) (apart x (List.mem_map.2 ⟨_, mem_of_lookup _ _ _ hb, rfl⟩))

/-- What a link shows again are rows, its rows are old rows or its own entries. good ties what is kept to the answers so far. -/
structure LinkRows (rowsOf : maker.Kept → Entries) (good : maker.Kept → Table → Prop) (links : ℕ) : Prop where
  lasts : ∀ k t u, good k t → t.Within u → good k u
  start : ∀ program r, maker.start (some program) ≠ 0 → runI [] program table (some r) ≠ 0 → good r.1.result.2.2 r.2
  link : ∀ k n t hidden program r, good k (layer t (tableOf hidden)) → 1 ≤ n → n ≤ links → link k n (some program) ≠ 0 → runI hidden program t (some r) ≠ 0 →
    (∀ e ∈ r.1.again, e ∈ rowsOf k) ∧ (∀ e ∈ rowsOf r.1.result.2, e ∈ rowsOf k ∨ e ∈ r.1.now ++ r.1.shut) ∧ good r.1.result.2 (layer r.2 (tableOf hidden))

variable {drafter programmed maker table slotsOf slots link budget} {rowsOf : maker.Kept → Entries} {good : maker.Kept → Table → Prop}

theorem rows_seen {s s' : StateI maker.Kept Outcome Report} (e : seenI s = seenI s') (h : Rows programmed rowsOf s) : Rows programmed rowsOf s' := by
  simp only [seenI, Prod.mk.injEq] at e
  obtain ⟨a, b, c, -⟩ := e
  refine ⟨by simpa only [StateI.full, ← a, ← b, ← c] using h.1, fun x m => ?_⟩
  obtain ⟨d, hd⟩ := lookup_some_of_mem (show (x.1, x.2) ∈ s'.hidden from m)
  exact h.2 (x.1, d) (mem_of_lookup _ _ _ (show tableOf s.hidden x.1 = some d from b ▸ hd))

theorem query_seen {s s' : StateI maker.Kept Outcome Report} (e : seenI s = seenI s') (x : BitString) :
    ((draftedI drafter programmed maker table slotsOf slots).query s x).run.map (Option.map fun y : Digest × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) =
      ((draftedI drafter programmed maker table slotsOf slots).query s' x).run.map (Option.map fun y : Digest × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) := by
  obtain ⟨t, h, k, d, r⟩ := s
  obtain ⟨t', h', k', d', r'⟩ := s'
  simp only [seenI, Prod.mk.injEq] at e
  obtain ⟨rfl, e, rfl, rfl, rfl⟩ := e
  refine (maps_one (askI t h x) _ _).trans (Eq.trans ?_ (maps_one (askI t h' x) _ _).symm)
  rw [askI_congr e]
  refine congrArg (fun g => PMF.map (Option.map g) _) (funext fun y => ?_)
  simp only [Function.comp, seenI, e]

theorem batch_seen {s s' : StateI maker.Kept Outcome Report} (e : seenI s = seenI s') (b : Batch Mode) :
    ((draftedI drafter programmed maker table slotsOf slots).batch s b).run.map (Option.map fun y : Shown _ × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) =
      ((draftedI drafter programmed maker table slotsOf slots).batch s' b).run.map (Option.map fun y : Shown _ × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) := by
  obtain ⟨t, h, k, d, r⟩ := s
  obtain ⟨t', h', k', d', r'⟩ := s'
  simp only [seenI, Prod.mk.injEq] at e
  obtain ⟨rfl, e, rfl, rfl, rfl⟩ := e
  refine (maps_one (fileI programmed t h (maker.draft k b)) _ _).trans (Eq.trans ?_ (maps_one (fileI programmed t h' (maker.draft k b)) _ _).symm)
  refine fileI_congr programmed e _ _ _ _ fun made u shut => ?_
  simp only [Function.comp, seenI, tableOf_append, e]

theorem part_seen {s s' : StateI maker.Kept Outcome Report} (e : seenI s = seenI s') (n : ℕ) (ask : Unit) :
    ((draftedI drafter programmed maker table slotsOf slots).part s n ask).run.map (Option.map fun y : Option _ × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) =
      ((draftedI drafter programmed maker table slotsOf slots).part s' n ask).run.map (Option.map fun y : Option _ × StateI maker.Kept Outcome Report => (y.1, seenI y.2)) := by
  obtain ⟨t, h, k, d, r⟩ := s
  obtain ⟨t', h', k', d', r'⟩ := s'
  simp only [seenI, Prod.mk.injEq] at e
  obtain ⟨rfl, e, rfl, rfl, rfl⟩ := e
  simp only [draftedI, OptionT.run, OptionT.mk]
  cases r[n]? with
  | none => simp only [PMF.pure_map, Option.map_some, seenI, e]
  | some later =>
    simp only [bitCheckI]
    rcases d[n]? with _ | ⟨draft, _ | files⟩ <;> simp only [PMF.pure_map, PMF.map_comp, Function.comp_def, Option.map_some, seenI, e]

theorem link_seen {s s' : StateI maker.Kept Outcome Report} (e : seenI s = seenI s') (n : ℕ) :
    (linkI programmed link s n).run.map (Option.map fun y => (y.1, seenI y.2)) = (linkI programmed link s' n).run.map (Option.map fun y => (y.1, seenI y.2)) := by
  obtain ⟨t, h, k, d, r⟩ := s
  obtain ⟨t', h', k', d', r'⟩ := s'
  simp only [seenI, Prod.mk.injEq] at e
  obtain ⟨rfl, e, rfl, rfl, rfl⟩ := e
  refine (maps_one (fileI programmed t h (link k n)) _ _).trans (Eq.trans ?_ (maps_one (fileI programmed t h' (link k n)) _ _).symm)
  refine fileI_congr programmed e _ _ _ _ fun made u shut => ?_
  simp only [Function.comp, seenI, tableOf_append, e]

theorem part_kept {s : StateI maker.Kept Outcome Report} {n ask a} (ha : ((draftedI drafter programmed maker table slotsOf slots).part s n ask).run (some a) ≠ 0) : a.2.kept = s.kept := by
  simp only [draftedI, OptionT.run, OptionT.mk] at ha
  split at ha
  · obtain rfl := Option.some.inj (pure_mass ha); rfl
  · obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 (show some a ∈ (PMF.map _ _).support from ha)
    obtain rfl := Option.some.inj e
    unfold bitCheckI at hy
    split at hy
    · rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [(PMF.mem_support_pure_iff ..).1 hy]
    · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl

/-- From a law on rows to the growth of all answers. -/
theorem within_of_rows {s s' : StateI maker.Kept Outcome Report} (dark : ∀ e ∈ s.hidden, ¬ programmed e.1)
    (h : ∀ rows : maker.Kept → Entries, Rows programmed rows s → Rows programmed rows s') : s.full.Within s'.full := fun x d hx =>
  (h (fun _ => [(x, d)]) ⟨fun e m => by obtain rfl := List.mem_singleton.1 m; exact hx, dark⟩).1 _ (List.mem_singleton.2 rfl)

theorem less_seen (rows : RowsOf drafter programmed maker rowsOf) (links : LinkRows maker table link rowsOf good budget.links) (ok : Batch Mode → Prop) :
    Less (draftedI drafter programmed maker table slotsOf slots)
      (World.tested (looseI drafter programmed maker table slotsOf slots) (allTests drafter programmed maker table slotsOf slots fun _ _ => True)) seenI (fun s => seenI (s.1.full s.2))
      (fun s t => seenI s = seenI (t.1.full t.2) ∧ Rows programmed rowsOf s ∧ good s.kept s.full) ok := by
  have L := less_loose drafter programmed maker table slotsOf slots (fun _ _ => True) rows ok
  refine ⟨?_, fun x y hx _ e => ⟨e, rows_started rows.start x hx, ?_⟩, L.draw, fun s t hi x => ?_, fun s t hi x a b ha _ e => ⟨e, rows_queried s hi.2.1 x a ha, ?_⟩, fun s t hi b okb => ?_,
    fun s t hi x _ a b ha _ e => ⟨e, rows_batched rows.programs s hi.2.1 x a ha, ?_⟩, fun s t hi n ask => ?_, fun s t hi n x a b ha _ e => ⟨e, rows_parted rows.programs s hi.2.1 n x a ha, ?_⟩⟩
  · have := UnderA.map L.start fun z => (z.1, z.2.1, seenI z.2.2)
    rwa [maps_one, maps_one] at this
  · obtain ⟨made, hm, rfl⟩ := map_support hx
    obtain ⟨program, hp, mass⟩ := obind_support hm
    obtain ⟨z, hz, mass⟩ := obind_support mass
    have e := pure_mass mass
    split at e
    · obtain rfl := Option.some.inj e
      exact links.lasts _ _ _ (links.start program z hp hz) ((within_add _ _).trans (within_layer _ _))
    · cases e
  · exact lift_seen seenI (L.query _ t ⟨rfl, rows_seen hi.1 hi.2.1⟩ x) (query_seen hi.1.symm x)
  · obtain ⟨r, hr, rfl⟩ := map_support ha
    exact links.lasts _ _ _ hi.2.2 (askI_grows hr)
  · exact lift_seen seenI (L.batch _ t ⟨rfl, rows_seen hi.1 hi.2.1⟩ b okb) (batch_seen hi.1.symm b)
  · have k : a.2.kept = s.kept := by obtain ⟨r, -, rfl⟩ := map_support ha; rfl
    exact k ▸ links.lasts _ _ _ hi.2.2 (within_of_rows hi.2.1.2 fun _ h => rows_batched rows.programs s h x a ha)
  · exact lift_seen seenI (L.part _ t ⟨rfl, rows_seen hi.1 hi.2.1⟩ n ask) (part_seen hi.1.symm n ask)
  · exact part_kept ha ▸ links.lasts _ _ _ hi.2.2 (within_of_rows hi.2.1.2 fun _ h => rows_parted rows.programs s h n x a ha)

theorem fileI_rows_at {t : Table} {hidden rows : Entries} {law : FileLaw α} (held : Holds (layer t (tableOf hidden)) rows)
    (again : ∀ program r, law (some program) ≠ 0 → runI hidden program t (some r) ≠ 0 → ∀ e ∈ r.1.again, e ∈ rows) : fileI programmed t hidden law = fileFits programmed t hidden law := by
  refine obind_congr_mass fun program hp => obind_congr_mass fun r hr => congrArg PMF.pure ?_
  have holds : Holds (layer r.2 (tableOf hidden)) r.1.again := fun e he => (held.grow (runI_grows hidden program t r hr)) e (again program r hp hr e he)
  exact if_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, holds⟩, h.2⟩⟩ rfl rfl

/-- All tests as one watch. -/
def allW {Kept : Type} : Watch (PubL Outcome Report × Kept × Entries) where
  start s := laterW.start s ∨ False ∨ False
  query s y := laterW.query s y ∨ (firstW fun _ _ => True).query s y ∨ (firstW fun _ _ => ¬ True).query s y
  file s y := laterW.file s y ∨ (firstW fun _ _ => True).file s y ∨ (firstW fun _ _ => ¬ True).file s y

theorem allTests_eq : (allTests drafter programmed maker table slotsOf slots fun _ _ => True) = allW.test (looseI drafter programmed maker table slotsOf slots) := by
  unfold allTests Test.or Watch.test
  congr 1
  funext _ _ _ _
  simp [laterTest, firstTest]

theorem less_looseL (rows : RowsOf drafter programmed maker rowsOf) (links : LinkRows maker table link rowsOf good budget.links) (scheduler adversary n) :
    (((draftedI drafter programmed maker table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run none ≤
      ((watchedL drafter programmed maker table slotsOf slots link budget allW).experiment scheduler adversary n).run none := by
  unfold watchedL looseL
  rw [tested_withLinks, ← allTests_eq]
  refine (less_withLinks (less_seen rows links fun _ => True) (fun _ _ h => h.1) budget (fun s t hi n one le => ?_) fun s t hi n one le a b ha _ e => ⟨e, ?_⟩).experiment
    (fun _ _ _ _ _ => trivial) adversary n
  · have held := rows_seen hi.1 hi.2.1
    have fine : good t.2.1 (layer t.1.table (tableOf (t.2.2 ++ t.1.later))) := by
      have e := hi.1
      have g := hi.2.2
      simp only [seenI, Prod.mk.injEq, PubL.full] at e
      simpa only [StateI.full, e.1, e.2.1, e.2.2.1] using g
    refine UnderA.trans ?_ (le_of_eq_underA (link_seen hi.1.symm n))
    show UnderA ((failing _ ((fileB t.1.table (link t.2.1 n)).map _)).map _) (((fileI programmed t.1.table (t.2.2 ++ t.1.later) (link t.2.1 n)).map _).map _)
    rw [fileI_rows_at (t := t.1.table) (hidden := t.2.2 ++ t.1.later) held.1 fun program r hp hr => (links.link _ n _ _ program r fine one le hp hr).1, fileFits_eq, PMF.map_comp, PMF.map_comp,
      fileB, PMF.map_comp]
    refine under_tested _ _ _ _ _ fun o y _ e ok => ?_
    obtain ⟨r, rfl, rfl⟩ := cut_some (f := afterLink programmed t) e
    have fit : Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf t.2.2)) ∧ r.1.Dark programmed := by_contra fun m => ok (.inl (.inl m))
    have later : ∀ x ∈ r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1), x ∉ inputs t.1.later := fun x hx m => ok (.inl (.inr ⟨x, hx, m⟩))
    have no : ¬ ∃ x ∈ r.2.2, x ∈ inputs (t.2.2 ++ t.1.later) := fun ⟨x, hx, m⟩ => by
      rcases (inputs_append _ _ x).1 m with m | m
      · exact ok (.inr (.inl ⟨x, hx, m, trivial⟩))
      · exact later x (List.mem_append_left _ hx) m
    have swap : tableOf (t.1.later ++ r.1.shut) = tableOf (r.1.shut ++ t.1.later) :=
      tableOf_swap fun x hx => later x (List.mem_append_right _ (by rw [List.map_append]; exact List.mem_append_right _ hx))
    simp only [Function.comp, Option.bind_some, if_neg no, if_pos (And.intro (fits_append fit.1 fun x hx => later x (List.mem_append_right _ hx)) fit.2), Option.map_some]
    refine congrArg some (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    show tableOf (t.2.2 ++ t.1.later ++ r.1.shut) = tableOf (t.2.2 ++ r.1.shut ++ t.1.later)
    rw [List.append_assoc, List.append_assoc, tableOf_append, tableOf_append t.2.2, swap]
  · obtain ⟨made, hm, rfl⟩ := map_support ha
    have grows := fileI_grows hm hi.2.1.2
    obtain ⟨program, hp, mass⟩ := obind_support hm
    obtain ⟨z, hz, mass⟩ := obind_support mass
    obtain ⟨-, new, fine⟩ := links.link _ n _ _ program z hi.2.2 one le hp hz
    have e := pure_mass mass
    split at e
    · next goes =>
      obtain rfl := Option.some.inj e
      have full : layer (add z.2 (z.1.now ++ z.1.again)) (tableOf (s.hidden ++ z.1.shut)) = add (layer z.2 (tableOf s.hidden)) (z.1.now ++ z.1.shut) := add_goes _ _ _ goes.1
      refine ⟨⟨fun row mem => (new row mem).elim (fun old => grows.1 _ _ (hi.2.1.1 row old)) fun own => ?_, grows.2⟩, links.lasts _ _ _ fine ?_⟩
      · show layer (add z.2 (z.1.now ++ z.1.again)) (tableOf (s.hidden ++ z.1.shut)) row.1 = some row.2
        rw [full]
        exact add_holds goes.1.1 row own
      · show Table.Within _ (layer (add z.2 (z.1.now ++ z.1.again)) (tableOf (s.hidden ++ z.1.shut)))
        rw [full]
        exact within_add _ _
    · cases e

/-- **World I's abort with links, kind by kind**: two classes that cover the hidden inputs of the start and the links. -/
theorem lost_splitL (rows : RowsOf drafter programmed maker rowsOf) (links : LinkRows maker table link rowsOf good budget.links) {c₁ c₂ : maker.Kept × Entries → BitString → Prop}
    (cover : ∀ g x, c₁ g x ∨ c₂ g x) (scheduler adversary n) :
    (((draftedI drafter programmed maker table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run none +
      2 * ((looseL drafter programmed maker table slotsOf slots link budget).experiment scheduler adversary n).run none ≤
    ((watchedL drafter programmed maker table slotsOf slots link budget laterW).experiment scheduler adversary n).run none +
      (((watchedL drafter programmed maker table slotsOf slots link budget (firstW c₁)).experiment scheduler adversary n).run none +
        ((watchedL drafter programmed maker table slotsOf slots link budget (firstW c₂)).experiment scheduler adversary n).run none) := by
  let W (w : Watch (PubL Outcome Report × maker.Kept × Entries)) : Test (looseL drafter programmed maker table slotsOf slots link budget) :=
    w.linked (looseI drafter programmed maker table slotsOf slots) (looseLink drafter programmed maker table slotsOf slots link) budget
  have two : ∀ {s y : PubL Outcome Report × maker.Kept × Entries}, (firstW fun _ _ => True).file s y ∨ (firstW fun _ _ => ¬ True).file s y → (firstW c₁).file s y ∨ (firstW c₂).file s y := by
    rintro s y (⟨x, m, i, -⟩ | ⟨x, -, -, no⟩)
    · exact (cover s.2 x).imp (fun c => ⟨x, m, i, c⟩) fun c => ⟨x, m, i, c⟩
    · exact (no trivial).elim
  have a := (less_looseL rows links scheduler adversary n).trans (tested_mono (a := W allW) (b := (W laterW).or ((W (firstW c₁)).or (W (firstW c₂)))) (fun _ h => h)
    (fun _ _ _ h => h.imp_right two) (fun _ _ _ h => h.2.elim (fun l => .inl ⟨h.1, l⟩) fun f => .inr ((two f).imp (⟨h.1, ·⟩) (⟨h.1, ·⟩))) (fun _ _ _ _ h => h.elim) scheduler adversary n)
  have b := split (scheduler := scheduler) (adversary := adversary) (W laterW) ((W (firstW c₁)).or (W (firstW c₂))) n
  have c := split (scheduler := scheduler) (adversary := adversary) (W (firstW c₁)) (W (firstW c₂)) n
  rw [two_mul, ← add_assoc]
  exact le_trans (add_le_add (add_le_add a le_rfl |>.trans b) le_rfl) (by rw [add_assoc]; exact add_le_add le_rfl c)

/-! ## Misfits and the hidden inputs of batches -/

variable (drafter programmed maker table slotsOf slots link budget)

/-- A link in the marked world: it aborts if it misfits, asks its questions without an answer and its own inputs, and hides nothing there (its hidden entries stay in the state). -/
def markedLink (s : (markedI drafter programmed maker table slotsOf slots).State) (n : ℕ) :
    PMF (Option ((LinkFile × (markedI drafter programmed maker table slotsOf slots).State) × List BitString × Set BitString)) :=
  (fileB s.1.table (link s.2.1 n)).map fun o => o.bind fun r =>
    let y := afterLink programmed s r
    if y.2.1.misfit then none else some ((y.1, y.2.1.bare, y.2.2), y.2.1.asked ++ y.2.1.own, ∅)

/-- **The marked world with links.** -/
def markedL : Marked ((proofsOnly Mode Published Report).withLinks LinkFile) :=
  markedWithLinks (markedI drafter programmed maker table slotsOf slots) (markedLink drafter programmed maker table slotsOf slots link) budget

theorem less_markedL (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) (scheduler adversary n) :
    ((watchedL drafter programmed maker table slotsOf slots link budget laterW).experiment scheduler adversary n).run none ≤
      ((markedL drafter programmed maker table slotsOf slots link budget).world.experiment scheduler adversary n).run none := by
  refine le_trans ?_ ((less_markedWithLinks _ _ budget).experiment (fun _ _ _ => trivial) adversary n)
  unfold watchedL looseL
  rw [tested_withLinks]
  refine (less_withLinks (less_marked drafter programmed maker table slotsOf slots salts fun _ => True) (fun _ _ h => h.symm) budget (fun s t hi n _ _ => ?_)
    fun _ _ _ _ _ _ _ _ _ _ e => e.symm).experiment (fun _ _ _ _ _ => trivial) adversary n
  subst hi
  show UnderA (PMF.map _ (((fileB s.1.table (link s.2.1 n)).map _).map _)) ((failing _ ((fileB s.1.table (link s.2.1 n)).map _)).map _)
  refine under_back _ _ _ _ _ _ _ fun o z e => ?_
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    by_cases fit : (afterLink programmed s r).2.1.misfit
    · have fit' : (afterLink programmed (s.1.bare, s.2) r).2.1.misfit := fit
      simp only [fit', if_true] at e
      cases e
    · have fit' : ¬ (afterLink programmed (s.1.bare, s.2) r).2.1.misfit := fit
      simp only [fit', if_false] at e
      change (if _ then _ else _) = _ at e
      split at e
      · cases e
      · next no =>
        refine ⟨_, rfl, fun bad => bad.elim fit fun ⟨x, hx, m⟩ => no ⟨x, hx, m⟩, ?_⟩
        obtain rfl := Option.some.inj e
        simp only [afterLink, PubL.bare, bareDrafts_twice, Set.union_empty]
        rfl

variable {drafter programmed maker table slotsOf slots link budget}

/-- **Misfits and hits of batches' hidden inputs, with links.** -/
theorem later_kinds (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) {inv : ℕ → (markedI drafter programmed maker table slotsOf slots).State → Prop}
    {ok : Batch Mode → Prop} {each grow each' grow' t₀ all : ℕ} {δ₀ ε δ ε' δ' : ℝ≥0∞}
    (h : (markedI drafter programmed maker table slotsOf slots).Counted (fun _ t s => inv t s) ok each grow t₀ δ₀ ε δ) (mono : ∀ t u s, t ≤ u → inv t s → inv u s) (le : each' ≤ grow')
    (abort : ∀ t s n, inv t s → 1 ≤ n → n ≤ budget.links → markedLink drafter programmed maker table slotsOf slots link s n none ≤ δ + δ' + t * ε')
    (linked : ∀ t s n x, inv t s → 1 ≤ n → n ≤ budget.links → markedLink drafter programmed maker table slotsOf slots link s n (some x) ≠ 0 → inv (t + grow') x.1.2 ∧ x.2.1.length ≤ each')
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b) {adversary : Commitment → Published → Adversary ((proofsOnly Mode Published Report).withLinks LinkFile)} {q parts n : ℕ}
    (bounded : ∀ c p, (adversary c p).Bounded q parts 0) (room : t₀ + q + n * grow + budget.links * grow' ≤ all) :
    ((watchedL drafter programmed maker table slotsOf slots link budget laterW).experiment scheduler adversary n).run none ≤
      δ₀ + (n * δ + n * (all * ε) + budget.links * (δ' + all * ε')) := by
  refine (less_markedL drafter programmed maker table slotsOf slots link budget salts scheduler adversary n).trans
    ((kinds_of h mono le (fun t s k hs one lek => ⟨abort t s k hs one lek, fun g => le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun x => ?_) bot_le, fun x hx => (linked t s k x hs one lek hx).2⟩)
      fun t s k x hs one lek hx => (linked t s k x hs one lek hx).1).abort fits bounded room)
  split
  · next m =>
    refine by_contra fun ne => ?_
    obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ (markedLink drafter programmed maker table slotsOf slots link s k).support from ne)
    cases o with
    | none => cases e
    | some r =>
      simp only [Option.bind_some] at e
      split at e
      · cases e
      · obtain rfl := Option.some.inj e; exact m
  · rfl

/-- **World I's abort with links from the kinds.** -/
theorem lost_kindsL (rows : RowsOf drafter programmed maker rowsOf) (links : LinkRows maker table link rowsOf good budget.links) {c₁ c₂ : maker.Kept × Entries → BitString → Prop}
    (cover : ∀ g x, c₁ g x ∨ c₂ g x) {scheduler adversary n} {later e₁ e₂ : ℝ≥0∞}
    (h₀ : ((watchedL drafter programmed maker table slotsOf slots link budget laterW).experiment scheduler adversary n).run none ≤ later)
    (h₁ : ((watchedL drafter programmed maker table slotsOf slots link budget (firstW c₁)).experiment scheduler adversary n).run none ≤
      ((looseL drafter programmed maker table slotsOf slots link budget).experiment scheduler adversary n).run none + e₁)
    (h₂ : ((watchedL drafter programmed maker table slotsOf slots link budget (firstW c₂)).experiment scheduler adversary n).run none ≤
      ((looseL drafter programmed maker table slotsOf slots link budget).experiment scheduler adversary n).run none + e₂) :
    (((draftedI drafter programmed maker table slotsOf slots).withLinks (linkI programmed link) budget).experiment scheduler adversary n).run none ≤ later + e₁ + e₂ := by
  have fin : 2 * ((looseL drafter programmed maker table slotsOf slots link budget).experiment scheduler adversary n).run none ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (PMF.apply_ne_top _ _)
  refine (ENNReal.add_le_add_iff_right fin).1 ((lost_splitL rows links cover scheduler adversary n).trans ((add_le_add h₀ (add_le_add h₁ h₂)).trans_eq ?_))
  ring

end FlashProve.Compiler.Twin2
