-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LooseI.lean: world I without its aborts but the maker's own and a cut of files that give two answers for an input, and the tests that give them back, kind by kind. The loose world records at each step the inputs that had no
public answer when they were asked, a file's own inputs, and whether the file misfits (its new entries repeat an input, meet the public table or the start's hidden entries, or hide a programmed input). World I (Hide/Twin2/DraftedI) aborts no more often
than the loose world under four tests: a misfit; a question or a file's own input among the hidden inputs of earlier batches; a question among the start's hidden inputs, rows or not.
Nothing here bounds a probability. About definitions, not programs.
-/
import Hide.Twin2.AgainHolds
import Hide.Twin2.Compare
import Hide.Twin2.Stop
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-- The inputs of entries. -/
def inputs (entries : Entries) : Set BitString := {x | tableOf entries x ≠ none}

/-- A program on a table, with the inputs that had no answer when they were asked. -/
def runL : DeterministicOracleAlgorithm α → Table → PMF (α × Table × List BitString)
  | .done a, t => PMF.pure (a, t, [])
  | .query x next, t => (t.answer x).bind fun r => (runL (next r.1) r.2).map fun z => (z.1, z.2.1, (if t x = none then [x] else []) ++ z.2.2)

theorem runI_eq (hidden : Entries) : ∀ (program : DeterministicOracleAlgorithm α) (t : Table),
    runI hidden program t = (runL program t).map fun z => if ∃ x ∈ z.2.2, x ∈ inputs hidden then none else some (z.1, z.2.1)
  | .done a, t => by simp [runI, runL, PMF.pure_map]
  | .query x next, t => by
    simp only [runI, runL, askI]
    split
    · next hit =>
      have : (fun z : α × Table × List BitString => if ∃ y ∈ (if t x = none then [x] else []) ++ z.2.2, y ∈ inputs hidden then (none : Option (α × Table)) else some (z.1, z.2.1)) =
          fun _ => none := funext fun z => if_pos ⟨x, by simp [hit.1], hit.2⟩
      simp only [obind, PMF.pure_bind, Option.elim, PMF.map_bind, PMF.map_comp, Function.comp_def, this]
      simp [PMF.map, Function.comp_def]
    · next no =>
      rw [obind, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      simp only [Function.comp, Option.elim, runI_eq hidden (next r.1) r.2, PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun z => ?_)
      by_cases h0 : t x = none
      · have hx : x ∉ inputs hidden := fun m => no ⟨h0, m⟩
        simp [Function.comp, h0, hx]
      · simp [Function.comp, h0]

/-- The public state of the loose world, with the hidden entries of batches and the record of the last step. -/
structure PubL (Outcome Report : Type) where
  table : Table
  later : Entries
  drafts : List (Draft Outcome × Option (List Bytes))
  reports : List (List Report)
  asked : List BitString := []
  own : List BitString := []
  misfit : Prop := False

/-- A file's program on the public table. -/
def fileO (t : Table) (law : FileLaw α) : PMF (Option (Filed α × Table × List BitString)) := obind law fun program => (runL program t).map some

/-- The same, cut unless the entries that become public give one answer for each input. -/
def fileB (t : Table) (law : FileLaw α) : PMF (Option (Filed α × Table × List BitString)) :=
  (fileO t law).map fun o => o.bind fun r => if Functional (r.1.now ++ r.1.again) then some r else none

/-- A file in the loose world: what it gives, the public table after it, its hidden entries, its questions without an answer, its own inputs, and whether it misfits. -/
def fileL (programmed : BitString → Prop) (t : Table) (first : Entries) (law : FileLaw α) : PMF (Option (α × Table × Entries × List BitString × List BitString × Prop)) :=
  (fileB t law).map <| Option.map fun r =>
    (r.1.result, add r.2.1 (r.1.now ++ r.1.again), r.1.shut, r.2.2, (r.1.now ++ r.1.shut).map (·.1), ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf first)) ∧ r.1.Dark programmed))

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table)
  (slotsOf : Mode → ℕ) (slots : ℕ)

/-- World I's state of a loose state: the start's hidden entries, then the batches'. -/
def PubL.full {Kept : Type} (p : PubL Outcome Report) (g : Kept × Entries) : StateI Kept Outcome Report := ⟨p.table, g.2 ++ p.later, g.1, p.drafts, p.reports⟩

/-- The steps of the loose world at what the start keeps and hides. -/
def looseSteps : Steps (proofsOnly Mode Published Report) (PubL Outcome Report) (maker.Kept × Entries) where
  query _ p x := (p.table.answer x).map fun r => some (r.1, { p with table := r.2, asked := if p.table x = none then [x] else [], own := [], misfit := False })
  batch g p batch := (fileL programmed p.table g.2 (maker.draft g.1 batch)).map <| Option.map fun made =>
    let draft := made.1.1
    let now := (made.1.2.1.1, inside (slotsOf batch.mode) made.1.2.1.2)
    let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft
    ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
      ⟨programAll made.2.1 (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft), p.later ++ made.2.2.1,
        p.drafts ++ [(draft, none)], p.reports ++ [made.1.2.2], made.2.2.2.1, made.2.2.2.2.1, made.2.2.2.2.2⟩)
  part g p batch _ :=
    match p.reports[batch]? with
    | none => PMF.pure (some (none, { p with asked := [], own := [], misfit := False }))
    | some later => (bitCheckI drafter slots (p.full g) batch later).map fun r => some (r.1, ⟨r.2.table, p.later, r.2.drafts, r.2.reports, [], [], False⟩)

def looseStart : PMF (Option (Commitment × Published × PubL Outcome Report × maker.Kept × Entries)) :=
  (fileL programmed table [] maker.start).map <| Option.map fun made =>
    (made.1.1, made.1.2.1, ⟨made.2.1, [], [], [], made.2.2.2.1, made.2.2.2.2.1, made.2.2.2.2.2⟩, made.1.2.2, made.2.2.1)

/-- **The loose world.** -/
def looseI : World (OptionT PMF) (proofsOnly Mode Published Report) := (looseSteps drafter programmed maker slotsOf slots).world (looseStart programmed maker table)

/-- A misfit, or a question or an own input among the hidden inputs of earlier batches. -/
def laterTest : Test (looseI drafter programmed maker table slotsOf slots) where
  start y := y.2.2.1.misfit
  query s _ y := ∃ x ∈ y.2.1.asked, x ∈ inputs s.1.later
  batch s _ y := y.2.1.misfit ∨ ∃ x ∈ y.2.1.asked ++ y.2.1.own, x ∈ inputs s.1.later

/-- A question among those hidden inputs of the start that a class admits. -/
def firstTest (cls : maker.Kept → BitString → Prop) : Test (looseI drafter programmed maker table slotsOf slots) where
  query s _ y := ∃ x ∈ y.2.1.asked, x ∈ inputs s.2.2 ∧ cls s.2.1 x
  batch s _ y := ∃ x ∈ y.2.1.asked, x ∈ inputs s.2.2 ∧ cls s.2.1 x

/-! ## World I aborts no more often -/

theorem under_common {X Y : Type} (p : PMF X) {f g : X → Option Y} (h : ∀ x y, f x = some y → g x = some y) : UnderA (p.map f) (p.map g) := fun y => by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases e : some y = f x
  · rw [if_pos e, if_pos (h x y e.symm).symm]
  · rw [if_neg e]; exact bot_le

theorem obind_mapO {X Y Z : Type} (p : PMF (Option X)) (k : X → PMF Y) (F : Y → Option Z) :
    (obind p fun x => (k x).map some).map (fun o => o.bind F) = obind p fun x => (k x).map F := by
  unfold obind
  rw [PMF.map_bind]
  congr 1; funext o
  cases o with
  | none => exact PMF.pure_map _ _
  | some x => exact PMF.map_comp _ _ _

theorem fileFits_eq (t : Table) (hidden : Entries) (law : FileLaw α) : fileFits programmed t hidden law = (fileO t law).map fun o => o.bind fun r =>
    if ∃ x ∈ r.2.2, x ∈ inputs hidden then none else
      if Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf hidden)) ∧ r.1.Dark programmed then some (r.1.result, add r.2.1 (r.1.now ++ r.1.again), hidden ++ r.1.shut) else none := by
  rw [fileO, obind_mapO, fileFits]
  congr 1; funext program
  rw [runI_eq, obind, PMF.bind_map]
  refine Eq.trans (congrArg _ (funext fun z => ?_)) (PMF.bind_pure_comp _ _)
  simp only [Function.comp]
  split <;> rfl

theorem inputs_append (a b : Entries) (x : BitString) : x ∈ inputs (a ++ b) ↔ x ∈ inputs a ∨ x ∈ inputs b := by
  simp only [inputs, Set.mem_setOf_eq, tableOf_append, layer]
  cases tableOf a x <;> simp

theorem fits_append {entries : Entries} {t : Table} {first later : Entries} (fits : Fits entries (layer t (tableOf first)))
    (own : ∀ x ∈ entries.map (·.1), x ∉ inputs later) : Fits entries (layer t (tableOf (first ++ later))) := by
  rw [tableOf_append, ← layer_assoc]
  refine ⟨fits.1, fun e he => ?_⟩
  have h1 := fits.2 e he
  have h2 : tableOf later e.1 = none := by
    by_contra ne
    exact own _ (List.mem_map.2 ⟨e, he, rfl⟩) ne
  simp [layer, h2] at h1 ⊢
  exact h1

/-- What the maker shows again are rows of its start, and the second half programs only inputs that are set apart. -/
structure RowsOf (rowsOf : maker.Kept → Entries) : Prop where
  start : YieldsFile maker.start fun file => ∀ e ∈ rowsOf file.result.2.2, e ∈ file.now ++ file.shut
  first : YieldsFile maker.start fun file => ∀ e ∈ file.again, e ∈ ([] : Entries)
  draft : ∀ k b, YieldsFile (maker.draft k b) fun file => ∀ e ∈ file.again, e ∈ rowsOf k
  programs : Programs programmed drafter

variable (cls : maker.Kept → BitString → Prop)

/-- All four tests. -/
def allTests : Test (looseI drafter programmed maker table slotsOf slots) :=
  (laterTest drafter programmed maker table slotsOf slots).or
    ((firstTest drafter programmed maker table slotsOf slots cls).or (firstTest drafter programmed maker table slotsOf slots fun k x => ¬ cls k x))

theorem under_tested {X Y Z : Type} (p : PMF X) (f : X → Option Y) (bad : Y → Prop) (χ : Y → Z) (g : X → Option Z)
    (h : ∀ x y, p x ≠ 0 → f x = some y → ¬ bad y → g x = some (χ y)) : UnderA ((failing bad (p.map f)).map (Option.map χ)) (p.map g) := fun z => by
  unfold failing
  rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases h0 : p x = 0
  · simp [h0]
  cases hf : f x with
  | none => simp [Function.comp, hf]
  | some y =>
    by_cases hb : bad y
    · simp [Function.comp, hf, hb]
    · simp [Function.comp, hf, hb, h x y h0 hf hb]

/-- A batch's step from its file. -/
def afterFile {Kept : Type} (p : PubL Outcome Report) (g : Kept × Entries) (batch : Batch Mode) (r : Filed (Draft Outcome × Told Report) × Table × List BitString) :
    Shown (proofsOnly Mode Published Report) × PubL Outcome Report :=
  let draft := r.1.result.1
  let now := (r.1.result.2.1.1, inside (slotsOf batch.mode) r.1.result.2.1.2)
  let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft
  ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
    ⟨programAll (add r.2.1 (r.1.now ++ r.1.again)) (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft), p.later ++ r.1.shut,
      p.drafts ++ [(draft, none)], p.reports ++ [r.1.result.2.2], r.2.2, (r.1.now ++ r.1.shut).map (·.1),
      ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf g.2)) ∧ r.1.Dark programmed)⟩)

theorem loose_batch (g : maker.Kept × Entries) (p : PubL Outcome Report) (b : Batch Mode) : (looseSteps drafter programmed maker slotsOf slots).batch g p b =
    (fileB p.table (maker.draft g.1 b)).map (Option.map (afterFile (Published := Published) drafter programmed slotsOf p g b)) := by
  show (fileL programmed p.table g.2 (maker.draft g.1 b)).map _ = _
  rw [fileL, PMF.map_comp]
  congr 1; funext o; cases o <;> rfl

/-- The start from its file. -/
def afterStart {Kept : Type} (r : Filed (Commitment × Published × Kept) × Table × List BitString) : Commitment × Published × PubL Outcome Report × Kept × Entries :=
  (r.1.result.1, r.1.result.2.1, ⟨add r.2.1 (r.1.now ++ r.1.again), [], [], [], r.2.2, (r.1.now ++ r.1.shut).map (·.1),
    ¬ (Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf [])) ∧ r.1.Dark programmed)⟩, r.1.result.2.2, r.1.shut)

theorem loose_start : looseStart programmed maker table = (fileB table maker.start).map (Option.map (afterStart programmed)) := by
  unfold looseStart
  rw [fileL, PMF.map_comp]
  congr 1; funext o; cases o <;> rfl

theorem cut_some {Y : Type} {f : Filed α × Table × List BitString → Y} {o : Option (Filed α × Table × List BitString)} {y : Y}
    (e : Option.map f (o.bind fun r => if Functional (r.1.now ++ r.1.again) then some r else none) = some y) : ∃ r, o = some r ∧ f r = y := by
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split at e
    · exact ⟨r, rfl, Option.some.inj e⟩
    · cases e

theorem less_loose {rowsOf : maker.Kept → Entries} (rows : RowsOf drafter programmed maker rowsOf) (ok : Batch Mode → Prop) : Less (draftedI drafter programmed maker table slotsOf slots)
    (World.tested (looseI drafter programmed maker table slotsOf slots) (allTests drafter programmed maker table slotsOf slots cls))
    id (fun s => s.1.full s.2) (fun s t => s = t.1.full t.2 ∧ Rows programmed rowsOf s) ok where
  start := by
    show UnderA ((failing _ (looseStart programmed maker table)).map _) (((fileI programmed table [] maker.start).map _).map _)
    rw [loose_start, fileI_rows (rows := []) (fun _ m => nomatch m) rows.first, fileFits_eq, PMF.map_comp, PMF.map_comp, fileB, PMF.map_comp]
    refine under_tested _ _ _ _ _ fun o y _ e good => ?_
    obtain ⟨r, rfl, rfl⟩ := cut_some e
    have fit : Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf [])) ∧ r.1.Dark programmed := by_contra fun m => good (.inl m)
    have no : ¬ ∃ x ∈ r.2.2, x ∈ inputs ([] : Entries) := by simp [inputs, tableOf]
    simp only [Function.comp, Option.bind_some, if_neg no, if_pos fit, Option.map_some]
    simp only [afterStart, PubL.full, List.nil_append, List.append_nil]
    rfl
  started x y hx _ e := ⟨e, rows_started rows.start x hx⟩
  draw _ := fun _ => le_rfl
  query s t hi x := by
    obtain ⟨rfl, -⟩ := hi
    show UnderA ((failing _ (((t.1.table.answer x).map _).map _)).map _) (((askI t.1.table (t.2.2 ++ t.1.later) x).map _).map _)
    rw [PMF.map_comp]
    by_cases hit : Hit t.1.table (t.2.2 ++ t.1.later) x
    · refine fun z => le_trans (under_tested _ _ _ _ (fun _ => none) (fun r y _ e good => absurd ?_ good) z) (by simp [PMF.map_apply])
      obtain rfl := Option.some.inj e
      have m : x ∈ (if t.1.table x = none then [x] else []) := by simp [hit.1]
      rcases (inputs_append _ _ x).1 hit.2 with a | a
      · by_cases c : cls t.2.1 x
        exacts [.inr (.inl ⟨x, m, a, c⟩), .inr (.inr ⟨x, m, a, c⟩)]
      · exact .inl ⟨x, m, a⟩
    · rw [askI, if_neg hit, PMF.map_comp, PMF.map_comp]
      refine under_tested _ _ _ _ _ fun r y _ e _ => ?_
      obtain rfl := Option.some.inj e
      rfl
  queried s t hi x a b ha _ e := ⟨e, rows_queried s hi.2 x a ha⟩
  batch s t hi b _ := by
    obtain ⟨rfl, held⟩ := hi
    show UnderA ((failing _ (((looseSteps drafter programmed maker slotsOf slots).batch t.2 t.1 b).map _)).map _)
      (((fileI programmed t.1.table (t.2.2 ++ t.1.later) (maker.draft t.2.1 b)).map _).map _)
    rw [loose_batch, fileI_rows (t := t.1.table) (hidden := t.2.2 ++ t.1.later) held.1 (rows.draft t.2.1 b), fileFits_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp, fileB,
      PMF.map_comp]
    refine under_tested _ _ _ _ _ fun o y _ e good => ?_
    obtain ⟨r, rfl, rfl⟩ := cut_some (f := fun r => (fun z : Shown _ × PubL Outcome Report => (z.1, z.2, t.2)) (afterFile drafter programmed slotsOf t.1 t.2 b r))
      (Eq.trans (Option.map_map (fun z : Shown _ × PubL Outcome Report => (z.1, z.2, t.2)) (afterFile drafter programmed slotsOf t.1 t.2 b) _).symm e)
    · skip
      have fit : Fits (r.1.now ++ r.1.shut) (layer r.2.1 (tableOf t.2.2)) ∧ r.1.Dark programmed := by_contra fun m => good (.inl (.inl m))
      have later : ∀ x ∈ r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1), x ∉ inputs t.1.later := fun x hx m => good (.inl (.inr ⟨x, hx, m⟩))
      have no : ¬ ∃ x ∈ r.2.2, x ∈ inputs (t.2.2 ++ t.1.later) := fun ⟨x, hx, m⟩ => by
        rcases (inputs_append _ _ x).1 m with m | m
        · by_cases c : cls t.2.1 x
          exacts [good (.inr (.inl ⟨x, hx, m, c⟩)), good (.inr (.inr ⟨x, hx, m, c⟩))]
        · exact later x (List.mem_append_left _ hx) m
      simp only [Function.comp, Option.bind_some, if_neg no, if_pos (And.intro (fits_append fit.1 fun x hx => later x (List.mem_append_right _ hx)) fit.2), Option.map_some]
      simp only [afterFile, PubL.full, List.append_assoc]
      rfl
  batched s t hi x _ a b ha _ e := ⟨e, rows_batched rows.programs s hi.2 x a ha⟩
  part s t hi n ask := by
    obtain ⟨rfl, -⟩ := hi
    show UnderA ((failing _ (((looseSteps drafter programmed maker slotsOf slots).part t.2 t.1 n ask).map _)).map _)
      (PMF.map _ (match t.1.reports[n]? with
        | none => PMF.pure (some (none, t.1.full t.2))
        | some later => (bitCheckI drafter slots (t.1.full t.2) n later).map some))
    simp only [looseSteps]
    cases hr : t.1.reports[n]? with
    | none =>
      rw [PMF.pure_map, ← PMF.pure_map (f := fun _ : Unit => _) (a := ()), ← PMF.pure_map (f := fun _ : Unit => (some (none, t.1.full t.2) : Option _)) (a := ()), PMF.map_comp]
      exact under_tested _ _ _ _ _ fun _ y _ e _ => by obtain rfl := Option.some.inj e; rfl
    | some later =>
      rw [PMF.map_comp, PMF.map_comp]
      refine under_tested _ _ _ _ _ fun r y h0 e _ => ?_
      obtain rfl := Option.some.inj e
      have keep : r.2.hidden = t.2.2 ++ t.1.later ∧ r.2.kept = t.2.1 := by
        unfold bitCheckI at h0
        split at h0
        · rw [pure_mass h0]; exact ⟨rfl, rfl⟩
        · rw [pure_mass h0]; exact ⟨rfl, rfl⟩
        · obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h0; exact ⟨rfl, rfl⟩
      simp only [Function.comp, Option.map_some, id, PubL.full, ← keep.1, ← keep.2]
      rfl
  parted s t hi n x a b ha _ e := ⟨e, rows_parted rows.programs s hi.2 n x a ha⟩

variable {scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode)} (adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)) (n : ℕ)

/-- **World I's abort, kind by kind.** -/
theorem lost_split {rowsOf : maker.Kept → Entries} (rows : RowsOf drafter programmed maker rowsOf) : ((draftedI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none +
      2 * ((looseI drafter programmed maker table slotsOf slots).experiment scheduler adversary n).run none ≤
    ((World.tested _ (laterTest drafter programmed maker table slotsOf slots)).experiment scheduler adversary n).run none +
      (((World.tested _ (firstTest drafter programmed maker table slotsOf slots cls)).experiment scheduler adversary n).run none +
        ((World.tested _ (firstTest drafter programmed maker table slotsOf slots fun k x => ¬ cls k x)).experiment scheduler adversary n).run none) := by
  have a := (less_loose drafter programmed maker table slotsOf slots cls rows fun _ => True).experiment (scheduler := scheduler) (fun _ _ _ => trivial) adversary n
  have b := split (scheduler := scheduler) (adversary := adversary) (laterTest drafter programmed maker table slotsOf slots)
    ((firstTest drafter programmed maker table slotsOf slots cls).or (firstTest drafter programmed maker table slotsOf slots fun k x => ¬ cls k x)) n
  have c := split (scheduler := scheduler) (adversary := adversary) (firstTest drafter programmed maker table slotsOf slots cls)
    (firstTest drafter programmed maker table slotsOf slots fun k x => ¬ cls k x) n
  rw [two_mul, ← add_assoc]
  exact le_trans (add_le_add (add_le_add a le_rfl |>.trans b) le_rfl) (by rw [add_assoc]; exact add_le_add le_rfl c)

end FlashProve.Compiler.Twin2
