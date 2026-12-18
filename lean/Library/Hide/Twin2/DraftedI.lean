-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftedI.lean: world I over letters: the drafted world that may abort. A file isn't run on the table: its maker gives it on fresh labels, as
a result with public and hidden entries, behind a program of questions at public inputs, which are asked of the table. The world keeps a table of public
answers and a list of hidden entries, and aborts
- if a file's maker aborts (a first attempt that isn't kept), or a file's new entries repeat an input or meet an input that is known, public or hidden, or
  an entry that it shows again (of an earlier file, hidden till now) isn't known as it is shown;
- if a question, of the adversary or of a file, meets a hidden input that has no public answer (a hit).
The second half (fit, open, program) is the simulator's, as in Hide/Twin2/Drafted, on the public table; it never aborts: a set of inputs ("programmed")
holds all its points, and a file with a hidden input in that set is cut off. All programmed points are public, those that no file shows too.
draftedI_underA: if each file, run so on ONE table, lies under the maker's law on that table, world I lies under the drafted world (of a maker that may
abort), the tables matched by laying the public one over the hidden entries. Nothing here bounds the probability of an abort.
-/
import Hide.Twin2.DraftedA
import Hide.Twin2.Program

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

/-! ## 1. Files on fresh labels -/

/-- No input twice, none known to the table. -/
def Fits (entries : Entries) (t : Table) : Prop := (entries.map (·.1)).Nodup ∧ ∀ e ∈ entries, t e.1 = none

/-- A file on fresh labels: what it gives, the new entries that it makes public and those that stay hidden, and the entries of earlier files, hidden
till now, that it makes public. -/
structure Filed (α : Type) where
  result : α
  now : Entries
  shut : Entries
  again : Entries := []

/-- The table holds the entries. -/
def Holds (t : Table) (entries : Entries) : Prop := ∀ e ∈ entries, t e.1 = some e.2

/-- The file's new entries fit the table, which holds those shown again. -/
def Filed.Goes {α : Type} (file : Filed α) (t : Table) : Prop := Fits (file.now ++ file.shut) t ∧ Holds t file.again

/-- No hidden input of the file is one that the second half may program. -/
def Filed.Dark {α : Type} (programmed : BitString → Prop) (file : Filed α) : Prop := ∀ e ∈ file.shut, ¬ programmed e.1

/-- A law of files: it may abort, and a file stands behind a program of questions, which are asked of the table. -/
abbrev FileLaw (α : Type) : Type := PMF (Option (DeterministicOracleAlgorithm (Filed α)))

/-- **A file on one table**: the questions are asked, the entries must fit and are added, all of them. -/
def fileU (t : Table) (law : FileLaw α) : PMF (Option (α × Table)) :=
  obind law fun program => (program.asExperimentStep.answeredBy Table.answer t).map fun r =>
    if r.1.Goes r.2 then some (r.1.result, add r.2 (r.1.now ++ r.1.shut)) else none

/-- The input is hidden and has no public answer. -/
def Hit (t : Table) (hidden : Entries) (x : BitString) : Prop := t x = none ∧ tableOf hidden x ≠ none

/-- A question to the public table beside hidden entries. -/
def askI (t : Table) (hidden : Entries) (x : BitString) : PMF (Option (Digest × Table)) :=
  if Hit t hidden x then PMF.pure none else (t.answer x).map some

def runI (hidden : Entries) : DeterministicOracleAlgorithm α → Table → PMF (Option (α × Table))
  | .done a, t => PMF.pure (some (a, t))
  | .query x next, t => obind (askI t hidden x) fun r => runI hidden (next r.1) r.2

/-- **A file in world I.** -/
def fileI (programmed : BitString → Prop) (t : Table) (hidden : Entries) (law : FileLaw α) : PMF (Option (α × Table × Entries)) :=
  obind law fun program => obind (runI hidden program t) fun r => PMF.pure <|
    if r.1.Goes (layer r.2 (tableOf hidden)) ∧ r.1.Dark programmed then some (r.1.result, add r.2 (r.1.now ++ r.1.again), hidden ++ r.1.shut) else none

/-! ## 2. The world -/

/-- The first half of a side in world I. -/
structure MakerI (Mode Published Outcome Report : Type) where
  Kept : Type
  start : FileLaw (Commitment × Published × Kept)
  draft : Kept → Batch Mode → FileLaw (Draft Outcome × Told Report)

structure StateI (Kept Outcome Report : Type) where
  table : Table
  hidden : Entries
  kept : Kept
  drafts : List (Draft Outcome × Option (List Bytes))
  reports : List (List Report)

/-- All answers, public and hidden. -/
def StateI.full {Kept : Type} (s : StateI Kept Outcome Report) : Table := layer s.table (tableOf s.hidden)

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

/-- A bit check in world I: the core's bit check on the public table. The salts are drawn without a question. -/
def bitCheckI {Kept : Type} (slots : ℕ) (s : StateI Kept Outcome Report) (batch : ℕ) (reports : List Report) :
    PMF (Option (ProofFiles × List Bytes × List Report) × StateI Kept Outcome Report) :=
  match s.drafts[batch]? with
  | none => PMF.pure (none, s)
  | some (draft, some files) => PMF.pure (some (draft.files, files, reports), s)
  | some (draft, none) => (lawOf (drafter.salts draft)).map fun salted =>
    let opened := opened drafter slots draft salted.1 reports
    (some (draft.files, opened.map (·.1), reports),
      { s with table := programAll s.table (opened.map (·.2) ++ salted.2), drafts := s.drafts.set batch (draft, some (opened.map (·.1))) })

/-- **World I**, over a maker of files. -/
def draftedI (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ) :
    World (OptionT PMF) (proofsOnly Mode Published Report) where
  State := StateI maker.Kept Outcome Report
  start := OptionT.mk <| (fileI programmed table [] maker.start).map <| Option.map fun made =>
    (made.1.1, made.1.2.1, ⟨made.2.1, made.2.2, made.1.2.2, [], []⟩)
  draw bound := OptionT.mk ((PMF.uniformOfFintype (Fin (bound + 1))).map some)
  query s input := OptionT.mk <| (askI s.table s.hidden input).map <| Option.map fun answered => (answered.1, { s with table := answered.2 })
  batch s batch := OptionT.mk <| (fileI programmed s.table s.hidden (maker.draft s.kept batch)).map <| Option.map fun made =>
    let draft := made.1.1
    let now := (made.1.2.1.1, inside (slotsOf batch.mode) made.1.2.1.2)
    let shown := batchShown drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft
    ((batch.mode, shown.1, batch.corrupted.zipIdx.map fun member => (member.1, shown.2 member.2)),
      ⟨programAll made.2.1 (batchPoints drafter (slotsOf batch.mode) batch.mode batch.corrupted now draft), made.2.2, s.kept,
        s.drafts ++ [(draft, none)], s.reports ++ [made.1.2.2]⟩)
  part s batch _ := OptionT.mk <|
    match s.reports[batch]? with
    | none => PMF.pure (some (none, s))
    | some later => (bitCheckI drafter slots s batch later).map some

/-! ## 3. Tools -/

section tools
variable {γ : Type}

theorem obind_map (p : PMF (Option α)) (f : α → PMF (Option β)) (g : β → γ) :
    (obind p f).map (Option.map g) = obind p fun a => (f a).map (Option.map g) := by
  unfold obind
  rw [PMF.map_bind]
  congr 1; funext o
  cases o with
  | none => exact PMF.pure_map _ _
  | some a => rfl

theorem obind_support {p : PMF (Option α)} {f : α → PMF (Option β)} {b : β} (h : obind p f (some b) ≠ 0) :
    ∃ a, p (some a) ≠ 0 ∧ f a (some b) ≠ 0 := by
  rw [obind_some] at h
  by_contra no
  push_neg at no
  refine h (ENNReal.tsum_eq_zero.mpr fun a => ?_)
  by_cases ha : p (some a) = 0
  · rw [ha, zero_mul]
  · rw [no a ha, mul_zero]

theorem map_support {p : PMF (Option α)} {g : α → β} {b : β} (h : (p.map (Option.map g)) (some b) ≠ 0) : ∃ a, p (some a) ≠ 0 ∧ g a = b := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h)
  cases o with
  | none => cases e
  | some a => exact ⟨a, (PMF.mem_support_iff _ _).mp ho, Option.some.inj e⟩

theorem map_mass {p : PMF (Option α)} (g : α → β) {a : α} (h : p (some a) ≠ 0) : (p.map (Option.map g)) (some (g a)) ≠ 0 :=
  (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨some a, (PMF.mem_support_iff _ _).mpr h, rfl⟩)

theorem le_of_eq_underA {p q : PMF (Option α)} (e : p = q) : UnderA p q := e ▸ UnderA.refl p

theorem obind_underA {p : PMF (Option α)} {f g : α → PMF (Option β)} (h : ∀ a, UnderA (f a) (g a)) : UnderA (obind p f) (obind p g) := fun b => by
  rw [obind_some, obind_some]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (h a b)

theorem UnderA.map {p q : PMF (Option α)} (h : UnderA p q) (g : α → β) : UnderA (p.map (Option.map g)) (q.map (Option.map g)) := fun b => by
  rw [map_some, map_some]
  exact ENNReal.tsum_le_tsum fun a => by split <;> [exact h a; exact le_rfl]

theorem UnderA.mass {p q : PMF (Option α)} (h : UnderA p q) {a : α} (ne : p (some a) ≠ 0) : q (some a) ≠ 0 := fun e =>
  ne (le_antisymm (e ▸ h a) bot_le)

/-- A step under a law, then a value that may fail. -/
theorem under_then {A A' : Type} {p : PMF (Option A)} {q : PMF A'} {χ : A → A'} (h : Under (p.map (Option.map χ)) q) (G : A' → Option β) :
    UnderA (obind p fun r => PMF.pure (G (χ r))) (q.map G) := fun b => by
  have key := Under.via (ψ := χ) h (f := fun r => PMF.pure (some (G (χ r)))) (g := fun y => PMF.pure (G y)) (fun x _ => Under.pure _) (some b)
  rw [obind_some] at key ⊢
  refine le_trans (le_of_eq (tsum_congr fun r => ?_)) key
  simp only [PMF.pure_apply, Option.some.injEq]
  congr

end tools

/-! ## 4. Tables -/

theorem tableOf_append (a b : Entries) : tableOf (a ++ b) = layer (tableOf a) (tableOf b) := by
  funext x; exact List.lookup_append ..

theorem layer_nil (t : Table) : layer t (tableOf []) = t := by
  funext x; simp [layer, tableOf]

theorem within_add : ∀ (entries : Entries) (t : Table), t.Within (add t entries)
  | [], t => .refl t
  | _ :: rest, t => (t.within_program _).trans (within_add rest _)

theorem within_layer (t u : Table) : t.Within (layer t u) := fun x d h => by simp [layer, h]

theorem layer_none {t u : Table} {x : BitString} (h : layer t u x = none) : t x = none ∧ u x = none := by
  unfold layer at h
  cases ht : t x with
  | none => rw [ht] at h; exact ⟨rfl, by simpa using h⟩
  | some d => rw [ht] at h; simp at h

/-- Programmed points go to the public table, if no hidden input is one that may be programmed. -/
theorem programAll_layer {programmed : BitString → Prop} (t : Table) (hidden : Entries) (points : List (Bytes × Digest))
    (dark : ∀ e ∈ hidden, ¬ programmed e.1) (all : ∀ point ∈ points, programmed (bits point.1)) :
    programAll (layer t (tableOf hidden)) points = layer (programAll t points) (tableOf hidden) := by
  rw [programAll_eq, programAll_eq]
  refine add_layer t _ _ fun e he => ?_
  obtain ⟨point, hp, rfl⟩ := List.mem_map.mp he
  cases hl : tableOf hidden (bits point.1) with
  | none => rfl
  | some d => exact absurd (all point hp) (dark _ (mem_of_lookup _ _ _ hl))

/-- A file's entries that fit: the public ones go to the public table, the others to the hidden entries. -/
theorem add_fits (t : Table) (hidden now shut : Entries) (fits : Fits (now ++ shut) (layer t (tableOf hidden))) :
    layer (add t now) (tableOf (hidden ++ shut)) = add (layer t (tableOf hidden)) (now ++ shut) := by
  rw [add_append, add_layer t (tableOf hidden) now fun e he => (layer_none (fits.2 e (List.mem_append_left _ he))).2, add_eq_layer shut, layer_assoc,
    tableOf_append]

/-- Entries that the two tables hold already change nothing when they are written into the upper one. -/
theorem layer_add_held (upper lower : Table) (entries : Entries) (held : Holds (layer upper lower) entries) :
    layer (add upper entries) lower = layer upper lower := by
  funext x
  show (add upper entries x).or (lower x) = (upper x).or (lower x)
  rw [add_apply]
  cases hu : upper x with
  | some d => simp
  | none =>
    cases hp : entries.lookup x with
    | none => simp
    | some d =>
      have := held _ (mem_of_lookup _ _ _ hp)
      simp only [layer, hu, Option.none_or] at this
      simp [this]

theorem add_goes {α : Type} (t : Table) (hidden : Entries) (file : Filed α) (goes : file.Goes (layer t (tableOf hidden))) :
    layer (add t (file.now ++ file.again)) (tableOf (hidden ++ file.shut)) = add (layer t (tableOf hidden)) (file.now ++ file.shut) := by
  rw [add_append, layer_add_held, add_fits _ _ _ _ goes.1]
  intro e he
  rw [add_fits _ _ _ _ goes.1]
  exact within_add _ _ _ _ (goes.2 e he)

theorem answer_no_hit (t : Table) (hidden : Entries) (x : BitString) (no : ¬ Hit t hidden x) :
    (layer t (tableOf hidden)).answer x = (t.answer x).map fun r => (r.1, layer r.2 (tableOf hidden)) := by
  cases ht : t x with
  | none =>
    refine answer_layer t _ x ?_
    by_contra ne
    exact no ⟨ht, ne⟩
  | some d =>
    have hl : layer t (tableOf hidden) x = some d := within_layer t _ x d ht
    unfold Table.answer
    rw [PMF.map_comp]
    refine congrArg (fun f => PMF.map f _) (funext fun fresh => ?_)
    show ((layer t (tableOf hidden) x).getD fresh, _) = ((t x).getD fresh, _)
    rw [Table.program_known _ hl, hl, ht]
    show _ = (_, layer (t.program (x, fresh)) _)
    rw [Table.program_known _ ht]

/-! ## 5. Steps -/

theorem askI_under (t : Table) (hidden : Entries) (x : BitString) :
    Under ((askI t hidden x).map (Option.map fun r => (r.1, layer r.2 (tableOf hidden)))) ((layer t (tableOf hidden)).answer x) := by
  unfold askI
  split
  · rw [PMF.pure_map]; exact Under.abort _
  · next no =>
    have e : ((t.answer x).map some).map (Option.map fun r : Digest × Table => (r.1, layer r.2 (tableOf hidden))) =
        ((t.answer x).map fun r => (r.1, layer r.2 (tableOf hidden))).map some := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [answer_no_hit t hidden x no, e]
    exact Under.of_map _

theorem askI_grows {t : Table} {hidden : Entries} {x : BitString} {r : Digest × Table} (h : askI t hidden x (some r) ≠ 0) :
    (layer t (tableOf hidden)).Within (layer r.2 (tableOf hidden)) := by
  unfold askI at h
  split at h
  · simp at h
  · next no =>
    obtain ⟨z, hz, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr h)
    obtain rfl := Option.some.inj e
    refine Table.answer_within _ x (z.1, layer z.2 (tableOf hidden)) ?_
    rw [answer_no_hit t hidden x no]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hz, rfl⟩

theorem runI_under (hidden : Entries) : ∀ (program : DeterministicOracleAlgorithm α) (t : Table),
    Under ((runI hidden program t).map (Option.map fun r => (r.1, layer r.2 (tableOf hidden))))
      (program.asExperimentStep.answeredBy Table.answer (layer t (tableOf hidden)))
  | .done a, t => by
    show Under ((PMF.pure _).map _) (PMF.pure _)
    rw [PMF.pure_map]; exact Under.pure _
  | .query x next, t => by
    show Under ((obind _ _).map _) ((Table.answer _ x).bind _)
    rw [obind_map]
    exact Under.via (askI_under t hidden x) fun r _ => runI_under hidden (next r.1) r.2

theorem runI_grows (hidden : Entries) : ∀ (program : DeterministicOracleAlgorithm α) (t : Table) (r : α × Table), runI hidden program t (some r) ≠ 0 →
    (layer t (tableOf hidden)).Within (layer r.2 (tableOf hidden))
  | .done a, t, r, h => by
    have : some r = some (a, t) := by
      by_contra ne
      exact h (by simp [runI, PMF.pure_apply, ne])
    obtain rfl := Option.some.inj this
    exact .refl _
  | .query x next, t, r, h => by
    obtain ⟨z, hz, hr⟩ := obind_support h
    exact (askI_grows hz).trans (runI_grows hidden (next z.1) z.2 r hr)

/-- **A file of world I lies under the file on one table.** -/
theorem fileI_under (programmed : BitString → Prop) (t : Table) (hidden : Entries) (law : FileLaw α) :
    UnderA ((fileI programmed t hidden law).map (Option.map fun r => (r.1, layer r.2.1 (tableOf r.2.2)))) (fileU (layer t (tableOf hidden)) law) := by
  unfold fileI fileU
  rw [obind_map]
  refine obind_underA fun program => ?_
  rw [obind_map]
  refine UnderA.trans (obind_underA (g := fun r : Filed α × Table => PMF.pure ((fun y : Filed α × Table =>
    if y.1.Goes y.2 then some (y.1.result, add y.2 (y.1.now ++ y.1.shut)) else none) (r.1, layer r.2 (tableOf hidden)))) fun r => ?_)
    (under_then (runI_under hidden program t) _)
  rw [PMF.pure_map]
  by_cases goes : r.1.Goes (layer r.2 (tableOf hidden))
  · by_cases dark : r.1.Dark programmed
    · rw [if_pos ⟨goes, dark⟩]
      dsimp only
      rw [if_pos goes]
      exact le_of_eq_underA (congrArg PMF.pure (congrArg some (Prod.ext rfl (add_goes _ _ _ goes))))
    · rw [if_neg fun h => dark h.2]
      exact UnderA.abort _
  · rw [if_neg fun h => goes h.1]
    exact UnderA.abort _

theorem fileI_grows {programmed : BitString → Prop} {t : Table} {hidden : Entries} {law : FileLaw α} {r : α × Table × Entries}
    (h : fileI programmed t hidden law (some r) ≠ 0) (dark : ∀ e ∈ hidden, ¬ programmed e.1) :
    (layer t (tableOf hidden)).Within (layer r.2.1 (tableOf r.2.2)) ∧ ∀ e ∈ r.2.2, ¬ programmed e.1 := by
  obtain ⟨program, _, h⟩ := obind_support h
  obtain ⟨z, hz, h⟩ := obind_support h
  have grows := runI_grows hidden program t z hz
  by_cases goes : z.1.Goes (layer z.2 (tableOf hidden)) ∧ z.1.Dark programmed
  · rw [if_pos goes] at h
    have : some r = some (z.1.result, add z.2 (z.1.now ++ z.1.again), hidden ++ z.1.shut) := by
      by_contra ne
      exact h (by simp [PMF.pure_apply, ne])
    obtain rfl := Option.some.inj this
    refine ⟨grows.trans ?_, fun e he => ?_⟩
    · show Table.Within _ (layer (add z.2 (z.1.now ++ z.1.again)) (tableOf (hidden ++ z.1.shut)))
      rw [add_goes _ _ _ goes.1]
      exact within_add _ _
    · rcases List.mem_append.mp he with he | he
      · exact dark e he
      · exact goes.2 e he
  · rw [if_neg goes] at h
    simp at h

theorem pure_mass {a b : α} (h : (PMF.pure a) b ≠ 0) : b = a := by
  by_contra ne
  exact h (by simp [PMF.pure_apply, ne])

theorem pure_underA {A B D : Type} (a : A) (g : A → D) (y : B) (k : B → D) (e : g a = k y) :
    UnderA ((PMF.pure (some a)).map (Option.map g)) ((PMF.pure y).map fun m => some (k m)) := by
  rw [PMF.pure_map, PMF.pure_map]
  show UnderA (PMF.pure (some (g a))) _
  rw [e]
  exact UnderA.refl _

section bitChecks
variable {Kept : Type} (slots : ℕ) (batch : ℕ) (reports : List Report)

theorem bitCheckStep_new (quiet : ∀ draft, (drafter.salts draft).QueryBound 0) (state : Table × Kept × List (Draft Outcome × Option (List Bytes)))
    {draft : Draft Outcome} (hd : state.2.2[batch]? = some (draft, none)) :
    bitCheckStep drafter slots state batch reports = (lawOf (drafter.salts draft)).map fun salted =>
      (some (draft.files, (opened drafter slots draft salted.1 reports).map (·.1), reports),
        programAll state.1 ((opened drafter slots draft salted.1 reports).map (·.2) ++ salted.2), state.2.1,
        state.2.2.set batch (draft, some ((opened drafter slots draft salted.1 reports).map (·.1)))) := by
  unfold bitCheckStep
  rw [hd]
  show ((drafter.salts draft).answeredBy Table.answer state.1).bind _ = _
  rw [answeredBy_quiet Table.answer (fun _ _ => false) _ _ (quiet draft), PMF.bind_map]
  exact PMF.bind_pure_comp _ _

theorem bitCheckStep_none (state : Table × Kept × List (Draft Outcome × Option (List Bytes))) (hd : state.2.2[batch]? = none) :
    bitCheckStep drafter slots state batch reports = PMF.pure (none, state) := by
  unfold bitCheckStep; rw [hd]; rfl

theorem bitCheckStep_old (state : Table × Kept × List (Draft Outcome × Option (List Bytes))) {draft : Draft Outcome} {files : List Bytes}
    (hd : state.2.2[batch]? = some (draft, some files)) :
    bitCheckStep drafter slots state batch reports = PMF.pure (some (draft.files, files, reports), state) := by
  unfold bitCheckStep; rw [hd]; rfl

theorem bitCheckI_new (s : StateI Kept Outcome Report) {draft : Draft Outcome} (hd : s.drafts[batch]? = some (draft, none)) :
    bitCheckI drafter slots s batch reports = (lawOf (drafter.salts draft)).map fun salted =>
      (some (draft.files, (opened drafter slots draft salted.1 reports).map (·.1), reports),
        { s with table := programAll s.table ((opened drafter slots draft salted.1 reports).map (·.2) ++ salted.2),
                 drafts := s.drafts.set batch (draft, some ((opened drafter slots draft salted.1 reports).map (·.1))) }) := by
  unfold bitCheckI; rw [hd]

theorem bitCheckI_none (s : StateI Kept Outcome Report) (hd : s.drafts[batch]? = none) :
    bitCheckI drafter slots s batch reports = PMF.pure (none, s) := by
  unfold bitCheckI; rw [hd]

theorem bitCheckI_old (s : StateI Kept Outcome Report) {draft : Draft Outcome} {files : List Bytes} (hd : s.drafts[batch]? = some (draft, some files)) :
    bitCheckI drafter slots s batch reports = PMF.pure (some (draft.files, files, reports), s) := by
  unfold bitCheckI; rw [hd]

end bitChecks

/-! ## 6. World I lies under the drafted world -/

section lifts
variable {A B C D : Type}

theorem map_some' (p : PMF (Option A)) (G : Option A → Option D) (hG : G none = none) (d : D) :
    (p.map G) (some d) = ∑' a, if some d = G (some a) then p (some a) else 0 := by
  rw [PMF.map_apply]
  convert ((Option.some_injective A).tsum_eq (f := fun o : Option A => if some d = G o then p o else 0) fun o ho => by
    cases o with
    | none => exact absurd (by simp [hG]) ho
    | some a => exact ⟨a, rfl⟩).symm

theorem toA {p : PMF (Option A)} {q : PMF A} (h : Under p q) : UnderA p (q.map some) := fun a => by
  refine (h a).trans ?_
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum a)
  simp

/-- A step that lies under another, then a value that may fail, through maps that agree where it doesn't. -/
theorem lift_bindA {p : PMF (Option A)} {q : PMF (Option B)} {ψ : A → B} (h : UnderA (p.map (Option.map ψ)) q) (F : A → Option C) (g : C → D)
    (k : B → D) (e : ∀ a c, F a = some c → g c = k (ψ a)) : UnderA ((p.map (·.bind F)).map (Option.map g)) (q.map (Option.map k)) := fun d => by
  refine le_trans ?_ (UnderA.map h k d)
  rw [PMF.map_comp, PMF.map_comp, map_some' _ _ rfl, map_some' _ _ rfl]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases c : some d = (Option.map g ∘ fun o : Option A => o.bind F) (some a)
  · rw [if_pos c, if_pos]
    simp only [Function.comp, Option.bind_some] at c
    cases hF : F a with
    | none => rw [hF] at c; cases c
    | some y =>
      rw [hF] at c
      show some d = some (k (ψ a))
      rw [← e a y hF]; exact c
  · rw [if_neg c]; exact bot_le

theorem lift_step {p : PMF (Option A)} {q : PMF B} {ψ : A → B} (h : Under (p.map (Option.map ψ)) q) (f : A → C) (g : C → D) (k : B → D)
    (e : ∀ a, g (f a) = k (ψ a)) : UnderA ((p.map (Option.map f)).map (Option.map g)) (q.map fun b => some (k b)) := by
  have := lift_bindA (toA h) (fun a => some (f a)) g k fun a c hc => by rw [← Option.some.inj hc]; exact e a
  rw [PMF.map_comp some] at this
  have e1 : (fun o : Option A => o.bind fun a => some (f a)) = Option.map f := by funext o; cases o <;> rfl
  rw [e1] at this
  exact this

theorem lift_stepA {p : PMF (Option A)} {q : PMF (Option B)} {ψ : A → B} (h : UnderA (p.map (Option.map ψ)) q) (f : A → C) (g : C → D) (k : B → D)
    (e : ∀ a, p (some a) ≠ 0 → g (f a) = k (ψ a)) : UnderA ((p.map (Option.map f)).map (Option.map g)) (q.map (Option.map k)) := fun d => by
  refine le_trans ?_ (UnderA.map h k d)
  rw [PMF.map_comp, PMF.map_comp, map_some' _ _ rfl, map_some' _ _ rfl]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases zero : p (some a) = 0
  · simp [zero]
  · refine le_of_eq (if_congr (Eq.congr_right (congrArg some ?_)) rfl rfl)
    exact e a zero

theorem _root_.PMF.map_congr_support {p : PMF A} {f g : A → B} (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  show p.bind _ = p.bind _
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · simp only [Function.comp, h a ((PMF.mem_support_iff _ _).mpr ha)]

end lifts

/-- What ties a maker of files to a maker on tables. "holds" says what the table must hold of what is kept (the release's answers); it lasts while
the table grows. -/
structure MakerUnder (below : MakerI Mode Published Outcome Report) (above : MakerA Mode Published Outcome Report) (table : Table)
    (ok : Batch Mode → Prop) where
  kept : below.Kept → above.Kept
  holds : below.Kept → Table → Prop
  lasts : ∀ k t u, t.Within u → holds k t → holds k u
  start : Under ((fileU table below.start).map (Option.map fun r => ((r.1.1, r.1.2.1, kept r.1.2.2), r.2))) (above.start table)
  started : ∀ r, fileU table below.start (some r) ≠ 0 → holds r.1.2.2 r.2
  draft : ∀ k t b, ok b → holds k t → UnderA (fileU t (below.draft k b)) (above.draft (kept k) b t)

/-- All points of the second half lie in the set, and the salts of a bit check are drawn without a question. -/
structure Programs (programmed : BitString → Prop) (drafter : Drafter Mode Published Outcome Verdict Report verdictOf) : Prop where
  batch : ∀ slots mode requests now draft, ∀ point ∈ batchPoints drafter slots mode requests now draft, programmed (bits point.1)
  bitCheck : ∀ slots draft reports, ∀ salted ∈ (lawOf (drafter.salts draft)).support,
    ∀ point ∈ (opened drafter slots draft salted.1 reports).map (·.2) ++ salted.2, programmed (bits point.1)
  quiet : ∀ draft, (drafter.salts draft).QueryBound 0

variable {drafter} {programmed : BitString → Prop}

/-- The state of the drafted world that a state of world I stands for. -/
def MakerUnder.state {below : MakerI Mode Published Outcome Report} {above : MakerA Mode Published Outcome Report} {table : Table} {ok : Batch Mode → Prop}
    (h : MakerUnder below above table ok) (s : StateI below.Kept Outcome Report) : DraftedState above.Kept Outcome Report :=
  ((s.full, h.kept s.kept, s.drafts), s.reports)

/-- **World I lies under the drafted world.** -/
theorem draftedI_underA {below : MakerI Mode Published Outcome Report} {above : MakerA Mode Published Outcome Report} {table : Table} {ok : Batch Mode → Prop}
    (h : MakerUnder below above table ok) (programs : Programs programmed drafter) (slotsOf : Mode → ℕ) (slots : ℕ) :
    WorldUnderA (draftedI drafter programmed below table slotsOf slots) (draftedA drafter above table slotsOf slots) h.state
      (fun s => h.holds s.kept s.full ∧ ∀ e ∈ s.hidden, ¬ programmed e.1) ok where
  start := by
    have u : UnderA ((fileI programmed table [] below.start).map (Option.map fun r => (r.1, layer r.2.1 (tableOf r.2.2)))) (fileU table below.start) := by
      have := fileI_under programmed table [] below.start
      rwa [layer_nil] at this
    have v := UnderA.under (UnderA.map u fun r => ((r.1.1, r.1.2.1, h.kept r.1.2.2), r.2)) h.start
    rw [PMF.map_comp] at v
    have e : ((Option.map fun r : (Commitment × Published × below.Kept) × Table => ((r.1.1, r.1.2.1, h.kept r.1.2.2), r.2)) ∘
        Option.map fun r : (Commitment × Published × below.Kept) × Table × Entries => (r.1, layer r.2.1 (tableOf r.2.2))) =
        Option.map fun r => ((r.1.1, r.1.2.1, h.kept r.1.2.2), layer r.2.1 (tableOf r.2.2)) := by funext o; cases o <;> rfl
    rw [e] at v
    exact lift_step v _ _ _ fun _ => rfl
  started x hx := by
    obtain ⟨made, hm, rfl⟩ := map_support hx
    have u := fileI_under programmed table [] below.start
    rw [layer_nil] at u
    exact ⟨h.started _ (UnderA.mass u (map_mass _ hm)), (fileI_grows hm fun e he => absurd he List.not_mem_nil).2⟩
  draw bound := UnderA.refl _
  query s _ input := lift_step (askI_under s.table s.hidden input) _ _ _ fun _ => rfl
  queried s hs input x hx := by
    obtain ⟨r, hr, rfl⟩ := map_support hx
    exact ⟨h.lasts _ _ _ (askI_grows hr) hs.1, hs.2⟩
  batch s hs b hb := by
    have u := UnderA.trans (fileI_under programmed s.table s.hidden (below.draft s.kept b)) (h.draft s.kept s.full b hb hs.1)
    refine lift_stepA u _ _ (tail drafter slotsOf (h.state s) b) fun a zero => ?_
    show (_, ((_, _, _), _)) = (_, ((_, _, _), _))
    rw [programAll_layer _ _ _ (fileI_grows zero hs.2).2 (programs.batch _ _ _ _ _)]
    rfl
  batched s hs b hb x hx := by
    obtain ⟨made, hm, rfl⟩ := map_support hx
    have g := fileI_grows hm hs.2
    refine ⟨h.lasts _ _ _ (g.1.trans ?_) hs.1, g.2⟩
    show Table.Within _ (layer (programAll made.2.1 _) (tableOf made.2.2))
    rw [← programAll_layer _ _ _ g.2 (programs.batch _ _ _ _ _)]
    exact within_programAll _ _
  part s hs n ask := by
    show UnderA ((match s.reports[n]? with | none => _ | some later => _ : PMF _).map _) (match s.reports[n]? with | none => _ | some later => _)
    cases s.reports[n]? with
    | none =>
      show UnderA ((PMF.pure (some (none, s))).map _) (PMF.pure (some (none, h.state s)))
      rw [PMF.pure_map]; exact UnderA.refl _
    | some later =>
      show UnderA (((bitCheckI drafter slots s n later).map some).map _) ((bitCheckStep drafter slots (h.state s).1 n later).map _)
      rcases hd : s.drafts[n]? with _ | ⟨draft, _ | files⟩
      · rw [bitCheckI_none drafter slots n later s hd, bitCheckStep_none drafter slots n later (h.state s).1 hd, PMF.pure_map]
        exact pure_underA _ _ _ _ rfl
      · rw [bitCheckI_new drafter slots n later s hd, bitCheckStep_new drafter slots n later programs.quiet (h.state s).1 hd, PMF.map_comp, PMF.map_comp,
          PMF.map_comp]
        refine le_of_eq_underA (PMF.map_congr_support fun a ha => congrArg some ?_)
        show (_, ((_, _, _), _)) = (_, ((_, _, _), _))
        rw [show (h.state s).1.1 = layer s.table (tableOf s.hidden) from rfl, programAll_layer _ _ _ hs.2 (programs.bitCheck _ _ _ a ha)]
        rfl
      · rw [bitCheckI_old drafter slots n later s hd, bitCheckStep_old drafter slots n later (h.state s).1 hd, PMF.pure_map]
        exact pure_underA _ _ _ _ rfl
  parted s hs n ask x hx := by
    have hx : (match s.reports[n]? with | none => PMF.pure (some (none, s)) | some later => (bitCheckI drafter slots s n later).map some : PMF _) (some x) ≠ 0 := hx
    cases hr : s.reports[n]? with
    | none =>
      rw [hr] at hx
      obtain rfl := Option.some.inj (pure_mass hx)
      exact hs
    | some later =>
      rw [hr] at hx
      dsimp only at hx
      obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hx)
      obtain rfl := Option.some.inj e
      rcases hd : s.drafts[n]? with _ | ⟨draft, _ | files⟩
      · rw [bitCheckI_none drafter slots n later s hd] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        exact hs
      · rw [bitCheckI_new drafter slots n later s hd] at hy
        obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
        refine ⟨h.lasts _ _ _ ?_ hs.1, hs.2⟩
        show Table.Within _ (layer (programAll s.table _) (tableOf s.hidden))
        rw [← programAll_layer _ _ _ hs.2 (programs.bitCheck _ _ _ a ha)]
        exact within_programAll _ _
      · rw [bitCheckI_old drafter slots n later s hd] at hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hy
        exact hs

end FlashProve.Compiler.Twin2
