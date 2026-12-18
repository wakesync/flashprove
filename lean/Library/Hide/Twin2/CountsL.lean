-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/CountsL.lean: the counts with links. KnowsL t s: Knows, and what is kept is based on the public table. A link adds its questions and its entries.
About definitions, not programs.
-/
import Hide.Twin2.Counts
import Hide.Twin2.LooseL
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α LinkFile Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}
  {drafter : Drafter Mode Published Outcome Verdict Report verdictOf} {programmed : BitString → Prop} (maker : MakerI Mode Published Outcome Report) (table : Table)
  {slotsOf : Mode → ℕ} {slots : ℕ} (link : maker.Kept → ℕ → FileLaw (LinkFile × maker.Kept)) {budget : LinkBudget}

/-- The sizes of links and what they keep; "based" ties what is kept to the public table. -/
structure LinkSizes (rowsOf : maker.Kept → Entries) (good : maker.Kept → Prop) (based : maker.Kept → Table → Prop) (links pre entries : ℕ) : Prop where
  lasts : ∀ k t u, based k t → t.Within u → based k u
  start : ∀ r, fileB table maker.start (some r) ≠ 0 → based r.1.result.2.2 r.2.1
  rows : ∀ k n t r, based k t → 1 ≤ n → n ≤ links → fileB t (link k n) (some r) ≠ 0 →
    (∀ e ∈ r.1.again, e ∈ rowsOf k) ∧ (∀ e ∈ rowsOf r.1.result.2, e ∈ rowsOf k ∨ e ∈ r.1.now ++ r.1.shut) ∧ based r.1.result.2 r.2.1
  size : ∀ k n t r, good k → based k t → 1 ≤ n → n ≤ links → fileB t (link k n) (some r) ≠ 0 →
    r.2.2.length ≤ pre ∧ (r.1.now ++ r.1.shut).length ≤ entries ∧ good r.1.result.2

def KnowsL (rowsOf : maker.Kept → Entries) (good : maker.Kept → Prop) (based : maker.Kept → Table → Prop) (most t : ℕ) (s : PubL Outcome Report × maker.Kept × Entries) : Prop :=
  Knows maker rowsOf good most t s ∧ based s.2.1 s.1.table

variable {maker table link} {rowsOf : maker.Kept → Entries} {good : maker.Kept → Prop} {based : maker.Kept → Table → Prop} {ok : Batch Mode → Prop}
  {start pre entries most links pre' entries' t : ℕ} {s : PubL Outcome Report × maker.Kept × Entries}

theorem runI_of_runL {program : DeterministicOracleAlgorithm α} {t r} (b : runL program t r ≠ 0) : runI [] program t (some (r.1, r.2.1)) ≠ 0 := by
  rw [runI_eq]
  exact (PMF.mem_support_map_iff ..).2 ⟨r, b, if_neg fun ⟨x, _, m⟩ => m rfl⟩

/-- LooseL's LinkRows gives the first three fields. -/
theorem LinkSizes.of_rows (rows : LinkRows maker table link rowsOf based links)
    (size : ∀ k n t r, good k → based k t → 1 ≤ n → n ≤ links → fileB t (link k n) (some r) ≠ 0 →
      r.2.2.length ≤ pre' ∧ (r.1.now ++ r.1.shut).length ≤ entries' ∧ good r.1.result.2) : LinkSizes maker table link rowsOf good based links pre' entries' where
  lasts := rows.lasts
  start r ho := let ⟨program, a, b⟩ := fileB_some ho; rows.start program _ a (runI_of_runL b)
  rows k n t r h one le ho := by
    obtain ⟨program, a, b⟩ := fileB_some ho
    have := rows.link k n t [] program _ (by rwa [layer_nil]) one le a (runI_of_runL b)
    rwa [layer_nil] at this
  size := size

theorem KnowsL.mono {u : ℕ} (h : KnowsL maker rowsOf good based most t s) (le : t ≤ u) : KnowsL maker rowsOf good based most u s := ⟨h.1.mono le, h.2⟩

theorem KnowsL.bare {p : PubL Outcome Report} {g} (h : KnowsL maker rowsOf good based most t (p, g)) : KnowsL maker rowsOf good based most t (p.bare, g) := ⟨h.1.bare, h.2⟩

theorem knowsL_afterStart (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (more : LinkSizes maker table link rowsOf good based links pre' entries') {n : ℕ} (few : Sparse n table) {r} (ho : fileB table maker.start (some r) ≠ 0) :
    KnowsL maker rowsOf good based most (n + start) (afterStart (Outcome := Outcome) (Report := Report) programmed r).2.2 :=
  ⟨knows_afterStart rows sizes few ho, more.lasts _ _ _ (more.start r ho) (within_add _ _)⟩

theorem knowsL_answer (more : LinkSizes maker table link rowsOf good based links pre' entries') (h : KnowsL maker rowsOf good based most t s) {x r}
    (hr : s.1.table.answer x r ≠ 0) : KnowsL maker rowsOf good based most (t + 1) ({ s.1 with table := r.2 }, s.2) :=
  ⟨knows_answer h.1 hr, more.lasts _ _ _ h.2 (Table.answer_within _ x r hr)⟩

theorem knowsL_afterFile (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (more : LinkSizes maker table link rowsOf good based links pre' entries') (h : KnowsL maker rowsOf good based most t s) {b} (fits : ok b) {r}
    (ho : fileB s.1.table (maker.draft s.2.1 b) (some r) ≠ 0) :
    let y := afterFile (Published := Published) drafter programmed slotsOf s.1 s.2 b r
    KnowsL maker rowsOf good based most (t + (pre + entries + 4 * most)) (y.2, s.2) ∧ (y.2.asked ++ y.2.own).length ≤ pre + entries :=
  have k := knows_afterFile rows sizes h.1 fits ho
  ⟨⟨k.1, more.lasts _ _ _ (more.lasts _ _ _ (more.lasts _ _ _ h.2 (fileB_asked ho).1) (within_add _ _)) (within_programAll _ _)⟩, k.2⟩

theorem knowsL_loosePart (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (more : LinkSizes maker table link rowsOf good based links pre' entries') (h : KnowsL maker rowsOf good based most t s) {n ask o}
    (ho : (looseSteps drafter programmed maker slotsOf slots).part s.2 s.1 n ask o ≠ 0) : ∃ y, o = some y ∧ KnowsL maker rowsOf good based most t (y.2, s.2) := by
  obtain ⟨y, rfl, k⟩ := knows_loosePart sizes h.1 ho
  refine ⟨y, rfl, k, more.lasts _ _ _ h.2 ?_⟩
  simp only [looseSteps] at ho
  split at ho
  · cases pure_mass ho; exact .refl _
  · obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 ho
    cases e
    unfold bitCheckI at hr
    split at hr
    · obtain rfl := pure_mass hr; exact .refl _
    · obtain rfl := pure_mass hr; exact .refl _
    · obtain ⟨salted, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact within_programAll _ _

/-- **A link.** -/
theorem knowsL_afterLink (more : LinkSizes maker table link rowsOf good based links pre' entries') (h : KnowsL maker rowsOf good based most t s) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links)
    {r} (ho : fileB s.1.table (link s.2.1 n) (some r) ≠ 0) :
    let y := afterLink programmed s r
    KnowsL maker rowsOf good based most (t + (pre' + entries')) y.2 ∧ (y.2.1.asked ++ y.2.1.own).length ≤ pre' + entries' := by
  obtain ⟨program, -, run⟩ := fileB_some ho
  obtain ⟨⟨g, known, k, c, d⟩, b⟩ := h
  obtain ⟨again, rows, b'⟩ := more.rows _ n _ r b one le ho
  obtain ⟨l1, l2, g'⟩ := more.size _ n _ r g b one le ho
  have dom : ∀ y, layer (add r.2.1 (r.1.now ++ r.1.again)) (tableOf (s.2.2 ++ r.1.shut)) y ≠ none ↔
      layer s.1.table (tableOf s.2.2) y ≠ none ∨ y ∈ r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1) := fun y => by
    have held : y ∈ r.1.again.map (·.1) → layer s.1.table (tableOf s.2.2) y ≠ none := fun m => by
      obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
      exact known e' (again e' m')
    rw [layer_ne, tableOf_ne] at held
    simp only [layer_ne, add_ne, tableOf_ne, runL_ne _ _ _ run, List.map_append, List.mem_append]
    tauto
  refine ⟨⟨⟨g', fun e m => (dom _).2 ((rows e m).imp (known e) fun m => List.mem_append_right _ (List.mem_map_of_mem m)), _, c.more _ fun y hy => (dom y).1 hy, ?_⟩,
    more.lasts _ _ _ b' (within_add _ _)⟩, ?_⟩
  · show _ + 2 * most * s.1.drafts.countP _ ≤ _
    rw [List.length_append, List.length_map]; omega
  · show (r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1)).length ≤ _
    rw [List.length_append, List.length_map]; omega

/-! ## The marked world -/

section marked
variable (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
  (more : LinkSizes maker table link rowsOf good based links pre' entries')

include rows sizes more in
theorem knowsL_start {n : ℕ} (few : Sparse n table) {x} (h : (markedI drafter programmed maker table slotsOf slots).start (some x) ≠ 0) :
    KnowsL maker rowsOf good based most (n + start) x.1.2.2 := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).start).support from h)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    exact (knowsL_afterStart rows sizes more few ho).bare

include more in
theorem knowsL_query (h : KnowsL maker rowsOf good based most t s) {x y} (step : (markedI drafter programmed maker table slotsOf slots).query s x y ≠ 0) :
    KnowsL maker rowsOf good based most (t + 1) y.2 := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show y ∈ ((markedI drafter programmed maker table slotsOf slots).query s x).support from step)
  exact knowsL_answer more h hr

include rows sizes more in
theorem knowsL_batch (h : KnowsL maker rowsOf good based most t s) {b} (fits : ok b) {x} (step : (markedI drafter programmed maker table slotsOf slots).batch s b (some x) ≠ 0) :
    KnowsL maker rowsOf good based most (t + (pre + entries + 4 * most)) x.1.2 ∧ x.2.1.length ≤ pre + entries := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).batch s b).support from step)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    exact (knowsL_afterFile rows sizes more h fits ho).imp_left (·.bare)

include sizes more in
theorem knowsL_part (h : KnowsL maker rowsOf good based most t s) {n ask x} (step : (markedI drafter programmed maker table slotsOf slots).part s n ask x ≠ 0) :
    KnowsL maker rowsOf good based most t x.2 := by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show x ∈ ((markedI drafter programmed maker table slotsOf slots).part s n ask).support from step)
  obtain ⟨y, rfl, k⟩ := knowsL_loosePart sizes more h ho
  exact k.bare

include more in
/-- **later_kinds' "linked".** -/
theorem knowsL_link (h : KnowsL maker rowsOf good based most t s) {n : ℕ} (one : 1 ≤ n) (le : n ≤ links) {x}
    (step : markedLink drafter programmed maker table slotsOf slots link s n (some x) ≠ 0) :
    KnowsL maker rowsOf good based most (t + (pre' + entries')) x.1.2 ∧ x.2.1.length ≤ pre' + entries' := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ (markedLink drafter programmed maker table slotsOf slots link s n).support from step)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    exact (knowsL_afterLink more h one le ho).imp_left fun k => KnowsL.bare (p := (afterLink programmed s r).2.1) k

end marked

/-! ## The last table of the loose world with links -/

/-- **The count**: after q questions and n turns. -/
theorem looseL_count (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (more : LinkSizes maker table link rowsOf good based budget.links pre' entries') {n₀ : ℕ} (few : Sparse n₀ table)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, okWithLinks ok b)
    {adversary : Commitment → Published → Adversary ((proofsOnly Mode Published Report).withLinks LinkFile)} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) :
    ∀ y, looseStart programmed maker table (some y) ≠ 0 → ∀ z, (traced (looseL drafter programmed maker table slotsOf slots link budget) scheduler (adversary y.1 y.2.1) n
      { commitment := y.1, published := y.2.1 } ([], y.2.2)).run (some z) ≠ 0 →
      KnowsL maker rowsOf good based most (n₀ + start + q + n * (pre + entries + 4 * most) + budget.links * (pre' + entries')) z.2.2 := by
  intro y hy z hz
  rw [loose_start] at hy
  obtain ⟨r, hr, rfl⟩ := some_of_map hy
  have k := traced_count (W := looseL drafter programmed maker table slotsOf slots link budget)
    (inv := fun t s => s.1.count Served.link ≤ budget.links ∧ KnowsL maker rowsOf good based most (t + s.1.count Served.link * (pre' + entries')) s.2)
    (ok := okWithLinks ok) (grow := pre + entries + 4 * most)
    (fun _ _ _ le h => ⟨h.1, h.2.mono (by omega)⟩) (fun t s x y h e => ?_) (fun t s b y h fit e => ?_) (fun t s n ask y h e => ?_) fits _ q parts 0 n (n₀ + start) _ _ z (bounded _ _)
    ⟨Nat.zero_le _, (knowsL_afterStart rows sizes more few hr).mono (Nat.le_add_right _ _)⟩ hz
  · exact k.2.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ k.1) _)
  · have e' := e
    rw [show ((looseL drafter programmed maker table slotsOf slots link budget).query s x).run = _ from run_then _ _] at e'
    obtain ⟨u, m, rfl⟩ := some_of_map e'
    obtain ⟨w, m', rfl⟩ := some_of_map (f := fun z : Digest × PubL Outcome Report => (z.1, z.2, s.2.2)) m
    obtain ⟨a, ha, e₂⟩ := (PMF.mem_support_map_iff ..).1 m'
    obtain rfl := Option.some.inj e₂
    have := knowsL_answer more h.2 ha
    exact ⟨h.1, (this.1.same rfl rfl).mono (by dsimp only; omega), this.2⟩
  · obtain ⟨mode, members⟩ := b
    by_cases allows : budget.Allows s.1 mode
    · cases mode with
      | none =>
        rw [show ((looseL drafter programmed maker table slotsOf slots link budget).batch s ⟨none, members⟩).run = _ from run_link _ _ _ _ _ allows] at e
        obtain ⟨u, m, rfl⟩ := some_of_map e
        obtain ⟨r', hr', rfl⟩ := some_of_map m
        have lt : s.1.count Served.link < budget.links := allows
        refine ⟨by simp; omega, (knowsL_afterLink more h.2 (Nat.le_add_left _ _) lt hr').1.mono ?_⟩
        simp [Nat.add_mul]; omega
      | some mode =>
        rw [show ((looseL drafter programmed maker table slotsOf slots link budget).batch s ⟨some mode, members⟩).run = _ from run_batch _ _ _ _ _ allows] at e
        obtain ⟨u, m, rfl⟩ := some_of_map e
        obtain ⟨w, m', rfl⟩ := some_of_map (f := fun z : Shown (proofsOnly Mode Published Report) × PubL Outcome Report => (z.1, z.2, s.2.2)) m
        obtain ⟨r', hr', rfl⟩ := some_of_map (loose_batch drafter programmed maker slotsOf slots s.2.2 s.2.1 ⟨mode, members⟩ ▸ m')
        refine ⟨by simpa using h.1, (knowsL_afterFile rows sizes more h.2 (fit mode rfl) hr').1.mono ?_⟩
        simp; omega
    · rw [show (looseL drafter programmed maker table slotsOf slots link budget).batch s ⟨mode, members⟩ = _ from withLinks_refused _ _ _ _ _ allows] at e
      cases pure_mass e
      exact ⟨by simpa using h.1, h.2.mono (by simp)⟩
  · cases found : batchAt s.1 n with
    | none =>
      rw [show (looseL drafter programmed maker table slotsOf slots link budget).part s n ask = _ from withLinks_part_none _ _ _ _ found ask] at e
      cases pure_mass e; exact h
    | some batch =>
      rw [show ((looseL drafter programmed maker table slotsOf slots link budget).part s n ask).run = _ from run_part _ _ _ _ found ask] at e
      obtain ⟨u, m, rfl⟩ := some_of_map e
      obtain ⟨w, m', rfl⟩ := some_of_map (f := fun z : Option (proofsOnly Mode Published Report).Part × PubL Outcome Report => (z.1, z.2, s.2.2)) m
      obtain ⟨y, e₂, k⟩ := knowsL_loosePart sizes more h.2 m'
      cases e₂; exact ⟨h.1, k⟩

/-- The public table is as sparse. -/
theorem KnowsL.sparse (h : KnowsL maker rowsOf good based most t s) : Sparse t s.1.table :=
  (h.1.few.more [] fun _ hx => .inl (layer_ne.2 (.inl hx))).mono (by simp)

end FlashProve.Compiler.Twin2
