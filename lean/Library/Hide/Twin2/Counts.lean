-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Counts.lean: how many inputs the marked world knows. Sparse n t (StartHits): at most n inputs have an answer. Knows t s: the public table with the start's hidden
entries has at most t inputs, room for the bit checks to come counted in. A question adds 1, a batch its questions, its entries and 4 points a slot, a bit check nothing.
About definitions, not programs.
-/
import Hide.Twin2.MarkedI
import Hide.Twin2.StartHits
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

/-! ## 1. Tables -/

theorem Sparse.mono {t : Table} {n m : ℕ} (h : Sparse n t) (le : n ≤ m) : Sparse m t := let ⟨l, a, b⟩ := h; ⟨l, a.trans le, b⟩

/-- More inputs, from a list. -/
theorem Sparse.more {t t' : Table} {n : ℕ} (h : Sparse n t) (l' : List BitString) (sub : ∀ x, t' x ≠ none → t x ≠ none ∨ x ∈ l') : Sparse (n + l'.length) t' :=
  let ⟨l, a, b⟩ := h
  ⟨l ++ l', by rw [List.length_append]; omega, fun x hx => List.mem_append.2 ((sub x hx).imp_left (b x))⟩

theorem layer_ne {a b : Table} {x : BitString} : layer a b x ≠ none ↔ a x ≠ none ∨ b x ≠ none := by
  unfold layer; cases a x <;> cases b x <;> simp

theorem tableOf_ne {entries : Entries} {x : BitString} : tableOf entries x ≠ none ↔ x ∈ entries.map (·.1) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 h
    exact List.mem_map_of_mem (f := (·.1)) (mem_of_lookup _ _ _ hd)
  · obtain ⟨e, m, rfl⟩ := List.mem_map.1 h
    obtain ⟨d, hd⟩ := lookup_some_of_mem (x := e.1) (d := e.2) m
    exact Option.ne_none_iff_exists'.2 ⟨d, hd⟩

theorem add_ne {t : Table} {entries : Entries} {x : BitString} : add t entries x ≠ none ↔ t x ≠ none ∨ x ∈ entries.map (·.1) := by
  rw [add_eq_layer, layer_ne, tableOf_ne]

theorem answer_ne {t : Table} {x : BitString} {r : Digest × Table} (h : t.answer x r ≠ 0) (y : BitString) : r.2 y ≠ none ↔ t y ≠ none ∨ y = x := by
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show r ∈ (t.answer x).support from h)
  show (t y).or _ ≠ none ↔ _
  cases t y <;> simp

theorem runL_ne {α : Type} : ∀ (program : DeterministicOracleAlgorithm α) (t : Table) (z : α × Table × List BitString), runL program t z ≠ 0 →
    ∀ y, z.2.1 y ≠ none ↔ t y ≠ none ∨ y ∈ z.2.2
  | .done a, t, z, h, y => by obtain rfl := pure_mass h; simp
  | .query x next, t, z, h, y => by
    obtain ⟨r, hr, h⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ (runL (.query x next) t).support from h)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    rw [runL_ne _ _ w hw y, answer_ne hr]
    by_cases h0 : t x = none
    · simp [h0, or_assoc]
    · simp only [h0, if_false, List.nil_append]
      exact ⟨fun a => a.elim (·.elim .inl fun e => .inl (e ▸ h0)) .inr, fun a => a.imp_left .inl⟩

theorem runL_length {α : Type} : ∀ (program : DeterministicOracleAlgorithm α) (n : ℕ) (t : Table) (z : α × Table × List BitString),
    program.asExperimentStep.QueryBound n → runL program t z ≠ 0 → z.2.2.length ≤ n
  | .done a, _, t, z, _, h => by obtain rfl := pure_mass h; simp
  | .query _ _, 0, _, _, b, _ => b.elim
  | .query x next, n + 1, t, z, b, h => by
    obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ (runL (.query x next) t).support from h)
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    have := runL_length _ n _ w (b r.1) hw
    split_ifs <;> simp <;> omega

variable {α Mode Published Outcome Verdict Report : Type} {verdictOf : Report → Option Verdict}

theorem fileB_some {t : Table} {law : FileLaw α} {r} (h : fileB t law (some r) ≠ 0) : ∃ program, law (some program) ≠ 0 ∧ runL program t r ≠ 0 := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some r ∈ (fileB t law).support from h)
  obtain rfl : o = some r := by
    cases o with
    | none => cases e
    | some r' => simp only [Option.bind_some] at e; split_ifs at e; exact e
  obtain ⟨program, a, b⟩ := obind_support ho
  obtain ⟨w, hw, e⟩ := (PMF.mem_support_map_iff ..).1 (show some r ∈ ((runL program t).map some).support from b)
  exact ⟨program, a, Option.some.inj e ▸ hw⟩

theorem YieldsFile.runL {law : FileLaw α} {Q : Filed α → Prop} (h : YieldsFile law Q) {program t r} (a : law (some program) ≠ 0) (b : runL program t r ≠ 0) : Q r.1 := by
  refine h program a [] t (r.1, r.2.1) ?_
  rw [runI_eq]
  exact (PMF.mem_support_map_iff ..).2 ⟨r, b, if_neg fun ⟨x, _, m⟩ => m rfl⟩

variable (drafter : Drafter Mode Published Outcome Verdict Report verdictOf)

theorem batchPoints_length (slots : ℕ) (mode : Mode) (requests now draft) : (batchPoints drafter slots mode requests now draft).length ≤ 2 * slots := by
  have each : ∀ slot, ((((fitted drafter slots mode requests now draft).lookup slot).join.map (·.2)).getD []).length ≤ 2 := fun slot => by
    cases h : ((fitted drafter slots mode requests now draft).lookup slot).join with
    | none => simp
    | some y =>
      obtain ⟨x, -, e⟩ := List.mem_map.1 (mem_of_lookup' _ _ _ (Option.join_eq_some_iff.1 h))
      have e := (Prod.mk.inj e).2
      split_ifs at e
      simp only [Drafter.fit, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨_, -, e⟩ := e
      cases e; exact le_rfl
  unfold batchPoints
  generalize hf : (fun slot => (((fitted drafter slots mode requests now draft).lookup slot).join.map (·.2)).getD []) = f
  replace each : ∀ slot, (f slot).length ≤ 2 := fun slot => hf ▸ each slot
  have : ∀ n, ((List.range n).flatMap f).length ≤ 2 * n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton]; have := each n; omega
  exact this slots

/-! ## 2. The marked world -/

variable (programmed : BitString → Prop) (maker : MakerI Mode Published Outcome Report) (table : Table) (slotsOf : Mode → ℕ) (slots : ℕ)

/-- The sizes of files: the start's questions and entries together, a draft's questions and entries, the slots; good holds of what the start keeps. -/
structure FileSizes (good : maker.Kept → Prop) (ok : Batch Mode → Prop) (start pre entries most : ℕ) : Prop where
  start : ∀ r, fileB table maker.start (some r) ≠ 0 → r.2.2.length + (r.1.now ++ r.1.shut).length ≤ start ∧ good r.1.result.2.2
  draft : ∀ k b, good k → ok b → ∀ t r, fileB t (maker.draft k b) (some r) ≠ 0 → r.2.2.length ≤ pre ∧ (r.1.now ++ r.1.shut).length ≤ entries
  slotsOf : ∀ mode, slotsOf mode ≤ most
  slots : slots ≤ most
  bitChecked : ∀ outcome, drafter.bitChecked outcome ≤ most
  salts : ∀ draft x, lawOf (drafter.salts draft) x ≠ 0 → x.2.length ≤ most

/-- **The state knows at most t inputs**, with room for the bit checks of its drafts. -/
def Knows (rowsOf : maker.Kept → Entries) (good : maker.Kept → Prop) (most t : ℕ) (s : PubL Outcome Report × maker.Kept × Entries) : Prop :=
  good s.2.1 ∧ (∀ e ∈ rowsOf s.2.1, layer s.1.table (tableOf s.2.2) e.1 ≠ none) ∧
    ∃ k, Sparse k (layer s.1.table (tableOf s.2.2)) ∧ k + 2 * most * s.1.drafts.countP (·.2.isNone) ≤ t

variable {drafter programmed maker table slotsOf slots} {rowsOf : maker.Kept → Entries} {good : maker.Kept → Prop} {ok : Batch Mode → Prop}
  {start pre entries most t : ℕ} {s : PubL Outcome Report × maker.Kept × Entries}

theorem Knows.mono {u : ℕ} (h : Knows maker rowsOf good most t s) (le : t ≤ u) : Knows maker rowsOf good most u s :=
  let ⟨a, b, k, c, d⟩ := h; ⟨a, b, k, c, d.trans le⟩

theorem Knows.few (h : Knows maker rowsOf good most t s) : Sparse t (layer s.1.table (tableOf s.2.2)) :=
  let ⟨_, _, _, c, d⟩ := h; c.mono (by omega)

/-- Knows reads the table and which drafts are bit-checked. -/
theorem Knows.same (h : Knows maker rowsOf good most t s) {p : PubL Outcome Report} (a : p.table = s.1.table)
    (b : p.drafts.countP (·.2.isNone) = s.1.drafts.countP (·.2.isNone)) : Knows maker rowsOf good most t (p, s.2) := by
  unfold Knows at h ⊢
  simpa only [a, b] using h

theorem knows_afterStart (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) {n : ℕ}
    (few : Sparse n table) {r} (ho : fileB table maker.start (some r) ≠ 0) :
    Knows maker rowsOf good most (n + start) (afterStart (Outcome := Outcome) (Report := Report) programmed r).2.2 := by
  obtain ⟨program, a, b⟩ := fileB_some ho
  obtain ⟨len, g⟩ := sizes.start r ho
  have none_ : r.1.again = [] := List.eq_nil_iff_forall_not_mem.2 fun e m => List.not_mem_nil (rows.first.runL a b e m)
  have dom : ∀ y, layer (add r.2.1 (r.1.now ++ r.1.again)) (tableOf r.1.shut) y ≠ none ↔ table y ≠ none ∨ y ∈ r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1) := fun y => by
    rw [layer_ne, add_ne, tableOf_ne, runL_ne _ _ _ b, none_]; simp [or_assoc]
  refine ⟨g, fun e m => (dom _).2 (.inr (List.mem_append_right _ (List.mem_map_of_mem (rows.start.runL a b e m)))), _,
    few.more _ fun y hy => (dom y).1 hy, ?_⟩
  simp only [List.length_append, List.length_map] at len ⊢
  show _ + 2 * most * 0 ≤ _
  omega

theorem knows_answer (h : Knows maker rowsOf good most t s) {x r} (hr : s.1.table.answer x r ≠ 0) :
    Knows maker rowsOf good most (t + 1) ({ s.1 with table := r.2 }, s.2) := by
  obtain ⟨a, b, k, c, d⟩ := h
  have dom : ∀ y, layer r.2 (tableOf s.2.2) y ≠ none ↔ layer s.1.table (tableOf s.2.2) y ≠ none ∨ y ∈ [x] := fun y => by
    rw [layer_ne, layer_ne, answer_ne hr]; simp only [List.mem_singleton]; tauto
  exact ⟨a, fun e m => (dom _).2 (.inl (b e m)), k + 1, c.more [x] fun y hy => (dom y).1 hy, by show _ + 2 * most * s.1.drafts.countP _ ≤ _; omega⟩

theorem knows_afterFile (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (h : Knows maker rowsOf good most t s) {b} (fits : ok b) {r} (ho : fileB s.1.table (maker.draft s.2.1 b) (some r) ≠ 0) :
    let y := afterFile (Published := Published) drafter programmed slotsOf s.1 s.2 b r
    Knows maker rowsOf good most (t + (pre + entries + 4 * most)) (y.2, s.2) ∧ (y.2.asked ++ y.2.own).length ≤ pre + entries := by
  obtain ⟨program, a, run⟩ := fileB_some ho
  obtain ⟨g, known, k, c, d⟩ := h
  obtain ⟨l1, l2⟩ := sizes.draft _ b g fits _ r ho
  set points := batchPoints drafter (slotsOf b.mode) b.mode b.corrupted (r.1.result.2.1.1, inside (slotsOf b.mode) r.1.result.2.1.2) r.1.result.1
  have l3 : points.length ≤ 2 * most := (batchPoints_length ..).trans (by have := sizes.slotsOf b.mode; omega)
  have dom : ∀ y, layer (programAll (add r.2.1 (r.1.now ++ r.1.again)) points) (tableOf s.2.2) y ≠ none ↔
      layer s.1.table (tableOf s.2.2) y ≠ none ∨ y ∈ r.2.2 ++ r.1.now.map (·.1) ++ points.map fun p => bits p.1 := fun y => by
    have again : y ∈ r.1.again.map (·.1) → layer s.1.table (tableOf s.2.2) y ≠ none := fun m => by
      obtain ⟨e', m', rfl⟩ := List.mem_map.1 m
      exact known e' ((rows.draft _ b).runL a run e' m')
    rw [layer_ne] at again
    rw [programAll_eq, layer_ne, layer_ne, add_ne, add_ne, runL_ne _ _ _ run, List.map_append, List.map_map, List.mem_append, List.mem_append, List.mem_append]
    have : ((fun x : BitString × Digest => x.1) ∘ fun point : Bytes × Digest => (bits point.1, point.2)) = fun p => bits p.1 := rfl
    rw [this]; tauto
  refine ⟨⟨g, fun e m => (dom _).2 (.inl (known e m)), _, c.more _ fun y hy => (dom y).1 hy, ?_⟩, ?_⟩
  · show _ + 2 * most * (s.1.drafts ++ [(r.1.result.1, none)]).countP _ ≤ _
    simp only [List.length_append, List.length_map, List.countP_append, List.countP_singleton, Option.isNone_none, if_true, Nat.mul_add] at l2 ⊢
    omega
  · show (r.2.2 ++ (r.1.now ++ r.1.shut).map (·.1)).length ≤ _
    rw [List.length_append, List.length_map]; omega

theorem countP_set {β γ : Type} : ∀ (l : List (β × Option γ)) (n : ℕ) (a : β) (c : γ), l[n]? = some (a, none) →
    (l.set n (a, some c)).countP (·.2.isNone) + 1 = l.countP (·.2.isNone)
  | _ :: _, 0, _, _, h => by cases h; simp
  | x :: l, n + 1, a, c, h => by
    have := countP_set l n a c h
    simp only [List.set_cons_succ, List.countP_cons]; omega

theorem knows_loosePart (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) (h : Knows maker rowsOf good most t s) {n ask o}
    (ho : (looseSteps drafter programmed maker slotsOf slots).part s.2 s.1 n ask o ≠ 0) : ∃ y, o = some y ∧ Knows maker rowsOf good most t (y.2, s.2) := by
  simp only [looseSteps] at ho
  split at ho
  · exact ⟨_, pure_mass ho, h⟩
  · next later _ =>
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    refine ⟨_, rfl, ?_⟩
    unfold bitCheckI at hr
    split at hr
    · obtain rfl := pure_mass hr; exact h
    · obtain rfl := pure_mass hr; exact h
    · next draft found =>
      obtain ⟨salted, hs, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨g, known, k, c, d⟩ := h
      set points := (opened drafter slots draft salted.1 later).map (·.2) ++ salted.2
      have l3 : points.length ≤ 2 * most := by
        have := sizes.salts draft salted hs
        have := sizes.bitChecked draft.outcome
        simp only [points, opened, List.length_append, List.length_map, List.length_range]; omega
      have dom : ∀ y, layer (programAll s.1.table points) (tableOf s.2.2) y ≠ none ↔ layer s.1.table (tableOf s.2.2) y ≠ none ∨ y ∈ points.map fun p => bits p.1 := fun y => by
        rw [programAll_eq, layer_ne, layer_ne, add_ne, List.map_map]
        have : ((fun x : BitString × Digest => x.1) ∘ fun point : Bytes × Digest => (bits point.1, point.2)) = fun p => bits p.1 := rfl
        rw [this]; tauto
      refine ⟨g, fun e m => (dom _).2 (.inl (known e m)), _, c.more _ fun y hy => (dom y).1 hy, ?_⟩
      have := countP_set s.1.drafts n draft ((opened drafter slots draft salted.1 later).map (·.1)) found
      show _ + 2 * most * (s.1.drafts.set n _).countP _ ≤ _
      rw [← this, Nat.mul_add] at d
      rw [List.length_map]; omega

/-! ## 3. The steps of the marked world -/

theorem countP_bare (p : PubL Outcome Report) : p.bare.drafts.countP (·.2.isNone) = p.drafts.countP (·.2.isNone) := by
  simp only [PubL.bare, bareDrafts, List.countP_map]; rfl

theorem Knows.bare {p : PubL Outcome Report} {g} (h : Knows maker rowsOf good most t (p, g)) : Knows maker rowsOf good most t (p.bare, g) :=
  h.same rfl (countP_bare p)

theorem knows_start (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) {n : ℕ}
    (few : Sparse n table) {x} (h : (markedI drafter programmed maker table slotsOf slots).start (some x) ≠ 0) : Knows maker rowsOf good most (n + start) x.1.2.2 := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).start).support from h)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    exact (knows_afterStart rows sizes few ho).bare

theorem knows_query (h : Knows maker rowsOf good most t s) {x y} (step : (markedI drafter programmed maker table slotsOf slots).query s x y ≠ 0) :
    Knows maker rowsOf good most (t + 1) y.2 := by
  obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show y ∈ ((markedI drafter programmed maker table slotsOf slots).query s x).support from step)
  exact knows_answer h hr

theorem knows_batch (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most)
    (h : Knows maker rowsOf good most t s) {b} (fits : ok b) {x} (step : (markedI drafter programmed maker table slotsOf slots).batch s b (some x) ≠ 0) :
    Knows maker rowsOf good most (t + (pre + entries + 4 * most)) x.1.2 ∧ x.2.1.length ≤ pre + entries := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some x ∈ ((markedI drafter programmed maker table slotsOf slots).batch s b).support from step)
  cases o with
  | none => cases e
  | some r =>
    simp only [Option.bind_some] at e
    split_ifs at e
    obtain rfl := Option.some.inj e
    exact (knows_afterFile rows sizes h fits ho).imp_left (·.bare)

theorem knows_part (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) (h : Knows maker rowsOf good most t s) {n ask x}
    (step : (markedI drafter programmed maker table slotsOf slots).part s n ask x ≠ 0) : Knows maker rowsOf good most t x.2 := by
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 (show x ∈ ((markedI drafter programmed maker table slotsOf slots).part s n ask).support from step)
  obtain ⟨y, rfl, k⟩ := knows_loosePart sizes h ho
  exact k.bare

/-! ## 4. The last table of the loose world -/

/-- A count that a question raises by 1 and a batch by grow. -/
theorem traced_count {I : Interface} {W : World (OptionT PMF) I} {inv : ℕ → W.State → Prop} {ok : Batch I.Mode → Prop} {grow : ℕ}
    (mono : ∀ t u s, t ≤ u → inv t s → inv u s)
    (query : ∀ t s x y, inv t s → (W.query s x).run (some y) ≠ 0 → inv (t + 1) y.2)
    (batch : ∀ t s b y, inv t s → ok b → (W.batch s b).run (some y) ≠ 0 → inv (t + grow) y.2)
    (part : ∀ t s n ask y, inv t s → (W.part s n ask).run (some y) ≠ 0 → inv t y.2)
    {scheduler : ServiceView I → Option (Batch I.Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) :
    ∀ q parts seen n t view s z, adversary.Bounded q parts seen → inv t s → (traced W scheduler adversary n view s).run (some z) ≠ 0 → inv (t + q + n * grow) z.2 := by
  have stop {t u view s z} (le : t ≤ u) (h : inv t s) (e : (pure (view, s) : OptionT PMF (ServiceView I × W.State)).run (some z) ≠ 0) : inv u z.2 := by
    obtain rfl := Option.some.inj (pure_mass e); exact mono _ _ _ le h
  induction adversary with
  | stop => exact fun _ _ _ _ _ _ _ _ _ h e => stop (by omega) h e
  | query x next ih =>
    intro q parts seen n t view s z bd h e
    simp only [traced, Twin.run_bind] at e
    obtain ⟨y, a, e⟩ := obind_support e
    exact mono _ _ _ (by have := bd.1; omega) (ih _ _ _ _ n _ _ _ z (bd.2 y.1) (query _ _ _ _ h a) e)
  | sample bound next ih =>
    intro q parts seen n t view s z bd h e
    simp only [traced, Twin.run_bind] at e
    obtain ⟨y, -, e⟩ := obind_support e
    exact ih _ _ _ _ n _ _ _ z (bd y) h e
  | askPart i a next ih =>
    intro q parts seen n t view s z bd h e
    simp only [traced, Twin.run_bind] at e
    obtain ⟨y, m, e⟩ := obind_support e
    exact ih _ _ _ _ n _ _ _ z (bd.2.2 y.1) (part _ _ _ _ _ h m) e
  | nextBatch next ih =>
    intro q parts seen n t view s z bd h e
    cases n with
    | zero => exact stop (by omega) h e
    | succ n =>
      simp only [traced] at e
      cases chosen : scheduler view with
      | none => rw [chosen] at e; exact stop (by omega) h e
      | some b =>
        rw [chosen] at e
        simp only [Option.elim, Twin.run_bind] at e
        obtain ⟨y, m, e⟩ := obind_support e
        exact mono _ _ _ (by rw [Nat.succ_mul]; omega) (ih _ _ _ _ n _ _ _ z (bd y.1) (batch _ _ _ _ h (fits view b chosen) m) e)

theorem some_of_map {X Y : Type} {p : PMF (Option X)} {f : X → Y} {y : Y} (h : p.map (Option.map f) (some y) ≠ 0) : ∃ x, p (some x) ≠ 0 ∧ f x = y := by
  obtain ⟨o, ho, e⟩ := (PMF.mem_support_map_iff ..).1 (show some y ∈ (p.map (Option.map f)).support from h)
  obtain ⟨x, rfl, e'⟩ := Option.map_eq_some_iff.1 e.symm.symm
  exact ⟨x, ho, e'⟩

/-- **start_hits' count.** -/
theorem loose_count (rows : RowsOf drafter programmed maker rowsOf) (sizes : FileSizes drafter maker table slotsOf slots good ok start pre entries most) {n₀ : ℕ}
    (few : Sparse n₀ table) {scheduler : ServiceView (proofsOnly Mode Published Report) → Option (Batch Mode)} (fits : ∀ view, ∀ b ∈ scheduler view, ok b)
    {adversary : Commitment → Published → Adversary (proofsOnly Mode Published Report)} {q parts n : ℕ} (bounded : ∀ c p, (adversary c p).Bounded q parts 0) :
    ∀ y, looseStart programmed maker table (some y) ≠ 0 → ∀ z, (traced (looseI drafter programmed maker table slotsOf slots) scheduler (adversary y.1 y.2.1) n
      { commitment := y.1, published := y.2.1 } y.2.2).run (some z) ≠ 0 → Sparse (n₀ + start + q + n * (pre + entries + 4 * most)) z.2.1.table := by
  intro y hy z hz
  rw [loose_start] at hy
  obtain ⟨r, hr, rfl⟩ := some_of_map hy
  have k := traced_count (W := looseI drafter programmed maker table slotsOf slots) (inv := Knows maker rowsOf good most) (ok := ok) (grow := pre + entries + 4 * most)
    (fun _ _ _ le h => h.mono le) (fun t s x y h e => ?_) (fun t s b y h fit e => ?_) (fun t s n ask y h e => ?_) fits _ q parts 0 n _ _ _ z (bounded _ _)
    (knows_afterStart rows sizes few hr) hz
  · exact (k.few.more [] fun x hx => .inl (layer_ne.2 (.inl hx))).mono (by simp)
  · obtain ⟨w, m, rfl⟩ := some_of_map (f := fun z : Digest × PubL Outcome Report => (z.1, z.2, s.2)) e
    obtain ⟨a, ha, e⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain rfl := Option.some.inj e
    exact (knows_answer h ha).same rfl rfl
  · obtain ⟨w, m, rfl⟩ := some_of_map (f := fun z : Shown (proofsOnly Mode Published Report) × PubL Outcome Report => (z.1, z.2, s.2)) e
    rw [loose_batch] at m
    obtain ⟨r, hr, rfl⟩ := some_of_map m
    exact (knows_afterFile rows sizes h fit hr).1
  · obtain ⟨w, m, rfl⟩ := some_of_map (f := fun z : Option (proofsOnly Mode Published Report).Part × PubL Outcome Report => (z.1, z.2, s.2)) e
    obtain ⟨y, e, k⟩ := knows_loosePart sizes h m
    cases e; exact k

end FlashProve.Compiler.Twin2
