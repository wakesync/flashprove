-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartHits.lean: how often a question meets a hidden input of the start. After the start the public table is drawn by a kernel of what the start shows and of the one-time proofs with
anchors and copies in full; so a hit costs the number of public entries times the chance of one guess.
-/
import Hide.Twin2.LooseI

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference FlashProve.Compiler.Twin

variable {α β : Type}

/-! ## 1. Tools -/

/-- WorldUnder.traced, without the start. -/
theorem traced_under {I : Interface} {below : World (OptionT PMF) I} {above : World PMF I} {φ : below.State → above.State} {inv : below.State → Prop} {ok : Batch I.Mode → Prop}
    (draw : ∀ bound, Under (below.draw bound).run (above.draw bound))
    (query : ∀ s, inv s → ∀ input, Under ((below.query s input).run.map (Option.map fun x => (x.1, φ x.2))) (above.query (φ s) input) ∧ ∀ x, (below.query s input).run (some x) ≠ 0 → inv x.2)
    (batch : ∀ s, inv s → ∀ b, ok b → Under ((below.batch s b).run.map (Option.map fun x => (x.1, φ x.2))) (above.batch (φ s) b) ∧ ∀ x, (below.batch s b).run (some x) ≠ 0 → inv x.2)
    (part : ∀ s, inv s → ∀ n ask, Under ((below.part s n ask).run.map (Option.map fun x => (x.1, φ x.2))) (above.part (φ s) n ask) ∧ ∀ x, (below.part s n ask).run (some x) ≠ 0 → inv x.2)
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary : Adversary I) (n view s) (hs : inv s) :
    Under ((traced below scheduler adversary n view s).run.map (Option.map fun x => (x.1, φ x.2))) (traced above scheduler adversary n view (φ s)) ∧
      ∀ x, (traced below scheduler adversary n view s).run (some x) ≠ 0 → inv x.2 := by
  have stop (view : ServiceView I) (s : below.State) (hs : inv s) : Under ((pure (view, s) : OptionT PMF _).run.map (Option.map fun x => (x.1, φ x.2))) (pure (view, φ s)) ∧
      ∀ x, (pure (view, s) : OptionT PMF _).run (some x) ≠ 0 → inv x.2 :=
    ⟨(PMF.pure_map (Option.map fun x : ServiceView I × below.State => (x.1, φ x.2)) (some (view, s))).symm ▸ Under.pure _, fun x ne => Option.some.inj (pure_mass ne) ▸ hs⟩
  induction adversary generalizing n view s with
  | stop => exact stop view s hs
  | query x next ih =>
    simp only [traced, Twin.run_bind, obind_map]
    exact ⟨Under.via (query s hs x).1 fun y hy => (ih y.1 n _ y.2 ((query s hs x).2 y hy)).1, fun z ne => let ⟨y, hy, ne⟩ := obind_support ne; (ih y.1 n _ y.2 ((query s hs x).2 y hy)).2 z ne⟩
  | sample b next ih =>
    simp only [traced, Twin.run_bind, obind_map]
    exact ⟨Under.bind (draw b) fun y _ => (ih y n _ s hs).1, fun z ne => let ⟨y, _, ne⟩ := obind_support ne; (ih y n _ s hs).2 z ne⟩
  | askPart i a next ih =>
    simp only [traced, Twin.run_bind, obind_map]
    exact ⟨Under.via (part s hs i a).1 fun y hy => (ih y.1 n _ y.2 ((part s hs i a).2 y hy)).1, fun z ne => let ⟨y, hy, ne⟩ := obind_support ne; (ih y.1 n _ y.2 ((part s hs i a).2 y hy)).2 z ne⟩
  | nextBatch next ih =>
    cases n with
    | zero => exact stop view s hs
    | succ n =>
      simp only [traced]
      cases chosen : scheduler view with
      | none => exact stop view s hs
      | some b =>
        have step := batch s hs b (fits view b chosen)
        simp only [Option.elim, Twin.run_bind, obind_map]
        exact ⟨Under.via step.1 fun y hy => (ih y.1 n _ y.2 (step.2 y hy)).1, fun z ne => let ⟨y, hy, ne⟩ := obind_support ne; (ih y.1 n _ y.2 (step.2 y hy)).2 z ne⟩

/-- A short list drawn by a kernel of w meets the hidden set no more often than so many guesses from w. -/
theorem kernel_guess {Y W Z X : Type} [Inhabited X] (m : Y → ℝ≥0∞) (w : Y → W) (hidden : Y → Set X) (K : W → PMF Z) (list : Z → List X) {N : ℕ} (few : ∀ z, (list z).length ≤ N) {ε : ℝ≥0∞}
    (guess : ∀ g : W → X, ∑' y, m y * (if g (w y) ∈ hidden y then 1 else 0) ≤ ε) :
    ∑' y, m y * avg (K (w y)) (fun z => if ∃ x ∈ list z, x ∈ hidden y then 1 else 0) ≤ N * ε := by
  let f (a : W) (x : X) : ℝ≥0∞ := ∑' y, if w y = a then m y * (if x ∈ hidden y then 1 else 0) else 0
  have fibre (F : W → Y → ℝ≥0∞) : ∑' y, F (w y) y = ∑' a, ∑' y, if w y = a then F a y else 0 := by
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun y => by rw [tsum_eq_single (w y) fun a ne => if_neg ne.symm, if_pos rfl]
  have best : ∑' a, ⨆ x, f a x ≤ ε := tsum_iSup_le fun g => (fibre fun a y => m y * if g a ∈ hidden y then 1 else 0).symm.trans_le (guess g)
  have one (i : ℕ) : ∑' y, m y * avg (K (w y)) (fun z => if (list z).getD i default ∈ hidden y then 1 else 0) ≤ ε := by
    refine (fibre fun a y => m y * avg (K a) fun z => if (list z).getD i default ∈ hidden y then 1 else 0).trans_le (le_trans (ENNReal.tsum_le_tsum fun a => ?_) best)
    refine le_trans (le_of_eq ?_) (avg_le (K a) fun z _ => le_iSup (f a) ((list z).getD i default))
    simp only [avg, f, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    split_ifs
    · exact tsum_congr fun z => mul_left_comm ..
    · simp
  calc _ ≤ ∑' y, ∑ i ∈ Finset.range N, m y * avg (K (w y)) (fun z => if (list z).getD i default ∈ hidden y then 1 else 0) := ENNReal.tsum_le_tsum fun y => ?_
    _ ≤ ∑ _i ∈ Finset.range N, ε := by rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]; exact Finset.sum_le_sum fun i _ => one i
    _ = _ := by simp
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  simp only [avg]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_right ?_ _
  split_ifs with hit
  · obtain ⟨x, mem, inside⟩ := hit
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem mem
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (lt.trans_le (few z))))
    rw [List.getD_eq_getElem _ _ lt, if_pos inside]
  · exact zero_le

theorem runL_table : ∀ (program : DeterministicOracleAlgorithm α) (t : Table), (runL program t).map (fun z => (z.1, z.2.1)) = onTable program t
  | .done _, _ => PMF.pure_map _ _
  | .query x next, t => by
    rw [runL, PMF.map_bind, onTable_query]
    exact congrArg _ (funext fun r => (PMF.map_comp _ _ _).trans (runL_table (next r.1) r.2))

theorem runL_asked : ∀ (program : DeterministicOracleAlgorithm α) (t : Table), ∀ z ∈ (runL program t).support, Within t z.2.1 ∧ ∀ x ∈ z.2.2, z.2.1 x ≠ none
  | .done _, t, z, mem => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 mem; exact ⟨Within.refl t, nofun⟩
  | .query x next, t, z, mem => by
    obtain ⟨r, hr, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
    obtain ⟨a, b⟩ := runL_asked (next r.1) r.2 y hy
    refine ⟨(answer_support hr).1.trans a, fun x' m => (List.mem_append.1 m).elim (fun here => ?_) (b x')⟩
    obtain rfl : x' = x := by split_ifs at here <;> simp_all
    rw [a _ _ (answer_support hr).2]; nofun

theorem fileB_public (t : Table) (law : FileLaw α) : (fileB t law).map (Option.map fun r => (r.1.result, add r.2.1 (r.1.now ++ r.1.again))) = fileP t law := by
  rw [fileB, fileO, obind_mapO, obind_map, fileP]
  refine congrArg (obind law) (funext fun program => ?_)
  rw [← runL_table, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun r => by dsimp only [Function.comp]; split_ifs <;> rfl)

theorem fileB_asked {t : Table} {law : FileLaw α} {r} (ne : fileB t law (some r) ≠ 0) : Within t r.2.1 ∧ ∀ x ∈ r.2.2, r.2.1 x ≠ none := by
  rw [fileB, fileO, obind_mapO] at ne
  obtain ⟨program, -, ne⟩ := obind_support ne
  obtain ⟨z, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
  split_ifs at e
  exact Option.some.inj e ▸ runL_asked program t z mem

theorem Within.ne {t u : Table} (le : Within t u) {x} (h : t x ≠ none) : u x ≠ none := by
  obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 h
  rw [le x d e]; nofun

/-- At most N inputs have an answer. -/
def Sparse (N : ℕ) (t : Table) : Prop := ∃ l : List BitString, l.length ≤ N ∧ ∀ x, t x ≠ none → x ∈ l

/-! ## 2. The world after the start, at the one-time proofs in full -/

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report Outcome : Type} {Tape : T.Mode → Type} {verdictOf : Report → Option Verdict}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report}
  {leak admits bounds} (hides : honest.Hides leak admits bounds) (string : List Bytes) (told : Batch T.Mode → PMF (BatchLeak Report))

@[reducible] def after (F : Frame honest) (s : F.State) (o : Object honest) : World PMF (Files (T := T) (Report := Report)) where
  State := F.State
  start := PMF.pure (default, [], s)
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query := F.query
  batch s b := (F.lawAt b.mode).bind fun own => (online hides string told o b (F.tosses _ own)).bind (F.batch s b own)
  part := F.part

variable {string} {R : Render honest Outcome} (drafter : Drafter T.Mode (List ProofFiles) Outcome Verdict Report verdictOf) (programmed : BitString → Prop) {slotsOf : T.Mode → ℕ} (slots : ℕ)
  {secrets : Secrets} {seen} {M : MakerI T.Mode (List ProofFiles) Outcome Report} {table : Table} {ok : Batch T.Mode → Prop} (h : MakerViews R string secrets seen slotsOf M table ok)

/-- The one-time proofs of what is kept. -/
def MakerViews.object (k : M.Kept) : Object honest := honest.offline honest.first secrets string (R.coins (h.origin k).1) (h.origin k).2

def MakerViews.pubState (s : PubL Outcome Report × M.Kept × Entries) : DraftedState R.Kept Outcome Report := ((s.1.table, h.pub s.2.1, s.1.drafts.map fun d => (trim 0 d.1, d.2)), s.1.reports)

theorem loose_after (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft) {g : M.Kept × Entries} (good : h.good g.1)
    (under : ∀ b, ok b → ∀ tosses, Under (seen (R.coins (h.origin g.1).1) (h.origin g.1).2 b tosses) (online hides string told (h.object g.1) b tosses))
    (s₀) {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary n view) (p : PubL Outcome Report) :
    Under ((traced (looseI drafter programmed M table slotsOf slots) scheduler adversary n view (p, g)).run.map (Option.map fun x => (x.1, h.pubState x.2)))
      (traced (after hides string told (R.frame drafter slotsOf slots) s₀ (h.object g.1)) scheduler adversary n view (h.pubState (p, g))) ∧
    ∀ x, (traced (looseI drafter programmed M table slotsOf slots) scheduler adversary n view (p, g)).run (some x) ≠ 0 → x.2.2 = g := by
  have keeps {Z : Type} {q : PMF (Option (Z × PubL Outcome Report))} {x} (ne : (q.map (Option.map fun z => (z.1, z.2, g))) (some x) ≠ 0) : x.2.2 = g := by
    obtain ⟨_, -, rfl⟩ := map_support ne
    rfl
  refine traced_under (below := looseI drafter programmed M table slotsOf slots) (above := after hides string told (R.frame drafter slotsOf slots) s₀ (h.object g.1))
    (φ := h.pubState) (inv := fun s => s.2 = g) (fun _ => Under.of_map _) ?_ ?_ ?_ fits adversary n view (p, g) rfl
  · rintro ⟨p, g'⟩ e x
    obtain rfl : g = g' := e.symm
    refine ⟨?_, fun _ => keeps⟩
    show Under (PMF.map _ (PMF.map _ (PMF.map _ _))) (PMF.map _ _)
    rw [PMF.map_comp, PMF.map_comp]
    have := Under.of_map ((p.table.answer x).map fun answered => (answered.1, ((answered.2, h.pub g.1, p.drafts.map fun d => (trim 0 d.1, d.2)), p.reports)))
    rwa [PMF.map_comp] at this
  · rintro ⟨p, g'⟩ e b okb
    obtain rfl : g = g' := e.symm
    refine ⟨?_, fun _ => keeps⟩
    have first := h.draft g.1 good b okb p.table
    rw [← fileB_public, PMF.map_comp] at first
    have second : UnderA ((fileB p.table (M.draft g.1 b)).map (Option.map fun r => ((trim (slotsOf b.mode) r.1.result.1, r.1.result.2), add r.2.1 (r.1.now ++ r.1.again)))) _ := fun a =>
      le_trans (le_of_eq (congrFun (congrArg DFunLike.coe (congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl))) _)) (first a)
    show Under (PMF.map _ (PMF.map _ ((looseSteps drafter programmed M slotsOf slots).batch g p b))) _
    rw [loose_batch, PMF.map_comp (Option.map _)]
    erw [Option.map_comp_map]
    refine UnderA.under (lift_stepA second _ _ (tailP drafter slotsOf (h.pubState (p, g)) b) fun r _ => ?_) ?_
    · simp only [tailP_trim]
      simp only [tailP, tail, MakerViews.pubState, afterFile, Function.comp, List.map_append]
      rfl
    · rw [PMF.map_bind]
      refine Under.bind_left _ fun own _ => ?_
      rw [obind_map]
      refine (under b okb _).bind fun v _ => ?_
      exact under_maps _ _ _ _ fun _ => rfl
  · rintro ⟨p, g'⟩ e n ask
    obtain rfl : g = g' := e.symm
    refine ⟨?_, fun _ => keeps⟩
    show Under (PMF.map _ (PMF.map _ (match p.reports[n]? with | none => _ | some later => _))) ((p.reports[n]?).elim _ _)
    cases p.reports[n]? with
    | none => rw [PMF.pure_map, PMF.pure_map]; exact Under.pure _
    | some later =>
      rw [PMF.map_comp, PMF.map_comp]
      dsimp only [Option.elim]
      unfold bitCheckI bitCheckP
      simp only [MakerViews.pubState, PubL.full, List.getElem?_map]
      rcases p.drafts[n]? with _ | ⟨draft, _ | files⟩
      · rw [PMF.pure_map]; exact Under.pure _
      · simp only [Option.map_some, salts, PMF.map_comp]
        refine fun a => le_trans (le_of_eq ?_) (Under.of_map _ a)
        rw [PMF.map_comp]
        refine congrFun (congrArg DFunLike.coe (congrArg (PMF.map · _) (funext fun salted => ?_))) _
        exact congrArg (fun l => some (_, (_, h.pub g.1, l), p.reports)) List.map_set
      · rw [PMF.pure_map]; exact Under.pure _

variable (cls : M.Kept → BitString → Prop)

omit h in
/-- The hidden inputs of the start that the class admits. -/
def firstSet (g : M.Kept × Entries) : Set BitString := {x | x ∈ inputs g.2 ∧ cls g.1 x}

omit h in
theorem first_marks : Marks (firstTest drafter programmed M table slotsOf slots cls) fun s => ∃ x, s.1.table x ≠ none ∧ x ∈ inputs s.2.2 ∧ cls s.2.1 x where
  query s x y mass fired := by
    obtain ⟨z, ne, rfl⟩ := map_support mass
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
    obtain rfl := Option.some.inj e
    rcases fired with ⟨x', asked, hit⟩ | ⟨x', old, hit⟩
    · obtain rfl : x' = x := by dsimp only at asked; split_ifs at asked <;> simp_all
      exact ⟨x', by dsimp only; rw [(answer_support hr).2]; nofun, hit⟩
    · exact ⟨x', (answer_support hr).1.ne old, hit⟩
  batch s b y mass fired := by
    obtain ⟨z, ne, rfl⟩ := map_support mass
    rw [loose_batch] at ne
    obtain ⟨r, ne', rfl⟩ := map_support ne
    have grows := (within_add (r.1.now ++ r.1.again) r.2.1).trans (within_programAll
      (batchPoints drafter (slotsOf b.mode) b.mode b.corrupted (r.1.result.2.1.1, inside (slotsOf b.mode) r.1.result.2.1.2) r.1.result.1) _)
    rcases fired with ⟨x', asked, hit⟩ | ⟨x', old, hit⟩
    · exact ⟨x', Within.ne grows ((fileB_asked ne').2 x' asked), hit⟩
    · exact ⟨x', Within.ne grows ((fileB_asked ne').1.ne old), hit⟩
  part s n a y mass fired := by
    obtain ⟨z, ne, rfl⟩ := map_support mass
    obtain ⟨x', old, hit⟩ := fired.resolve_left id
    refine ⟨x', ?_, hit⟩
    change (match s.1.reports[n]? with | none => _ | some later => _ : PMF _) (some z) ≠ 0 at ne
    split at ne
    · obtain rfl := Option.some.inj (pure_mass ne); exact old
    · obtain ⟨r, mem, e⟩ := (PMF.mem_support_map_iff _ _ _).1 ne
      obtain rfl := Option.some.inj e
      unfold bitCheckI at mem
      split at mem
      · obtain rfl := pure_mass mem; exact old
      · obtain rfl := pure_mass mem; exact old
      · obtain ⟨salted, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 mem
        exact Within.ne (within_programAll _ _) old

/-- **Hits on the start's hidden inputs.** -/
theorem start_hits (salts : ∀ draft, drafter.salts (trim 0 draft) = drafter.salts draft)
    (under : ∀ k, h.good k → ∀ b, ok b → ∀ tosses, Under (seen (R.coins (h.origin k).1) (h.origin k).2 b tosses) (online hides string told (h.object k) b tosses))
    {scheduler} (fits : ∀ view, ∀ b ∈ scheduler view, ok b) (adversary n) {N : ℕ} {ε : ℝ≥0∞}
    (count : ∀ y, looseStart programmed M table (some y) ≠ 0 → ∀ z, (traced (looseI drafter programmed M table slotsOf slots) scheduler (adversary y.1 y.2.1) n
      { commitment := y.1, published := y.2.1 } y.2.2).run (some z) ≠ 0 → Sparse N z.2.1.table)
    (guess : ∀ g : Commitment × List ProofFiles × R.Kept × Table × Object honest → BitString, ∑' y, looseStart programmed M table (some y) *
      (if g (y.1, y.2.1, h.pub y.2.2.2.1, y.2.2.1.table, h.object y.2.2.2.1) ∈ firstSet cls y.2.2.2 then 1 else 0) ≤ ε) :
    ((World.tested _ (firstTest drafter programmed M table slotsOf slots cls)).experiment scheduler adversary n).run none ≤
      ((looseI drafter programmed M table slotsOf slots).experiment scheduler adversary n).run none + N * ε := by
  let list (z : ServiceView (Files (T := T) (Report := Report)) × DraftedState R.Kept Outcome Report) : List BitString := if few : Sparse N z.2.1.1 then few.choose else []
  have total := kernel_guess (fun y => looseStart programmed M table (some y)) (fun y => (y.1, y.2.1, h.pub y.2.2.2.1, y.2.2.1.table, h.object y.2.2.2.1)) (fun y => firstSet cls y.2.2.2)
    (fun w : Commitment × List ProofFiles × R.Kept × Table × Object honest => traced (after hides string told (R.frame drafter slotsOf slots) ((w.2.2.2.1, w.2.2.1, []), []) w.2.2.2.2)
      scheduler (adversary w.1 w.2.1) n { commitment := w.1, published := w.2.1 } ((w.2.2.2.1, w.2.2.1, []), [])) list
    (fun z => by simp only [list]; split_ifs with few; exacts [few.choose_spec.1, Nat.zero_le _]) guess
  rw [World.experiment, World.experiment, Twin.run_bind, Twin.run_bind]
  refine (failing_none _ _ _).trans_le (le_trans ?_ (add_le_add (lost_obind _ _).ge total))
  rw [add_assoc]
  refine add_le_add_right (le_trans (ENNReal.tsum_le_tsum fun y => ?_) ENNReal.tsum_add.le) _
  by_cases zero : looseStart programmed M table (some y) = 0
  · exact (mul_eq_zero_of_left zero _).trans_le zero_le
  refine le_trans (mul_le_mul_right ?_ _) (mul_add _ _ _).le
  refine ((if_neg id).trans_le (((first_marks drafter programmed slots cls).steps _ n _ _).1.trans (add_le_add_right ?_ _)))
  have fresh : y.2.2.1.drafts = [] ∧ y.2.2.1.reports = [] ∧ h.good y.2.2.2.1 := by
    rw [loose_start] at zero
    obtain ⟨r, ne, rfl⟩ := map_support zero
    refine ⟨rfl, rfl, h.started (r.1.result, add r.2.1 (r.1.now ++ r.1.again)) ?_⟩
    rw [← fileB_public]
    exact map_mass _ ne
  obtain ⟨below, same⟩ := loose_after hides told drafter programmed slots h salts fresh.2.2 (under _ fresh.2.2) ((y.2.2.1.table, h.pub y.2.2.2.1, []), []) fits (adversary y.1 y.2.1) n
    { commitment := y.1, published := y.2.1 } y.2.2.1
  rw [show h.pubState (y.2.2.1, y.2.2.2) = ((y.2.2.1.table, h.pub y.2.2.2.1, []), []) by rw [MakerViews.pubState, fresh.1, fresh.2.1]; rfl] at below
  refine le_trans ?_ (ENNReal.tsum_le_tsum fun z => mul_le_mul_left (below z) _)
  rw [tsum_map_some]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases none : (traced (looseI drafter programmed M table slotsOf slots) scheduler (adversary y.1 y.2.1) n { commitment := y.1, published := y.2.1 } y.2.2).run (some z) = 0
  · exact (mul_eq_zero_of_left none _).trans_le zero_le
  refine mul_le_mul_right ?_ _
  split_ifs with marked listed
  · exact le_rfl
  · obtain ⟨x, known, hit⟩ := marked
    have few := count y zero z none
    refine (listed ⟨x, ?_, same z none ▸ hit⟩).elim
    simp only [list, MakerViews.pubState, dif_pos few]
    exact few.choose_spec.2 x known
  · exact zero_le
  · exact le_rfl

end FlashProve.Compiler.Twin2
