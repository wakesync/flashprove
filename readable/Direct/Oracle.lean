-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Oracle: outside points, row weights, positions and the test. -/
import Direct.Oracles
import KL.Rules2
import KL.KindTop
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {s : State} {x : Oracle.V} {blocks : List Block.V} {folds : ℕ} {code : Readable.Code}
local notation "c" => cardCount
local notation "pt" => Setting.ground.pt
theorem _root_.Readable.Code.tested_le (code : Readable.Code) : code.tested ≤ code.decoded.e := by
  simp only [Code.tested, Code.decoded]; split <;> omega
theorem _root_.Readable.Code.tested_two (two : code.points = 2) : code.tested = code.decoded.e := by simp [Code.tested, Code.decoded, two]
theorem _root_.Readable.Code.fits_iff (h : code.fits) : (code.decoded.johnson ∧ code.padStart ≤ code.randomness ∧ 2 ≤ code.points) ∧
    ∀ rows, 2 < code.points → lapsFit code.decoded [code.lap rows] := by
  obtain ⟨a, b, d⟩ := of_decide_eq_true h
  refine ⟨⟨?_, a, b⟩, fun _ m => by rwa [if_neg m.ne'] at d⟩
  split at d; exacts [d, (of_decide_eq_true d).1]
theorem positions_small (h : code.decoded.johnson) : 0 < code.n ∧ code.n ≤ 2 ^ 35 := by
  have := CodesKit.exact_iff.1 (CodesKit.johnson_iff.1 h).1
  exact ⟨this.1.trans_le (le_of_add_le_left this.2.1), this.2.2⟩

/-! ## Commitments -/
theorem wp_commitWord {name rows uniform} : wp (commitWord.V name code rows uniform) s fun q s' => (∃ u o, s' = s.at u o) ∧
    ∀ answers : LeafV, answers.shape = [code.points, rows] → Oracle.V.Fine ⟨code, rows, q.1, answers, q.2⟩ := by
  refine wp_bind (wp_require fun fits => wp_bind (wp_commit fun y shape word _ _ _ => wp_bind (wp_toss (wp_bind ?_))))
  obtain ⟨ok, laps⟩ := Code.fits_iff fits
  let f := y.word; let z (r : ℕ → ℕ) := (if code.points > 2 then Made.many 3 code.points else .far 3).val Setting.ground.gen r
  refine wp_strings (fun r => outsideF pt f (z r) rows code.decoded ∧
    (2 < code.points → lapsF pt (z r) code.points code.decoded [] [(code.lap rows, f)])) (fun few => luck_both ?_ ?_) fun r e => ?_
  · refine le_trans (Pr_mono fun raw => mt fun a => ?_) (far_outside Setting.ground.gen Setting.ground.distinct ok.1 0 (g := 3)
      (by simpa [Made.fits] using ok.2.2) (by simpa using few) f rows)
    refine (two_congr (fun j m => ?_) f f rows).1.2 a
    unfold z; split; swap; · rfl
    exact (two_val (m := .many 3 code.points) (count := code.points) _ (by simpa [Made.fits] using ok.2.2)).2 _ j m
  · by_cases m : 2 < code.points; swap; · simpa [m] using (luck_sure (q := _))
    rw [if_neg m.ne']
    refine le_trans (Pr_mono fun raw => mt fun a _ => a) (folds_start Setting.ground.distinct (l := 0) (g := 3) (z := fun raw => z (raw 0))
      (by simp) (by norm_num) (by simpa using few) (fun raw j h => ?_) [(code.lap rows, f)] (laps rows m))
    simp [z, m, Made.val, Made.shape, h]
  · refine wp_bind (wp_made fun p _ is _ _ => wp_pure ⟨⟨_, _, rfl⟩, fun a h => ⟨⟨shape, word, h⟩, ok, fun _ => ?_, fun _ => ?_⟩⟩)
    all_goals simp only [Oracle.V.rowsWord, is]
    exacts [e.1, e.2]
theorem wp_commitOracle (fine : s.Fine) {name rows} :
    wp (commitOracle.V name code rows) s fun x s' => Gains s s' 0 ∧ x.Fine ∧ x.code = code ∧ x.rows = rows :=
  wp_then wp_commitWord fun _ _ ⟨⟨_, _, e⟩, h⟩ => wp_bind (wp_send fun y a _ => wp_pure ⟨e ▸ (Gains.refl fine).to_at .., h y a, rfl, rfl⟩)
theorem wp_chooseCode [Judge] (fine : s.Fine) {arrays} : wp (chooseCode.V arrays) s fun q s' => Gains s s' 0 ∧ 2 ≤ q.2 ∧
    (2 < q.1.points ↔ Setting.parameters.folds = 1) ∧ q.1.length = c * (arrays.map fun a => ceilDiv a.1 q.2 * a.2).sum ∧ c ∣ q.1.randomness := by
  refine wp_bind (wp_choice fun l => ?_)
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨z, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> try exact wp_fail
  refine wp_bind (wp_pure (wp_bind (wp_require fun h => wp_pure ⟨.refl fine, ?_, ?_, rfl, Dvd.intro _ rfl⟩)))
  all_goals obtain ⟨-, -, a, -, b⟩ := of_decide_eq_true h
  · exact a
  · split at b <;> simp at b <;> simp [*]; omega

/-! ## Positions -/
/-- If each oracle i has the property y i at its positions, each has it nearly everywhere. -/
def SpreadOver (all : List Oracle.V) (y : ℕ → ℕ → Prop) (place : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < all.length, ∀ q < all[i]!.code.t, y i (place i q)) →
    ∀ i < all.length, ∃ B : Finset ℕ, #B ≤ all[i]!.code.tested ∧ ∀ p < all[i]!.code.n, p ∉ B → y i p
theorem luck_spots {counts l n t e} (fit : t ≤ List.getD counts l 0) (few : List.getD counts l 0 ≤ 2 ^ 60) (size : 0 < n ∧ n ≤ 2 ^ 35) (y : ℕ → Prop)
    (far : ¬ ∃ B : Finset ℕ, #B ≤ e ∧ ∀ p < n, p ∉ B → y p) : Pr counts (fun raw => ∀ q < t, y (raw l q % n)) ≤ up (errSpots n e t) := by
  rcases t.eq_zero_or_pos with rfl | pos
  · exact Run.Pr_one (by simp [errSpots, slack])
  rw [Pr_label l fun r => ∀ q < t, y (r q % n)]
  refine le_trans (Pr_mono fun raw h => ⟨fun q m l _ => ?_, fun ⟨B, a, b⟩ => far ⟨B, a, fun p u v => ?_⟩⟩)
    (spots_catch Setting.ground.gen 0 n t e (decide_eq_true ⟨pos, size.1, fit, size.2.trans (by norm_num)⟩) (by simpa using few)
      (fun l => if y (l.headD 0) then (0 : F) else 1) 0 [])
  · exact sum_congr rfl fun i _ => by by_cases a : i = raw 0 q % n <;> simp [spots_val _ size.1 m, h q m, a]
  · simpa using b p u v [] .nil
def Marks (x : Oracle.V) (M : LeafV) (place : ℕ → ℕ) : Prop := M.shape = [x.code.t, x.code.n] ∧
  ∀ q < x.code.t, place q < x.code.n ∧ ∀ i, M [q, i] = if i = place q then 1 else 0
/-- The steps before and after the runs of strings. -/
theorem wp_positionsOf_of [Judge] {all : List Oracle.V} (h : ∀ x ∈ all, x.code.decoded.johnson) (E : (ℕ → ℕ → ℕ) → Prop)
    (runs : ∀ s : State, wp (((all.map (·.code.t)).zip ((all.map (·.code.positionsRisk)).foldr max 0 :: .replicate all.length 0)).mapM
      fun q => V.strings q.1 q.2) s fun ks s' => s' = s ∧ ks.length = all.length ∧ (∀ i < all.length, 0 < all[i]!.code.t) ∧
        E fun i q => ks[i]!.raw q % all[i]!.code.n) :
    wp (positionsOf.V all) s fun Ms s' =>
    (∃ u o, s' = s.at u o) ∧ Ms.length = all.length ∧ ∃ place, (∀ i < all.length, Marks all[i]! Ms[i]! (place i)) ∧ E place := by
  unfold positionsOf.V
  simp only [List.map_map, List.length_map]
  refine wp_then (wp_for (fun _ s' => ∃ u o, s' = s.at u o) ⟨_, _, rfl⟩ ?_) fun _ s' same => wp_then (runs s') ?_
  · rintro _ _ _ _ _ ⟨_, _, rfl⟩
    exact wp_bind (wp_bind (wp_pure (wp_bind (wp_require fun _ => wp_work fun _ _ => wp_pure ⟨rfl, _, _, rfl⟩))))
  rintro ks _ ⟨rfl, len, pos, e⟩
  refine wp_mono (wp_mapM_each (· = _) (fun (q : Readable.Code × CoinV) (M : LeafV) => M.shape = [q.1.t - 1 + 1, q.1.n - 1 + 1] ∧
    M.entry = (Made.spots q.1.n q.1.t).val Setting.ground.gen q.2.raw) rfl fun _ _ _ e => wp_made fun _ a b _ _ => ⟨⟨a, b⟩, e⟩) ?_
  rintro Ms _ ⟨each, rfl⟩
  have l : Ms.length = all.length := by simpa [len] using each.length_eq.symm
  refine ⟨same, l, _, fun i m => ?_, e⟩
  obtain ⟨a, b⟩ := List.forall₂_iff_get.1 each |>.2 i (by simpa [len] using m) (l ▸ m)
  have size := (positions_small (h _ (List.getElem_mem m))).1; have := pos i m
  simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map, getElem!_pos all i m, getElem!_pos Ms i (l ▸ m), getElem!_pos ks i (len ▸ m)] at *
  exact ⟨by rw [a]; congr <;> omega, fun q u => ⟨Nat.mod_lt _ size, fun j => by rw [b, spots_val _ size u]⟩⟩
theorem wp_runs_all [Judge] {runs : List (ℕ × ℚ≥0)} : wp (runs.mapM fun q => V.strings q.1 q.2) s fun ks s' =>
    List.Forall₂ (fun q _ => 0 < q.1) runs ks ∧ s' = s := wp_mapM_each (· = s) _ rfl fun _ _ _ e => wp_strings_all fun _ a => ⟨a, e⟩
theorem wp_positionsOf_all [Judge] {all : List Oracle.V} (h : ∀ x ∈ all, x.code.decoded.johnson) : wp (positionsOf.V all) s fun Ms s' =>
    (∃ u o, s' = s.at u o) ∧ Ms.length = all.length ∧ ∃ place : ℕ → ℕ → ℕ, (∀ i < all.length, Marks all[i]! Ms[i]! (place i)) ∧ True :=
  wp_positionsOf_of h _ fun _ => wp_mono wp_runs_all fun ks _ ⟨a, e⟩ => have l : ks.length = all.length := by simpa using a.length_eq.symm
    ⟨e, l, fun i m => by simpa [m] using (List.forall₂_iff_get.1 a).2 i (by simpa using m) (l ▸ m), trivial⟩
theorem wp_sized {runs : List (ℕ × ℚ≥0)} {Q} (h : (∀ q ∈ runs, 0 < q.1 ∧ q.1 ≤ 2 ^ 60) → wp (runs.mapM fun q => V.strings q.1 q.2) s Q) :
    wp (runs.mapM fun q => V.strings q.1 q.2) s Q := by
  by_cases ok : ∀ q ∈ runs, 0 < q.1 ∧ q.1 ≤ 2 ^ 60; · exact h ok
  refine wp_mono (wp_mapM (fun l _ _ => ∀ q ∈ l, 0 < q.1 ∧ q.1 ≤ 2 ^ 60) nofun fun _ _ _ _ _ _ old _ _ a => ?_) fun _ _ a => absurd a ok
  exact holds_ite fun m => Judge.strings fun _ => a _ _ (List.forall_mem_append.2 ⟨old, List.forall_mem_singleton.2 m⟩)
theorem wp_positionsOf {all : List Oracle.V} (h : ∀ x ∈ all, x.code.decoded.johnson) (y : ℕ → ℕ → Prop) : wp (positionsOf.V all) s fun Ms s' =>
    (∃ u o, s' = s.at u o) ∧ Ms.length = all.length ∧ ∃ place, (∀ i < all.length, Marks all[i]! Ms[i]! (place i)) ∧ SpreadOver all y place := by
  refine wp_positionsOf_of h _ fun s => wp_sized fun sized => ?_
  have sized i (m : i < all.length) : 0 < all[i]!.code.t ∧ all[i]!.code.t ≤ 2 ^ 60 := by
    simpa [m] using sized _ (List.getElem_mem (n := i) (by simp; omega))
  generalize hr : (all.map (·.code.positionsRisk)).foldr max 0 = risk
  cases e : all with | nil => exact wp_pure ⟨rfl, rfl, nofun, fun _ => nofun⟩ | cons x rest =>
  have counts : x.code.t :: ((rest.map (·.code.t)).zip (List.replicate all.length (0 : ℚ≥0))).map (·.1) = all.map (·.code.t) := by
    rw [List.map_fst_zip (by simp [e]), e]; rfl
  rw [List.map_cons, List.zip_cons_cons, ← e]
  refine wp_runs (fun raw => SpreadOver all y fun i q => raw i q % all[i]!.code.n) (Pr_imp fun far => ?_) fun raw spread => ?_
  all_goals rw [counts]
  · obtain ⟨i, m, far⟩ : ∃ i < all.length, ¬ _ := by simpa only [not_forall, exists_prop] using far
    have a : (all.map (·.code.t)).getD i 0 = all[i]!.code.t := by simp [m]
    have b : all[i]! ∈ all := by simp [m]
    exact (Pr_mono fun _ g => g i m).trans ((luck_spots a.ge (a ▸ (sized i m).2) (positions_small (h _ b)) _ far).trans
      (up_mono (hr ▸ le_foldr_most (List.mem_map_of_mem b))))
  · exact ⟨rfl, by simp, fun i m => (sized i m).1, fun g => spread fun i m q u => by simpa [m] using g i m q u⟩
theorem Marks.columns {M place rows f q row} (h : Marks x M place) (hq : q < x.code.t) (hr : row < rows) :
    V.columns f M x.code.t x.code.n rows [q, row] = f [place q, row] := by
  have := placeOf_hot (M := M.entry) (fun q m => ⟨_, h.2 q m⟩) hq
  have e : place q = placeOf M x.code.n q := by simpa using (this.2 (place q)).symm.trans ((h.2 q hq).2 _)
  simp [V.columns, hq, hr, e]
theorem wp_columns [Judge] {M v place} (h : x.code.decoded.johnson) (marks : Marks x M place) : wp (Oracle.columns.V x M v) s fun y s' =>
    s' = s ∧ y.positions = M ∧ y.values = v ∧ ∀ q < x.code.t, ∀ e, y.power e q = pt (place q) ^ e := by
  have dom {q} (m : q < x.code.t) (g : F → F) : ∑ i ∈ range x.code.n, M [q, i] * g (domainV [i]) = g (pt (place q)) := by
    have := (marks.2 q m).1; have := positions_small h
    simp only [(marks.2 q m).2, sum_tied ‹_›, domainV, domLeaf]; rw [clip_cons (by omega)]; rfl
  refine wp_bind (wp_pure (wp_ite (fun _ => wp_pure ⟨rfl, rfl, rfl, fun q m e => ?_⟩) fun _ => wp_pure ⟨rfl, rfl, rfl, fun q m e => dom m (· ^ e)⟩))
  simpa [m] using congrArg (· ^ e) (dom m id)
def Worded (x : Oracle.V) : Prop := x.word.n = x.code.n ∧ x.word.rows = x.rows ∧ x.code.decoded.johnson
theorem Marks.opened {M v : LeafV} {place power} (marks : Marks x M place) (n : x.word.n = x.code.n) (rows : x.word.rows = x.rows)
    (shape : v.shape = [x.code.t, x.word.rows]) (is : v.entry = V.columns x.word.word M x.code.t x.word.n x.word.rows) (e : ∀ q < x.code.t, ∀ e, power e q = pt (place q) ^ e) :
    x.Opened ⟨M, v, power⟩ place := ⟨rows ▸ shape, fun q m =>
  ⟨(marks.2 q m).1, (marks.2 q m).2, fun row r => by simp only [is, n, rows, marks.columns m r, Oracle.V.rowsWord], e q m⟩⟩
theorem wp_eachAt {β} [Inhabited β] {all : List Oracle.V} {f : Oracle.V × LeafV → V β} (h : ∀ x ∈ all, x.code.decoded.johnson) (y : ℕ → ℕ → Prop)
    (R : Oracle.V → β → (ℕ → ℕ) → Prop)
    (step : ∀ x ∈ all, ∀ M place s, Marks x M place → wp (f (x, M)) s fun b s' => R x b place ∧ ∃ u o, s' = s.at u o) :
    wp (positionsOf.V all >>= fun Ms => (all.zip Ms).mapM f) s fun bs s' => (∃ u o, s' = s.at u o) ∧ bs.length = all.length ∧
      ∃ place, (∀ i < all.length, R all[i]! bs[i]! (place i)) ∧ SpreadOver all y place := by
  refine wp_then (wp_positionsOf h y) fun Ms s' ⟨same, len, place, marks, spread⟩ => wp_mono (wp_mapM
    (fun done bs s' => (∃ u o, s' = s.at u o) ∧ bs.length = done.length ∧ ∀ i < done.length, R all[i]! bs[i]! (place i)) ⟨same, rfl, nofun⟩ ?_)
    fun bs _ ⟨a, b, d⟩ => ⟨a, by simpa [len] using b, place, by simpa [len] using d, spread⟩
  rintro done ⟨z, M⟩ rest bs _ e ⟨⟨_, _, rfl⟩, l, old⟩
  have m : done.length < all.length := by have := congrArg List.length e; simp [len] at this; omega
  obtain ⟨rfl, rfl⟩ : all[done.length]! = z ∧ Ms[done.length]! = M := by simpa [m, len] using congrArg (·[done.length]?) e
  refine wp_mono (step _ (by simp [m]) _ _ _ (marks _ m)) ?_
  rintro b _ ⟨r, _, _, rfl⟩
  refine ⟨⟨_, _, rfl⟩, by simp [l], fun i u => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 (by simpa using u : i < done.length + 1) with u | rfl
  · simpa [List.getElem?_append_left (l ▸ u)] using old i u
  · rwa [show (bs ++ [b])[done.length]! = b by simp [← l]]
theorem wp_openSealed {all : List Oracle.V} (h : ∀ x ∈ all, Worded x) (y : ℕ → ℕ → Prop) : wp (openSealed.V all) s fun columns _ =>
    columns.length = all.length ∧ ∃ place : ℕ → ℕ → ℕ, (∀ i < all.length, all[i]!.Opened
      ⟨columns[i]!.1, { toArrV := columns[i]!.2.toArrV }, fun e q => pt (place i q) ^ e⟩ (place i)) ∧
      ((∀ i < all.length, ∀ q < all[i]!.code.t, y i (place i q)) →
        ∀ i < all.length, ∃ B : Finset ℕ, #B ≤ all[i]!.code.tested ∧ ∀ p < all[i]!.code.n, p ∉ B → y i p) :=
  wp_mono (wp_eachAt (fun x m => (h x m).2.2) y (fun x (b : LeafV × SealedV) place => x.Opened ⟨b.1, { toArrV := b.2.toArrV }, fun e q => pt (place q) ^ e⟩ place)
    fun x m _ _ _ marks => wp_bind (wp_queryAs (by rw [marks.1]; rfl) fun _ _ a b =>
        wp_pure ⟨marks.opened (h x m).1 (h x m).2.1 a b fun _ _ _ => rfl, _, _, rfl⟩)) fun _ _ => And.right
/-- Positions, for properties y i that were fixed before. -/
theorem wp_openEach (fine : s.Fine) {all : List Oracle.V} (h : ∀ x ∈ all, x.Fine) (y : ℕ → ℕ → Prop) : wp (openEach.V all) s fun columns s' =>
    Gains s s' 0 ∧ columns.length = all.length ∧ ∃ place : ℕ → ℕ → ℕ, (∀ i < all.length, all[i]!.Opened columns[i]! (place i)) ∧
      ((∀ i < all.length, ∀ q < all[i]!.code.t, y i (place i q)) →
        ∀ i < all.length, ∃ B : Finset ℕ, #B ≤ all[i]!.code.tested ∧ ∀ p < all[i]!.code.n, p ∉ B → y i p) :=
  wp_mono (wp_eachAt (fun x m => (h x m).code.1) y Oracle.V.Opened fun x m _ _ _ marks =>
    wp_bind (wp_query (t := x.code.t) (by rw [marks.1]; rfl) fun _ _ a b => wp_mono (wp_columns (h x m).code.1 marks)
      (by rintro ⟨_, _, _⟩ _ ⟨e, ⟨⟩, ⟨⟩, g⟩; exact ⟨marks.opened (h x m).word.1 (h x m).word.2.1 a b g, _, _, e⟩)))
    fun _ _ ⟨⟨_, _, e⟩, g⟩ => ⟨e ▸ (Gains.refl fine).to_at .., g⟩
theorem wp_open (fine : s.Fine) (h : x.Fine) (y : ℕ → Prop) : wp (Oracle.open.V x) s fun columns s' => Gains s s' 0 ∧ ∃ place, x.Opened columns place ∧
    ((∀ q < x.code.t, y (place q)) → ∃ B : Finset ℕ, #B ≤ x.code.tested ∧ ∀ p < x.code.n, p ∉ B → y p) :=
  wp_then (wp_openEach fine (List.forall_mem_singleton.2 h) fun _ => y) fun l _ ⟨g, len, place, a, b⟩ => by
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.1 len
    exact wp_pure ⟨g, place 0, a 0 one_pos, fun u => b (fun i m => by obtain rfl : i = 0 := by simpa using m
                                                                      exact u) 0 one_pos⟩
theorem covered (h : Oracle.covered.V x blocks) {row} (m : row < x.rows) : ∃ b ∈ blocks, ∃ j < b.count, row = b.first + j := by
  simp only [Oracle.covered.V, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, List.forall_mem_cons, List.forall_mem_map] at h
  induction row with
  | zero => obtain ⟨b, u, v⟩ := h.1.resolve_left (by omega); exact ⟨b, u, 0, v.2, v.1.symm⟩
  | succ r ih =>
    obtain ⟨b, u, j, v, rfl⟩ := ih (by omega)
    by_cases e : j + 1 < b.count; · exact ⟨b, u, _, e, rfl⟩
    obtain ⟨b, u, v⟩ := (h.2 b u).resolve_left (by omega); exact ⟨b, u, 0, v.2, by omega⟩

/-! ## Folds -/
theorem foldOf_append (b : Block.V) (f y) : foldOf (blocks ++ [b]) f y = foldOf blocks f y + ∑ j ∈ range b.count, b.coins (b.count * f + j) * y (b.first + j) := by
  simp [foldOf]
theorem foldOf_congr {f y y'} (h : ∀ b ∈ blocks, ∀ j < b.count, y (b.first + j) = y' (b.first + j)) : foldOf blocks f y = foldOf blocks f y' :=
  congrArg List.sum (List.map_congr_left fun b u => sum_congr rfl fun j v => by rw [h b u j (mem_range.1 v)])
theorem foldOf_linear (f) : IsLinearMap F (foldOf blocks f) := Lin.listSum fun _ _ => Lin.sum fun _ _ => Lin.left _ (Lin.at _ Lin.id)
/-- What the test adds, by fold: gaps at the positions and at the outside points. -/
theorem wp_test_at [Judge] (fine : s.Fine) {columns : Columns.V} {w : SecretV} {onPosition onPoint rho : CoinV} {at' : ℕ → F}
    (pad : x.code.padStart ≤ x.code.randomness) (power : ∀ q < x.code.t, ∀ e, columns.power e q = at' q ^ e) (linear : w.Linear) :
    wp (Oracle.test.V x columns blocks w onPosition onPoint rho) s fun _ s' =>
    Gains s s' fun μ => ∑ f ∈ range rho.size, rho f * (let len := x.code.decoded.len
      ∑ q ∈ range x.code.t, onPosition q * (evalF (w.at μ 1 [·, f]) len (at' q) - foldOf blocks f (columns.values [q, ·])) +
      ∑ z ∈ range x.code.points, onPoint z * (pastF (w.at μ 1 [·, f]) x.code.padStart len (x.points [z]) - foldOf blocks f (x.answers [z, ·]))) := by
  refine wp_then (wp_forGains _ fine fun _ _ _ a => wp_then (wp_addKnown a) fun _ _ g => wp_pure ⟨rfl, g⟩) fun _ _ g => ?_
  refine wp_then (wp_forGains (fun q μ => ∑ f ∈ range rho.size, rho f * ∑ i ∈ range q.2.1, q.2.2 (q.1 + i) * w.at μ 1 [q.1 + i, f]) g.fine
    fun q m _ a => wp_bind (wp_define_clip fun p _ is => wp_then (wp_claim a (Lin.sum fun _ _ => Lin.sum fun _ _ => Lin.left _ (Lin.at _ linear)))
      fun _ _ g => wp_pure ⟨rfl, g.1.congr fun μ => sum_congr rfl fun f _ => ?_⟩)) fun _ _ g' => wp_pure ((g.trans g').congr fun μ => ?_)
  · have : q.1 + q.2.1 ≤ x.code.randomness + x.code.length := by simp at m; rcases m with rfl | rfl | rfl <;> dsimp only <;> omega
    rw [mul_sum]; exact sum_congr rfl fun i u => by simp [is, show q.1 + i < _ from (Nat.add_lt_add_left (mem_range.1 u) _).trans_le this, mul_assoc]
  have known : ∀ l : List Block.V, (l.map fun b => -∑ f ∈ range rho.size, ∑ j ∈ range b.count, rho f * b.coins (b.count * f + j) *
      (∑ q ∈ range x.code.t, onPosition q * columns.values [q, b.first + j] + ∑ z ∈ range x.code.points, onPoint z * x.answers [z, b.first + j])).sum =
      ∑ f ∈ range rho.size, rho f * -(∑ q ∈ range x.code.t, onPosition q * foldOf l f (columns.values [q, ·]) +
        ∑ z ∈ range x.code.points, onPoint z * foldOf l f (x.answers [z, ·])) := fun l => by
    induction l using List.reverseRecOn with | nil => simp [foldOf] | append_singleton l b ih =>
    rw [List.map_append, List.sum_append, ih]; simp only [List.map_singleton, List.sum_singleton, foldOf_append, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    simp only [mul_add, sum_add_distrib, mul_sum, sum_neg_distrib, neg_add, mul_neg, sum_comm (s := range b.count)]
    simp only [mul_assoc, mul_left_comm]; ring
  simp only [Pi.add_apply, known, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun f _ => congrArg _ ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le pad
  have swap (n m) (k : ℕ → F) (g : ℕ → ℕ → F) (u : ℕ → F) : ∑ i ∈ range n, (∑ q ∈ range m, k q * g i q) * u i = ∑ q ∈ range m, k q * ∑ i ∈ range n, u i * g i q := by
    simp only [sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have pos (e) : ∑ q ∈ range x.code.t, onPosition q * columns.power e q = ∑ q ∈ range x.code.t, onPosition q * at' q ^ e :=
    sum_congr rfl fun q m => by rw [power q (mem_range.1 m)]
  simp only [pos, add_mul, sum_add_distrib, swap, evalF, pastF, Code.decoded, e, add_assoc, Nat.add_sub_cancel_left, sum_range_add, zero_add, mul_sub, mul_add, sum_sub_distrib]
  ring
theorem wp_test [Judge] [Decoding] (fine : s.Fine) {columns place} {w : SecretV} {onPosition onPoint rho : CoinV} (h : x.Fine) (opened : x.Opened columns place)
    (linear : w.Linear) (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) : wp (Oracle.test.V x columns blocks w onPosition onPoint rho) s fun _ s' =>
    Gains s s' fun μ => ∑ f ∈ range rho.size, rho f * (let len := x.code.decoded.len
      ∑ q ∈ range x.code.t, onPosition q * (evalF (w.at μ 1 [·, f]) len (pt (place q)) - foldOf blocks f (x.rowsWord [place q, ·])) +
      ∑ z ∈ range x.code.points, onPoint z * (pastF (w.at μ 1 [·, f]) x.code.padStart len (x.points [z]) - foldOf blocks f (x.answers [z, ·]))) :=
  wp_mono (wp_test_at fine h.code.2.1 (fun q m => (opened.2 q m).2.2.2) linear) fun _ _ g => g.congr fun _ => sum_congr rfl fun _ _ => congrArg _
    (congrArg (· + _) (sum_congr rfl fun q m => by 
      rw [foldOf_congr (y := (columns.values [q, ·])) (y' := (x.rowsWord [place q, ·])) fun b u j v =>
        (opened.2 q (mem_range.1 m)).2.2.1 (b.first + j) (by have := inside b u; omega)]))
theorem value_alike (h : x.Fine) {u row} (m : row < x.rows) (g : rowF pt u x.rowsWord x.answers x.points row x.code.decoded) :
    x.code.decoded.alike u (x.value [·, row]) := h.outside trivial row m _ _ _ g (value_row (CodesKit.johnson_iff.1 h.code.1).1 m g)
theorem unfolds_nil (h : x.Fine) {rest} : x.Unfolds [] folds rest := fun w ⟨B, a, b⟩ _ => ⟨nofun, fun f m e u _ =>
  exact_unique Setting.ground.distinct (CodesKit.johnson_iff.1 h.code.1).1 (w := (w [·, f])) (w' := 0) B (a.trans x.code.tested_le)
    (fun i v o => (b i v o f m).trans (by simp [foldOf, evalF])) e u⟩
/-- Row weights for two folds, on top of earlier blocks. -/
theorem luck_mix {first count} (h : x.Fine) (two : x.code.points = 2) (old : blocks ≠ [] → x.Unfolds blocks 2 none) (inside : first + count ≤ x.rows)
    (few : 2 * count ≤ 2 ^ 60) : Pr [2 * count] (fun raw => ¬ x.Unfolds (blocks ++ [⟨first, count, { size := 2 * count, raw := raw 0 }⟩]) 2 none) ≤
      up (x.code.mixRisk count) := by
  replace old : x.Unfolds blocks 2 none := by cases blocks; exacts [unfolds_nil h, old nofun]
  let fold (g : Values) : Values := fun l => foldOf blocks (l.getD 1 0) (g [l.headD 0, ·])
  rw [Code.mixRisk, if_pos two]
  refine le_trans (Pr_mono fun raw => mt fun agree w ⟨B, few, near⟩ ans => ?_) (mix_agrees Setting.ground.distinct h.code.1 0 count
    (by simp) (by simpa using few) (fold x.rowsWord) (fold x.answers) x.rowsWord x.answers x.points 0 first)
  have mix (g : Values) (i f) : foldOf (blocks ++ [⟨first, count, { size := 2 * count, raw := raw 0 }⟩]) f (g [i, ·]) =
      mixF (coinsOf prime raw 0) (fold g) 0 g first count [i, f] := by
    simp [foldOf_append, mixF, fold, CoinV.entry, coinsOf, show 2 * count ≠ 1 by omega]
  rw [Code.tested_two two] at few
  obtain ⟨w₀, w₁, ⟨a, A, a', a''⟩, b, d⟩ := agree w ⟨fun f m j v => by rw [zero_add, ← mix]; exact (ans j (two ▸ v) f m).1.symm,
    B, few, fun i u v f m => by rw [zero_add, ← mix]; exact (near i u v f m).symm⟩
  obtain ⟨good, eq⟩ := old w₀ ⟨A, Code.tested_two two ▸ a', fun i u v f m => by simpa [fold] using (a'' i u v f m).symm⟩
    fun z u f m => ⟨(a f m z (two ▸ u)).symm.trans (by simp [fold]), nofun⟩
  refine ⟨List.forall_mem_append.2 ⟨good, List.forall_mem_singleton.2 fun j m => ⟨_, b j m⟩⟩, fun f m e u v => ?_⟩
  rw [mix, d e u f m]
  simp only [mixF, fold, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, zero_add, eq f m e u v]
  exact congrArg _ (sum_congr rfl fun j k => congrArg _ (value_alike h (by have := mem_range.1 k; omega) (b j (mem_range.1 k)) e u v))
theorem lap_unfolds {p} [Big p] {at' : ℕ → ZMod p} {z f ans value rest m C} {d : Lap} (two : 2 ≤ m) (few : d.cnt ≤ 2 ^ 60) (h : lapsF at' z m C [] [(d, f)]) :
    Pr [d.cnt] (fun raw => ¬ unfoldsF at' z m C [⟨d, coinsOf p raw 0, f, ans, value, rest⟩]) ≤ up (errLap p C d) :=
  (Pr_mono fun _ => mt And.left).trans (folds_step (counts := [d.cnt]) (l := 0) (done := []) le_rfl (by simpa using few) two le_rfl h ans value rest)
theorem luck_lap (h : x.Fine) (many : 2 < x.code.points) (rest) (few : x.rows ≤ 2 ^ 60) :
    Pr [x.rows] (fun raw => ¬ x.Unfolds [⟨0, x.rows, { size := x.rows, raw := raw 0 }⟩] 1 (some rest)) ≤ up (x.code.mixRisk x.rows) := by
  rw [Code.mixRisk, if_neg many.ne']
  refine le_trans (Pr_mono fun raw => mt fun laps w ⟨B, few, near⟩ ans => ?_)
    (lap_unfolds (ans := x.answers) (value := x.value) (rest := rest) many.le few (h.ready trivial many))
  have mix (pick : Lapped F → Values) (i) (d : Lapped F) (u : d.lap = x.code.lap x.rows) (v : d.k = coinsOf prime raw 0) : addedF [d] pick i =
      foldOf [⟨0, x.rows, { size := x.rows, raw := raw 0 }⟩] 0 (pick d [i, ·]) := by
    simp only [addedF, foldOf, List.map_singleton, List.sum_singleton, u, v, Code.lap, mul_zero, zero_add]
    exact sum_congr rfl fun j k => by rw [CoinV.entry_lt (mem_range.1 k)]; rfl
  obtain ⟨a, b⟩ := laps (w [·, 0]) ⟨fun
    | (i, false) => (mix _ _ _ rfl rfl).trans ((ans i i.2 0 one_pos).1.symm.trans (Single.sided_past ..).symm)
    | (i, true) => (mix _ _ _ rfl rfl).trans (((ans i i.2 0 one_pos).2 _ rfl).symm.trans
        (Single.sided_ahead (h.code.2.1.trans (Nat.le_add_right ..)) ..).symm),
    B, few, fun i u v => (mix _ _ _ rfl rfl).trans (near i u v 0 one_pos).symm⟩
  rw [List.forall_mem_singleton] at a b
  refine ⟨List.forall_mem_singleton.2 a, fun f m e u v => ?_⟩
  obtain rfl : f = 0 := by omega
  exact (b (fun t m _ => value_alike h (by simpa [Code.lap] using m)) e u v).trans (mix _ _ _ rfl rfl)
theorem wp_newStack [Judge] [Decoding] {word : WordV} {answers points : LeafV} {randomness length width} (shape : answers.shape = [2, word.rows])
    (outside : ∀ t, Decoding.lucky → outsideF pt word.word points word.rows
      (Code.decoded { n := word.n, t, randomness, padStart := padStartOf randomness, length })) :
    wp (newStack.V word answers points randomness length width) s fun z s' => s' = s ∧ z.oracle.Fine ∧ (∀ μ tie s, z.Fine μ tie s) ∧ ∃ t,
      z = { (default : Stack.V) with width, oracle := ⟨{ n := word.n, t, randomness, padStart := padStartOf randomness, length }, word.rows, word, answers, points⟩ } := by
  refine wp_bind (wp_choice fun l => ?_)
  rcases l with _ | ⟨t, _ | _⟩ <;> try exact wp_fail
  refine wp_bind (wp_pure (wp_bind (wp_require fun h => wp_bind (wp_require fun fits => wp_pure ?_))))
  obtain ⟨-, -, a, b, d⟩ := of_decide_eq_true h
  refine (fun u => ⟨rfl, u, fun _ _ _ => ?_, t, rfl⟩) ⟨⟨rfl, rfl, shape⟩, (Code.fits_iff fits).1, outside t, fun _ => nofun⟩
  constructor; · exact fun _ => ⟨u, rfl, by simpa using b, a, d⟩
  all_goals simp
private theorem picks {a : SecretV} (h : a.Picks) : a.Linear := let ⟨ι, e⟩ := h; Lin.pi fun l => by simp only [e]; exact Lin.at _ Lin.id
theorem foldedRows_linear {a b i} (h : SecretV.Picks a) (g : SecretV.Picks b) : (foldedRows.V code a b i).Linear := Lin.pi fun _ =>
  Lin.add (Lin.sum fun _ _ => Lin.sum fun _ _ => Lin.left _ (Lin.at _ (picks g))) (Lin.sum fun _ _ => Lin.sum fun _ _ => Lin.left _ (Lin.at _ (picks h)))
theorem foldedRows_entry {a b : SecretV} {interleaved : Bool} {n card f i y} (ha : a.shape = [c, folds, n])
    (hb : b.shape = [c, folds, code.randomness / c]) (dvd : c ∣ code.randomness) (hc : card < c) (hi : i < n) :
    (foldedRows.V code a b interleaved).entry y [code.randomness + (if interleaved then c * i + card else n * card + i), f] = a.entry y [card, f, i] := by
  obtain ⟨m, e⟩ := dvd
  simp only [foldedRows.V, ha, hb, List.getElem!_cons_zero, List.getElem!_cons_succ, add_right_inj, zero_add]
  rw [sum_eq_zero fun k u => sum_eq_zero fun j v => ?_, zero_add, sum_eq_single_of_mem card (mem_range.2 hc) fun k u v => sum_eq_zero fun j w => ?_,
    sum_eq_single_of_mem i (mem_range.2 hi) fun j u v => ?_, if_pos rfl, one_mul]
  all_goals rw [if_neg, zero_mul]; simp only [mem_range] at *
  · cases interleaved <;> simp [v.symm]; omega
  · cases interleaved
    · exact fun g => v ((digit_eq hi w).1 g).1.symm
    · exact fun g => v ((digit_eq hc u).1 g).2.symm
  · rw [e, Nat.mul_div_cancel_left _ (by omega)] at *
    refine ne_of_gt (lt_of_lt_of_le ?_ (Nat.le_add_right ..)); split <;> nlinarith
end Readable.Direct
