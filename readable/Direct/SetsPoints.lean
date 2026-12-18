-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The points of sets, the listed values, and the steps without messages. -/
import Direct.SetsCounts
import Direct.Logic
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL Finset Direct Products
variable [Setting]
/-- An entry is a row of limbs, or of one number, with the number of its set. -/
abbrev Direct.Bag := List (ℕ × List F)
def SetPoints.V.gap (x : SetPoints.V) (j : ℕ) (r : List F) : F :=
  x.x j - x.onLimb.elim (r.headD 0) fun w => ∑ l ∈ range 4, w j l * r.getD l 0
def Values.width (own : Values) : ℕ := if own.unit.isSome then 4 else 0
omit [Setting] in
theorem Values.listed_length {own : Values} {r} (h : r ∈ own.listed) : r.length = max own.width 1 := by
  obtain ⟨_, _, _ | _⟩ := own
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 h; rfl
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter h); simp [limbsOf, width]
omit [Setting] in
theorem Values.mem_listed {least most n : ℤ} : [n] ∈ Values.listed ⟨least, most, none⟩ ↔ least ≤ n ∧ n ≤ most := by
  simp only [listed, List.partition_eq_filter_filter, List.mem_map, List.mem_append, List.mem_filter, List.cons.injEq, and_true, exists_eq_right]
  simp only [← and_or_left, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range, List.mem_singleton]
  refine ⟨?_, fun h => ⟨⟨_, ⟨(n - least).toNat, by omega, rfl⟩, by omega⟩, by simp; omega⟩⟩
  rintro ⟨⟨_, ⟨_, _, rfl⟩, rfl⟩, -⟩; omega
namespace Direct
variable (sets : List Readable.Values) (points : List SetPoints.V)
def allListed : Bag := (sets.mapIdx fun n own => own.listed.map fun r => (n, r.map (↑))).flatten
def gapAt (j : ℕ) (q : ℕ × List F) : F := points[q.1]!.gap j q.2
def Bag.Fits (bag : Bag) : Prop := ∀ q ∈ bag, q.1 < sets.length ∧ q.2.length = max sets[q.1]!.width 1
def Pointed : Prop := List.Forall₂ (fun own x => x.onLimb.isSome = own.unit.isSome) sets points
variable {sets points}
theorem mem_allListed {q} : q ∈ allListed sets ↔ q.1 < sets.length ∧ ∃ r ∈ sets[q.1]!.listed, q.2 = r.map (↑) := by
  simp only [allListed, List.mem_flatten, List.mem_mapIdx]
  refine ⟨?_, fun ⟨h, r, m, e⟩ => ⟨_, ⟨_, h, rfl⟩, List.mem_map.2 ⟨r, by simpa [h] using m, by rw [← e]⟩⟩⟩
  rintro ⟨_, ⟨n, h, rfl⟩, m⟩
  obtain ⟨r, k, rfl⟩ := List.mem_map.1 m
  exact ⟨h, r, by simpa [h] using k, rfl⟩
theorem fits_allListed : (allListed sets).Fits sets := fun q m =>
  let ⟨h, r, m, e⟩ := mem_allListed.1 m; ⟨h, by rw [e, List.length_map, Values.listed_length m]⟩
theorem allListed_length : (allListed sets).length = ((sets.map (·.listed)).map List.length).sum := by
  rw [allListed, List.length_flatten]; congr 1; exact List.ext_getElem (by simp) (by simp)
/-- Entries on (member, card, row, column). -/
abbrev Entries := ℕ → ℕ → ℕ → ℕ → ℕ × List F
/-- All entries on a card. An empty row doesn't count. -/
def bagOf (members : List Member) (entry : Entries) (card : ℕ) : Bag := List.filter (·.2 ≠ []) <| (List.range members.length).flatMap fun m =>
  (List.range members[m]!.rows).flatMap fun row => (List.range members[m]!.columns).map (entry m card row)
/-- Member m has the leaves named 2 + m. -/
def gapLeaves (points : List SetPoints.V) (entry : Entries) (name : ℕ) : Leafage :=
  fun card j row i => let q := entry (name - 2) card row i; if q.2 ≠ [] then gapAt points j q else 1
theorem bagOf_length (members entry card) : (bagOf members entry card).length ≤ (members.map fun x => x.rows * x.columns).sum :=
  (List.length_filter_le ..).trans_eq (by rw [sum_map_get]; simp; rfl)
theorem prod_bagOf {members : List Member} {n} (fits : (members.map fun x => x.rows * x.roots).sum ≤ n) (entry card j) :
    ∏ i ∈ range n, roots members (gapLeaves points entry) i card j = ((bagOf members entry card).map (gapAt points j)).prod := by
  have (n) (f : ℕ → F) : ((List.range n).map f).prod = ∏ i ∈ range n, f i := rfl
  have k (l : Bag) : ((l.filter (·.2 ≠ [])).map (gapAt points j)).prod = (l.map fun q => if q.2 ≠ [] then gapAt points j q else 1).prod := by
    induction l <;> simp_all [List.filter_cons]; split <;> simp_all
  rw [bagOf, k]; simp [prod_roots _ fits, gapLeaves, List.flatMap_def, List.prod_flatten, Function.comp_def, this]
/-- The arrays x - v. -/
def Differ (differences : List LeafV) : Prop := List.Forall₂ (fun q d => d.shape = [2, q.2.length] ∧
  ∀ j < 2, ∀ v (h : v < q.2.length), d [j, v] = q.1.gap j (q.2[v].map (↑))) (points.zip (sets.map (·.listed))) differences
theorem Differ.gaps {differences} (p : Pointed sets points) (h : Differ (sets := sets) (points := points) differences) :
    differences.map (·.shape[1]!) = (sets.map (·.listed)).map List.length ∧
    ∀ j < 2, ∀ v, gaps differences v j = (allListed sets)[v]?.elim 1 (gapAt points j) := by
  have n := p.length_eq; have m := h.length_eq
  simp only [List.length_zip, List.length_map, ← n, min_self] at m
  have at' i (hi : i < sets.length) := List.forall₂_iff_get.1 h |>.2 i (by simp; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_zip, List.getElem_map] at at'
  have e : differences.map (·.shape[1]!) = (sets.map (·.listed)).map List.length := List.ext_getElem (by simp [m]) fun i _ hi => by
    simp [(at' i (by simpa using hi)).1]
  refine ⟨e, fun j hj v => ?_⟩
  rw [Direct.gaps, laid_apply, e, allListed, ← laid_flatten _ (fun m v => differences[m]! [j, v]) _ fun i hi v hv => ?_]
  · congr 1; exact List.ext_getElem (by simp) (by simp)
  · have hi : i < sets.length := by simpa using hi
    simpa [gapAt, hi, m ▸ hi, n ▸ hi] using (at' i hi).2 j hj v (by simpa using hv)
theorem listed_gap {x : SetPoints.V} {own : Readable.Values} (h : x.onLimb.isSome = own.unit.isSome) (j) {v} (hv : v < own.listed.length) :
    let y := listed (own.listed.length :: if x.onLimb.isSome then [4] else []) (.dense own.listed.flatten.toArray)
    x.x j - x.onLimb.elim (y [v]) (fun w => ∑ l ∈ range 4, w j l * y [v, l]) = x.gap j (own.listed[v].map (↑)) := by
  have get i := flatten_get (fun r m => Values.listed_length m) hv (i := i)
  have le : v ≤ own.listed.length - 1 := by omega
  rw [Values.width, ← h] at get
  obtain ⟨_, _ | w⟩ := x
  · have := get 0 one_pos
    simp_all [listed, datumOf, Bridge.Datum.val, SetPoints.V.gap, tops, KL.flat, KL.volume, List.head?_eq_getElem?]
    cases own.listed[v][0]? <;> simp
  · refine congrArg _ (sum_congr rfl fun l hl => ?_)
    have hl := mem_range.1 hl; have := get l hl
    simp_all [listed, datumOf, Bridge.Datum.val, tops, KL.flat, KL.volume, show l ≤ 3 by omega]
    cases own.listed[v][l]? <;> simp
def pointsOf (own : Readable.Values) (k : CoinV) (anyLimbs : Bool) : SetPoints.V :=
  if own.unit.isSome then ⟨fun j => k (5 * j), some fun j l => k (5 * j + 1 + l)⟩
  else ⟨if anyLimbs then k else (Made.points.val Setting.ground.gen k.raw [·]), none⟩
theorem wp_points [Judge] {l : List (Readable.Values × CoinV)} {any s Q} (h : Q (l.map fun q => pointsOf q.1 q.2 any) s) :
    wp (l.mapM fun q => Values.points.V q.1 q.2 any) s Q := by
  refine wp_mono (wp_mapM (fun l b s' => b = l.map (fun q => pointsOf q.1 q.2 any) ∧ s' = s) ⟨rfl, rfl⟩ ?_) fun _ _ e => e.1 ▸ e.2 ▸ h
  rintro _ q _ _ _ - ⟨rfl, rfl⟩
  unfold Values.points.V
  refine wp_ite (fun _ => wp_pure ?_) fun _ => wp_ite (fun _ => wp_pure ?_) fun _ => wp_bind (wp_made fun _ _ _ _ _ => wp_pure ?_) <;>
    simp [pointsOf, *]
theorem gap_pointsOf (own : Readable.Values) (x any) {j} (h : j < 2) (r) :
    (pointsOf own { size := 2 * (own.width + 1), raw := x } any).gap j r = rowGap own.width (coinOf prime ∘ x) j r := by
  unfold pointsOf Values.width
  split_ifs <;> simp [SetPoints.V.gap, rowGap, CoinV.entry, Made.val, Made.shape, clip, show j ≤ 1 by omega]
theorem pointed_zip {runs : List CoinV} (h : runs.length = sets.length) (any) :
    Pointed sets ((sets.zip runs).map fun q => pointsOf q.1 q.2 any) :=
  List.forall₂_iff_get.2 ⟨by simp [h], fun i _ _ => by simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zip, pointsOf]; split <;> simp [*]⟩

variable {s : State} (fine : s.Fine) {c w : ℕ}
include fine
/-- **The points' luck**, for all cards at once. -/
theorem wp_drawPoints {d} (bag countedList : ℕ → Bag) (fits : ∀ card, (bag card ++ countedList card).Fits sets ∧ (bag card).length + (countedList card).length ≤ d) :
    wp (drawPoints.V sets d) s fun points s' => Gains s s' 0 ∧ Pointed sets points ∧
      ((∀ card < c, ∀ j < 2, ((bag card).map (gapAt points j)).prod = ((countedList card).map (gapAt points j)).prod) →
        ∀ card < c, bag card ⊆ countedList card) := by
  unfold drawPoints.V
  wp_steps
  refine wp_fresh fun n le => wp_bind ?_
  have gains := ((fine.at (some Setting.parameters.work) false).more (le.trans n.le_succ)).at
  have e : (sets.mapM fun own => V.strings (if own.unit.isSome then 10 else 2) (errSets prime d)) =
      (sets.map fun own => (2 * (own.width + 1), errSets prime d)).mapM fun q => V.strings q.1 q.2 := by
    rw [List.mapM_map]; congr; funext own; unfold Values.width; split <;> simp [*]
  obtain ⟨card, bad⟩ : ∃ card, (card < c → bag card ⊆ countedList card) → ∀ card < c, bag card ⊆ countedList card := by
    by_contra! no; obtain ⟨-, x, a, b⟩ := no 0; exact b ((no x).1 a)
  have width (q) (m : q ∈ bag card ++ countedList card) : (sets.map (·.width)).getD q.1 0 = sets[q.1]!.width := by simp [((fits card).1 q m).1]
  have luck := sets_luck (sets.map (·.width)) ((List.sum_le_card_nsmul _ 10 (by
    simp only [List.forall_mem_map, Values.width]; intro _ _; split <;> omega)).trans (by simp at *; omega)) (bag card) (countedList card)
    (fun q m => by rw [width q m]; simpa using (fits card).1 q m) (fits card).2
  rw [e]; clear e
  have key (x : Raw) j (hj : j < 2) any q (m : q ∈ bag card ++ countedList card) : gapAt ((sets.zip ((sets.map fun own => 2 * (own.width + 1)).mapIdx
      fun l n => ({ size := n, raw := x l } : CoinV))).map fun q => pointsOf q.1 q.2 any) j q =
      rowGap ((sets.map (·.width)).getD q.1 0) (coinsOf prime x q.1) j q.2 := by
    simp [gapAt, ((fits card).1 q m).1, gap_pointsOf _ _ _ hj]; rfl
  obtain _ | ⟨own, sets⟩ := sets
  · exact wp_pure (wp_pure ⟨gains, .nil, fun _ card _ q m => absurd ((fits card).1 q (by simp [m])).1 (by simp)⟩)
  simp only [List.map_cons, List.map_map, ← Classical.not_imp] at luck
  refine wp_runs _ (by rw [List.map_map]; exact luck) fun x E => ?_
  refine wp_points ⟨gains, pointed_zip (by simp) _, fun h => bad fun hc => E fun j hj => ?_⟩
  have := h card hc j hj
  simp only [List.map_cons, List.map_map, Function.comp_def] at this key
  rwa [List.map_congr_left fun q m => key x j hj _ q (List.mem_append_left _ m), List.map_congr_left fun q m => key x j hj _ q (List.mem_append_right _ m)] at this
omit fine in
theorem wp_differences [Judge] (p : Pointed sets points) {σ : Type} {s : σ × State} :
    wp ((points.zip (sets.map (·.listed))).mapM fun q => StateT.lift (SetPoints.less.V q.1 q.2)) s fun differences s' => Differ (sets := sets) (points := points) differences ∧ s' = s := by
  refine wp_mapM_each (· = s) _ rfl ?_
  rintro q m ⟨_, _⟩ rfl
  rw [List.zip_map_right] at m
  obtain ⟨⟨x, own⟩, k, rfl⟩ := List.mem_map.1 m
  refine wp_lift (wp_bind (wp_given fun y _ e => wp_define fun d a b => ⟨⟨a, fun j hj v hv => ?_⟩, rfl⟩))
  rw [b _ (.cons hj (.cons hv .nil)), e]
  exact listed_gap (List.forall₂_zip p.flip k) j hv
variable [Judge]
theorem wp_drawPoints_all {d} : wp (drawPoints.V sets d) s fun points s' => Gains s s' 0 ∧ Pointed sets points := by
  unfold drawPoints.V
  refine wp_bind (wp_require fun _ => wp_bind (wp_pure (wp_bind (wp_newWork (wp_bind (wp_fresh fun n le => ?_))))))
  refine wp_then (wp_mapM_each (· = _) (fun _ _ => True) rfl fun _ _ _ e => wp_strings_all fun _ _ => ⟨trivial, e⟩) ?_
  rintro runs _ ⟨h, rfl⟩
  exact wp_points ⟨((fine.at _ false).more (le.trans n.le_succ)).at, pointed_zip h.length_eq.symm _⟩
theorem wp_forMGains {α : Type} {l : List α} {f : α → V PUnit} {δ : α → Meanings → F} (h : ∀ a s, s.Fine → wp (f a) s fun _ s' => Gains s s' (δ a)) :
    wp (l.forM f) s fun _ s' => Gains s s' fun μ => (l.map (δ · μ)).sum :=
  wp_forM (fun l s' => Gains s s' fun μ => (l.map (δ · μ)).sum) (.refl fine) fun _ a _ s' _ g =>
    wp_mono (h a s' g.fine) fun _ _ g' => (g.trans g').congr (by simp)
theorem wp_claimBits {T : Products.V} {name on room differences} {bits : SecretV} (linear : Lin bits.entry) (like : (whole.V name (2 * w) room on).Like T)
    (ended : T.Ended) (fits : (differences.map (·.shape[1]!)).sum ≤ room) : wp (claimBits.V T bits differences c w) s fun _ s' =>
      Gains s s' fun μ => T.worth c (bitLeaves w (bits.at μ) differences) := by
  simp only [← worth_bits like ended fits, claimBits.V]
  exact wp_then (wp_forMGains fine fun x s f => wp_then (wp_claim f (by linear)) fun _ _ g => wp_mono (wp_addKnown g.1.fine) fun _ _ => g.1.trans)
    fun _ s' g => wp_mono (wp_addKnown g.fine) fun _ _ g' => g.trans g'
omit fine [Judge] in
/-- The leaves are x - entry. -/
theorem onEntries_is {t : Products.V} (x) : let c := Setting.parameters.cards
    ∃ known, ∃ a : ArrV, onEntries.V t x = (V.addKnown known >>= fun _ => pure a) ∧ a.shape = [c, t.rows] ∧
      ∀ (ended : t.Ended) (all : ∀ row, onRow.V t row * t.counts row = onRow.V t row) (y : ℕ → ℕ → ℕ → F),
      t.worth c (fun card j row i => x j row - y card row i) =
        known + ∑ card ∈ range c, ∑ row ∈ range t.rows, ∑ i ∈ range t.leaves, a [card, row] * onLeaf.V t i * y card row i := by
  refine ⟨_, _, rfl, rfl, fun ended all y => ?_⟩
  have k card j row i z : onPoint.V t card j * onRow.V t row * onLeaf.V t i * (t.counts row * z) = onPoint.V t card j * onRow.V t row * onLeaf.V t i * z := by
    linear_combination (onPoint.V t card j * onLeaf.V t i * z) * all row
  simp only [ended.worth, k, mul_sub, sum_sub_distrib, onFirst, onNone, neg_mul, sum_neg_distrib, ← sub_eq_add_neg,
    sum_mul, sum_comm (s := range t.points)]
end Direct
end Readable
