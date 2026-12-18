-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The four sum-checks on the index, for both directions. -/
import Direct.Sourced
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Books
variable [Setting]
section
variable {r : Reduced.V}
/-! ## Gathers -/
theorem weights_eq (g coef r part cell entry) : Gather.weights.V g coef r part cell entry = pure (gatherWeights g coef r part cell entry) := by
  simp only [Gather.weights.V, eqFrom.V, eqArray_eq, List.mapM_pure]; rfl
theorem runs_at (plane first ws is) : (runs plane first ws).map (· is) = runSums (plane is) first (pairs ws) := List.map_map ..
variable {g : Gather} {coef : F} {part cell entry : ℕ} (e : Arr.size.V r.weights[part]! = g.parts)
theorem runs_length (plane first) : (runs plane first (gatherWeights g coef r part cell entry)).length = g.runs.length := by
  simp [runs, pairs, gatherWeights, Gather.runs]
include e
theorem runs_prod {first plane value x y is} (h : g.Spells first (plane is) value x y) (hx : x < g.cells) (hy : y < g.parts) :
    ((runs plane first (gatherWeights g coef r part cell entry)).map (· is)).prod =
      coef * ((∑ v ∈ range g.values, Reduced.eq.V r entry v * value v) * eqAtV r.points[cell]! x * Reduced.eq.V r part y) := by
  rw [runs_at, eqAtV_eq, ← gathered h hx hy _ _ _ _ _ _ _ (fun v m => clip_lt (shape := [g.values]) (l := [v]) (onFirst fun v =>
    onNone (coef * eqAtV (r.points[cell]!.drop g.bits.sum) 0 * Reduced.eq.V r entry v)) (by simpa)) fun q v m =>
      (eqArr_at _ m).trans (by rw [log2_pow]; rfl)]
  simp only [pairs, gatherWeights, List.map_cons, List.map_append, List.map_map, Function.comp_def, e, eqArr_size, List.map_nil]
  simp only [Arr.size.V, List.prod_singleton]; rfl
theorem pairs_sizes : (pairs (gatherWeights g coef r part cell entry)).map (·.1) = g.runs := by
  simp only [pairs, gatherWeights, List.map_cons, List.map_append, List.map_map, Function.comp_def, e, eqArr_size, Gather.runs]
  conv_rhs => rw [← List.map_fst_zip (starts_length g.bits 0).ge, List.map_map]
  simp [Arr.size.V, e]
theorem runs_rest {s : Reduced.V} {first rows} (plane coefs) (le : first + g.planes ≤ rows) : let ws := gatherWeights g coef r part cell entry
    (coefs.zipWith (· * atPoint s ·) (runs plane first ws)).sum =
      atPoint s fun is => ∑ row ∈ range rows, onPlanes.V first ws coefs row * plane is row := by
  intro ws
  have : (pairs ws).map (·.1) = g.runs := pairs_sizes e
  rw [atPoint_sum]
  refine congrArg _ (funext fun is => ?_)
  rw [runs_at, ← onRuns (rows := rows) _ _ _ _ (by rw [this]; exact le)]
  simp only [onPlanes.V, pairs, List.map_map, List.zip_map_left, Function.comp_def, Prod.map, id]
end
variable {known k T} (B : Books known k T) (x : Meanings → F) {signs : SecretV} (ks : known signs ∧ signs.shape = [Setting.parameters.cards, period])
local notation "string" => Setting.string
local notation "c" => Setting.parameters.cards
local notation "eq" => Reduced.eq.V
local notation "coef" => Reduced.coef.V
theorem sum_map_add (x : F) {ι : Type} {l : List ι} {f : ι → F} (g h : ι → F) (e : ∀ i ∈ l, f i = g i + h i) :
    x + (l.map f).sum = x + (l.map h).sum + (l.map g).sum := by rw [List.map_congr_left e, List.sum_map_add]; ring
theorem rest_two {r : Reduced.V} (h : r.coefs.length = 2) (a b) : rest r [a, b] = coef r 0 * atPoint r a + coef r 1 * atPoint r b := by
  obtain ⟨u, v, e⟩ := List.length_eq_two.1 h; simp [rest, Reduced.coef.V, e]

/-! ## Over the syndromes -/
/-- The weights on halves and blocks. -/
def OnBlocks (A : Matrix) (r : Reduced.V) : Prop := Arr.size.V r.weights[0]! = 2 ∧ ∀ b < A.blocks, eq r 2 b = eqAtV r.points[2]! b
def onSide (σ : Values) (A : Matrix) (s : ℕ) (r : Reduced.V) (a : ℕ → ℕ → F) : F :=
  ∑ card ∈ range c, ∑ i ∈ range (A.places / c), a card i * (σ [card, i % period] * column A c string s (eq r) card i)
include ks in
theorem overSyndromes_owes {terms : List MatrixTerm.V} (fits : ∀ t ∈ terms, t.A.Fits c) :
    B.Owes (fun μ => x μ + (terms.map fun t => t.A.term string c (signs.boxed μ) t.a.shape[0]! t.a t.W).sum) (overSyndromes.V terms signs) fun left y =>
      (∀ p ∈ terms.zip left, OnBlocks p.1.A p.2 ∧ ∀ q ∈ terms.zip left, p.1.A = q.1.A → ∀ s,
        column p.1.A c string s (eq p.2) = column p.1.A c string s (eq q.2)) ∧
      y = fun μ => x μ + ((terms.zip left).map fun p =>
        ∑ s ∈ range p.1.a.shape[0]!, onSide (signs.boxed μ) p.1.A s p.2 (coef p.2 1 * p.1.a [s, ·, ·])).sum := by
  unfold overSyndromes.V; extract_lets most
  refine moves x (l := terms) (xs := [signs]) (ops := (syndromeOperands string ·[0]!)) (f := fun t => onSyndromes most (log2 t.A.blocks))
    (by simp [ks]) nofun (fun _ t m => .syndromes (le_foldl (.inr
    (List.mem_map_of_mem m)))) (fun μ => congrArg (x μ + List.sum ·) (List.map_congr_left fun t m => ?_)) fun o n _ left => ?_
  · rw [term_eq (fits t m) string _ (le_log2 _)]; simp [worth, onSyndromes, overAll, syndromeOperands]
  have dims b : ∃ d, (Summand.placed.V (onSyndromes most b) n).dims = [⟨2, 6 + most + d⟩, ⟨3, 4 + most + d⟩, ⟨2 ^ b, 4 + d⟩, ⟨16, 0 + d⟩] ∧
      (Summand.placed.V (onSyndromes most b) n).unknown.length = 2 := by
    have : log2 2 = 1 := log2_pow 1
    simp [Summand.placed.V, onSyndromes, Summand.masked.V, Summand.bound.V, Dim.rounds, this]
  refine B.bind (B.cast (each _ (fun p _ => .step (B.shown · _) .done) _) fun μ => sum_map_add _ _ _ fun p m => ?_) fun _ _ e =>
    B.pure ⟨fun p m => ⟨?_, fun q m' e s => ?_⟩, e⟩
  all_goals obtain ⟨d, e1, e2⟩ := dims (log2 p.1.A.blocks); have h := left p m
  · rw [syndromeOperands, rest_two (h.coefs.trans e2), add_zero]
    have := weighed_eq (fits _ (List.of_mem_zip m).1) string (signs.boxed μ) (le_log2 _) p.1.a.shape[0]! p.1.a (eq p.2)
    simp only [onSide, mul_assoc (coef p.2 1), ← mul_sum _ _ (coef p.2 1), ← this]
    simp [atPoint, h.sizes, e1, overAll, sum_below (le_log2 _), mul_sum, mul_assoc]
  · exact ⟨(h.at 0 (by rw [e1]; rfl)).2.1, fun b lt => (h.at 2 (by rw [e1]; rfl)).2.2 b (lt.trans_le (le_log2 _))⟩
  · have same a d (u : d ∈ (Summand.placed.V (onSyndromes most (log2 p.1.A.blocks)) n).dims[a]?) i lt :=
      (h.weights a d u i lt).trans ((left q m').weights a d (e ▸ u) i lt).symm
    rw [e1] at same
    refine funext₂ fun _ _ => sum_congr rfl fun j a => congrArg₂ _ (same 1 _ rfl _ (mem_range.1 a)) (sum_congr rfl fun _ b =>
      sum_congr rfl fun _ b' => sum_congr rfl fun _ b'' => ?_)
    rw [same 0 _ rfl _ (mem_range.1 b), same 3 _ rfl _ (mem_range.1 b''), same 2 _ rfl _ ((mem_range.1 b').trans_le
      ((gathers_at (fits _ (List.of_mem_zip m).1) (mem_range.1 a)).2.2.2.trans (le_log2 _)))]

/-! ## Over places and signs -/
theorem periods_ok {A : Matrix} (fits : A.Fits c) : A.places / c = A.places / c / period * period ∧ 0 < A.places / c / period := by
  obtain ⟨m, e⟩ := fits.2.2.2.1
  have : 0 < m := Nat.pos_of_mul_pos_left (e ▸ fits.1.1 : 0 < c * period * m)
  rw [e, mul_assoc, Nat.mul_div_cancel_left _ (cards_pos fits), Nat.mul_div_cancel_left _ (by decide), mul_comm]; exact ⟨rfl, this⟩
/-- eq on a card's columns, by periods. -/
theorem Left.periods {point n m r known} {A : Matrix} (fits : A.Fits c) (h : Left point (Summand.placed.V (unknowns.V n [c, A.places / c] known) m) r)
    {u i} (hu : u < A.places / c / period) (hi : i < period) : eq r 1 (period * u + i) =
      eqArr ((r.points[1]!.drop (log2 period)).take (log2 (A.places / c / period))) (A.places / c / period) [u] *
        eqArr ((r.points[1]!.drop 0).take (log2 period)) period [i] := by
  obtain ⟨e, pos⟩ := periods_ok fits
  obtain ⟨a, -, b⟩ := h.at 1 rfl
  have p : period = 2 ^ 10 := rfl
  rw [b _ ((Run.below hu hi).trans_eq e.symm), eqArr_at _ hu, eqArr_at _ hi, eqAtV_eq, p, eqBy_split _ _ _ hi, log2_pow, mul_comm,
    List.take_of_length_le (l := .drop 10 _), List.drop_zero]
  have := log2_mul 10 pos
  rw [← p, mul_comm, ← e] at this
  rw [a, ← p]; simp only [List.length_drop, List.length_take]; omega
include ks in
theorem overSigns_owes {sides : List Side.V} (fits : ∀ s ∈ sides, s.A.Fits c) :
    B.Owes (fun μ => x μ + (sides.map fun s => onSide (signs.boxed μ) s.A s.side s.terms[0]!.2 (weightOf s)).sum) (overSigns.V sides signs) fun left y =>
      y = fun μ => x μ + ((sides.zip left).map fun p => coef p.2 2 * ∑ card ∈ range c, ∑ i ∈ range (p.1.A.places / c),
        onPlaces p.2 card i * column p.1.A c string p.1.side (eq p.1.terms[0]!.2) card i).sum := by
  simp only [overSigns.V, V.define, eqFrom.V, eqArray_eq, lift_pure, pure_bind]
  refine moves x (by simp [ks]) nofun (fun _ t m => .byCard (by simp [signOperands]) nofun)
    (fun μ => congrArg (x μ + List.sum ·) (List.map_congr_left fun t m => ?_)) fun o n _ left => ?_
  · simp [worth, unknowns.V, stacked_sizes, overAll, signOperands, onSide]
  refine B.bind (B.cast (each _ (fun p _ => .step (B.shown · _) (.step (B.claim · _ ks.1 (.sum fun _ _ => .sum fun _ _ => .left _ (.at _ .id)))
    .done)) _) fun μ => sum_map_add _ _ _ fun p m => ?_)
    fun _ _ e => B.pure e
  have h := left p m; have fits := fits _ (List.of_mem_zip m).1
  obtain ⟨u, v, w, e⟩ := List.length_eq_three.1 h.shape.2
  have this a b d : rest p.2 [a, b, d] = coef p.2 0 * atPoint p.2 a + (coef p.2 1 * atPoint p.2 b + coef p.2 2 * atPoint p.2 d) := by
    simp [rest, Reduced.coef.V, e]
  rw [signOperands, this, add_zero, add_assoc]
  simp only [atPoint, h.shape.1, overAll, mul_sum]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_); rotate_left
  · refine sum_congr rfl fun card m₀ => ?_
    conv_lhs => rw [(periods_ok fits).1, sum_range_mul, sum_comm]
    refine sum_congr rfl fun i m => ?_
    rw [clip_lt _ .nil, onNone, sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun u m' => ?_
    simp [h.periods fits (mem_range.1 m') (mem_range.1 m), Nat.mod_eq_of_lt (mem_range.1 m),
      SecretV.boxed, ks.2, mem_range.1 m, mem_range.1 m₀]; ring
  · simp [onPlaces]
  · refine sum_congr rfl fun card m => sum_congr rfl fun i m' => ?_
    rw [clip_lt _ (by simpa using ⟨mem_range.1 m, mem_range.1 m'⟩)]; simp [onFirst, onNone, weightOf, mul_assoc]

/-! ## Over first sums -/
/-- The oracle has the planes of this side. -/
structure Held (k : Kept.V) (T : ℕ → Values) (s : Side.V) : Prop where
  fits : s.A.Fits c
  planes : s.A.PlanesOf string c s.side fun n => T (s.first + n)
  byPlace : ∀ t ∈ k.tensors[s.first]?, t.rows = (s.A.rows c).getLast!
  bySum : ∀ j < 3, ∀ t ∈ k.tensors[s.first + 1 + j]?, t.rows = (s.A.gathers c)[j]!.2.planes
def OnCubes (g : Gather) (r : Reduced.V) : Prop := Arr.size.V r.weights[0]! = c ∧ ∀ i < g.cells, eq r 1 i = eqAtV r.points[1]! i
/-- What is left of dealing j. -/
def onCubes (s : Side.V) (parted r : Reduced.V) (j : ℕ) : F := let D := (s.A.side string s.side).deal j
  ∑ card ∈ range c, ∑ i ∈ range (s.A.places / c), let y := placeAt c card i; onPlaces parted card i *
    (coef r 0 * ((∑ q ∈ range (D.k + 1), eq r 2 q * D.share y q) * eq r 1 (D.cube y / c) * eq r 0 (D.cube y % c)))
theorem gathers_eq {A : Matrix} (fits : A.Fits c) : A.gathers c = [(A.gathers c)[0]!, (A.gathers c)[1]!, (A.gathers c)[2]!] := by
  obtain ⟨_, _, _, e⟩ := List.length_eq_three.1 (show (A.gathers c).length = 3 by simp [Matrix.gathers, Matrix.sums, fits.2.1])
  rw [e]; rfl
attribute [local irreducible] log2 Matrix.gathers Matrix.side gatherWeights onPlanes.V Gather.planes List.toChunks onCubes rest clip
theorem cells_pos {A : Matrix} (fits : A.Fits c) {j} (h : j < 3) : 0 < (A.gathers c)[j]!.1.cells := Nat.zero_lt_of_lt (cube_lt fits 0 0 h fits.1.1)
theorem overFirstSums_owes {sides : List (Side.V × Reduced.V)} (held : ∀ p ∈ sides, Held k T p.1 ∧ OnBlocks p.1.A p.1.terms[0]!.2) :
    B.Owes (x · + (sides.map fun p => coef p.2 2 * ∑ card ∈ range c, ∑ i ∈ range (p.1.A.places / c),
        onPlaces p.2 card i * column p.1.A c string p.1.side (eq p.1.terms[0]!.2) card i).sum) (overFirstSums.V k sides) fun left y =>
      (∀ p ∈ sides.zip (left.toChunks 3), p.2.length = 3 ∧ ∀ j < 3, OnCubes (p.1.1.A.gathers c)[j]!.1 p.2[j]!) ∧
      y = fun μ => x μ + ((sides.zip (left.toChunks 3)).map fun p => ∑ j ∈ range 3, onCubes p.1.1 p.1.2 p.2[j]! j).sum := by
  simp only [overFirstSums.V, V.define, weights_eq, eqArray_eq, lift_pure, pure_bind, List.mapM_pure]
  rw [List.flatMap_congr (g := fun p => [0, 1, 2].map fun j => (p.1, p.2, (p.1.A.gathers c)[j]!, j)) fun p m => by
    conv_lhs => rw [gathers_eq (held p m).1.fits]
    rfl]
  refine movesOnIndex x rfl (List.forall₂_map_right_iff.2 (List.forall₂_same.2 (List.forall_mem_flatMap.2 fun p m => List.forall_mem_map.2 fun j u =>
    have lt : j < 3 := by simp at u; omega
    sourced_sums (held p m).1.fits (held p m).1.planes lt (pairs_sizes (by rw [(held p m).2.1, (gathers_at (held p m).1.fits lt).1]))))) (fun t m => by
    simpa only [sumOperands, List.length_cons, runs_length, add_comm] using .byCard (by simp [Gather.runs]; omega) nofun) (fun μ => ?_) fun o n len left => ?_
  · rw [sum_flatMap]
    refine congrArg (x μ + List.sum ·) (List.map_congr_left fun p m => ?_)
    obtain ⟨h, two, on⟩ := held p m
    rw [column_eq h.fits string _ _ _ _ fun j owner cube q =>
      ((sumOperands string T (p.1, p.2, (p.1.A.gathers c)[j]!, j)).tail.map (· [owner, cube, q])).prod]
    · simp [worth, unknowns.V, stacked_sizes, overAll, sumOperands, sum_range_succ _ 2, sum_range_succ _ 1, add_assoc]
    intro j hj owner ho cube hc q D f n hq
    obtain ⟨e, d, -, le⟩ := gathers_at h.fits hj
    obtain ⟨good, -, blocks, -⟩ := deal_ok h.fits string p.1.side hj
    have lt : D.blockOf f < n * 2 := (good.block _).trans_le (by omega)
    have mod := Nat.mod_lt (D.blockOf f) (show 0 < n by omega)
    have := h.planes.mixes j hj owner ho cube hc q ((hq.trans good.sizes.2.1).trans_lt (by decide)) hq
    rw [on _ (mod.trans_le le)]
    simp only [sumOperands, List.tail_cons]
    rw [e] at this hc ⊢
    exact runs_prod (value := D.letterOf f) (x := D.blockOf f % n) (y := D.blockOf f / n) two (by simp at hc; simpa [hc, D, f, n] using this) mod (Nat.div_lt_of_lt_mul lt)
  obtain ⟨-, three, zip⟩ := chunks (fun _ _ => List.length_map _) len
  have all : ∀ p ∈ (sides.flatMap fun p => [0, 1, 2].map fun j => (p.1, p.2, (p.1.A.gathers c)[j]!, j)).zip o.left,
      ∃ s ∈ sides, ∃ j < 3, p.1 = (s.1, s.2, (s.1.A.gathers c)[j]!, j) := fun p m => by
    obtain ⟨s, a, b⟩ := List.mem_flatMap.1 (List.of_mem_zip m).1
    obtain ⟨j, b, e⟩ := List.mem_map.1 b
    exact ⟨s, a, j, by simp at b; omega, e.symm⟩
  refine B.bind (B.cast (each _ (fun p m => .step (B.rows · _ p.1.2.2.1.2.planes _ 1 _ _ _ ?_ (mul_one _).symm ?_ ?_) .done) _)
    fun μ => sum_map_add _ _ (fun p => onCubes p.1.1 p.1.2.1 p.2 p.1.2.2.2) fun p m => ?_) fun _ _ e => B.pure ⟨fun p m => ?_, ?_⟩
  iterate 4 (obtain ⟨s, ms, j, hj, e⟩ := all p m; have h := left p m; obtain ⟨q, r⟩ := p; subst e; obtain ⟨held, two, -⟩ := held s ms; rotate_left)
  · have three := three _ (List.of_mem_zip m).2
    refine ⟨three, fun j hj => ?_⟩
    obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 three
    have h := left ((p.1.1, p.1.2, (p.1.1.A.gathers c)[j]!, j), p.2[j]!) (zip ▸ List.mem_flatMap.2 ⟨p, m, by interval_cases j <;> simp [e]⟩)
    exact ⟨(h.at 0 rfl).2.1, fun i lt => (h.at 1 rfl).2.2 i (lt.trans_le (le_log2 _))⟩
  · rw [e, zip, sum_flatMap]
    refine congrArg (fun l μ => x μ + List.sum l) (List.map_congr_left fun p m => ?_)
    obtain ⟨a, b, d, e⟩ := List.length_eq_three.1 (three _ (List.of_mem_zip m).2)
    simp [e, sum_range_succ, add_assoc]
  · exact held.bySum j hj
  · rw [(gathers_at held.fits hj).1]; simp [Gather.planes, Gather.runs]
  · exact Nat.mul_pos (by decide) (cells_pos held.fits hj)
  have pos := cells_pos held.fits hj
  rw [sumOperands, rest_cons (List.ne_nil_of_length_pos (by rw [h.shape.2]; omega)), add_comm,
    runs_rest (by rw [two, (gathers_at held.fits hj).1]) _ _ (zero_add _).le, add_zero]
  simp only [atPoint, h.shape.1, overAll]
  refine congrArg₂ _ ?_ ?_
  · generalize (s.1.A.gathers c)[j]! = g at *
    refine sum_congr rfl fun card _ => ?_
    rw [sum_congr rfl fun _ _ => sum_range_one _, sum_comm (t := range (16 * _)), mul_comm 16, sum_range_mul, ← sum_below (le_log2 g.1.cells)]
    refine sum_congr rfl fun u m => ?_
    split; swap; · simp [*]
    refine sum_congr rfl fun q m' => ?_
    obtain ⟨a, -, b⟩ := h.at 1 rfl
    obtain ⟨a', -, b'⟩ := h.at 2 rfl
    have l : log2 16 = 4 := log2_pow 4
    simp [l, Gather.room] at a a'
    have : clip (tops [g.1.cells * 16]) (onFirst fun i => onNone (eqAtV (r.points[2]! ++ r.points[1]!) i)) [16 * u + q] = eq r 2 q * eq r 1 u := by
      rw [clip_lt _ (by simpa using Run.below ‹_› (mem_range.1 m')), b _ (mem_range.1 m), b' _ (mem_range.1 m')]
      simp only [List.getElem!_eq_getElem?_getD, a, a', ← List.take_add]
      exact (eqBy_split _ (n := 4) _ _ (mem_range.1 m')).trans (by simp [List.take_take, List.drop_take, eqAtV_eq])
    rw [mul_sum, if_neg (by omega), this]
    refine sum_congr rfl fun row m => ?_
    simp only [one_mul, add_zero, onFirst, onNone, clip_lt (shape := [_]) _ (.cons (mem_range.1 m) .nil)]
    simp [add_assoc, ‹u < _›]; ring
  · unfold onCubes
    have := firstSums_sum held.fits string s.1.side hj (onPlaces s.2) fun a b q => eq r 0 a * (eq r 1 b * eq r 2 q)
    simp only [mul_comm (firstSums ..)] at this
    simp [← mul_assoc] at this ⊢
    simp only [this, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end Readable.IndexEnd
