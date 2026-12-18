-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The last sum-check on the index, and all four together. -/
import Direct.IndexEndSteps
import Direct.PlanesBoxes
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Books
variable [Setting]
variable {known k T} (B : Books known k T) (x : Meanings → F) {signs : SecretV} (ks : known signs ∧ signs.shape = [Setting.parameters.cards, period])
local notation "string" => Setting.string
local notation "c" => Setting.parameters.cards
local notation "eq" => Reduced.eq.V
local notation "coef" => Reduced.coef.V
def onAddress (n : ℕ) (r : Reduced.V) : Values := clip (tops [c, 2 ^ n / block, block / c]) <| onFirst fun card => onFirst fun b =>
  onFirst fun i => onNone <| ∑ q ∈ range (n + 1), coef r 0 * eq r 2 q * clip (tops [16, 2 ^ n]) (onFirst fun q => onFirst fun a => onNone
    ((List.range (n + 1)).map fun m => ∑ u ∈ range (2 ^ (n - 1 - m % n)), ∑ w ∈ range (2 ^ (m % n)), (if q = m then 1 else 0) *
      if a = 2 ^ (m % n + 1) * u + (if m < n then 2 ^ m else 0) + w then (1 : F) else 0).sum) [q, block * b + block / c * card + i]
def placeSummands (T : ℕ → Values) (p : Side.V × Reduced.V × List Reduced.V) : List (Summand.V × List Values) := let (s, parted, before) := p
  (unknowns.V 2 (fine s.A) [([1], before[0]!.weights[1]!), ([2], before[0]!.weights[0]!), ([0, 3, 4], onAddress s.A.dealings[0]!.1 before[0]!)],
    [along (fine s.A) (onPlaces parted), along (fine s.A) (T s.first [·, 1, ·])]) :: [1, 2].map fun j => let g := (s.A.gathers c)[j]!.1
    (unknowns.V (1 + g.runs.length) [c, s.A.places / c] [], along [c, s.A.places / c] (onPlaces parted) ::
      runs (fun is row => T s.first [is[0]!, row, is[1]!]) (s.A.rows c)[j]! (gatherWeights g (coef before[j]! 0) before[j]! 0 1 2))
variable {A : Matrix} (fits : A.Fits c)
section
include fits
theorem fine_ok : ∃ a b d, c = 2 ^ a ∧ 2 ^ A.dealings[0]!.1 / block = 2 ^ b ∧ block / c = 2 ^ d ∧
    A.places / c = (A.gathers c)[0]!.1.cells * 2 ^ a * 2 ^ b * 2 ^ d := by
  obtain ⟨e, -, ⟨m, hm⟩, -⟩ := gathers_at fits (j := 0) (by omega)
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow (m := 9) Nat.prime_two).1 fits.2.2.1
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow (m := 9) (i := block / c) Nat.prime_two).1 (Nat.div_dvd_of_dvd fits.2.2.1)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.div_dvd_of_dvd fits.2.2.2.2.1)
  refine ⟨a, b, d, ha, hb, hd, ?_⟩
  have pos := cards_pos fits
  rw [← ha, ← hb, ← hd, e, mul_right_comm, mul_assoc _ c, Nat.mul_div_cancel' fits.2.2.1, mul_assoc, Nat.mul_div_cancel' fits.2.2.2.2.1,
    Nat.div_div_eq_div_mul, hm, Nat.mul_div_cancel_left _ (by positivity), mul_right_comm, Nat.mul_div_cancel _ pos, mul_comm]
theorem sum_fine (f : ℕ → F) : ∑ i ∈ range (A.places / c), f i = ∑ u ∈ range (A.gathers c)[0]!.1.cells, ∑ o ∈ range c,
    ∑ b ∈ range (2 ^ A.dealings[0]!.1 / block), ∑ i ∈ range (block / c), f (block / c * (2 ^ A.dealings[0]!.1 / block * (c * u + o) + b) + i) := by
  obtain ⟨a, b, d, ha, hb, hd, e⟩ := fine_ok fits
  rw [e, ← ha, ← hb, ← hd]; simp only [sum_range_mul]
theorem atPoint_fine {point n n' m r r' known} (h : Left point (Summand.placed.V (unknowns.V n (fine A) known) m) r)
    (h' : Left point (Summand.placed.V (unknowns.V n' [c, A.places / c] []) m) r') (f) :
    atPoint r (along (fine A) f) = atPoint r' (along [c, A.places / c] f) := by
  simp only [atPoint, (Left.shape h).1, h'.shape.1, overAll, sum_fine fits]
  refine sum_congr rfl fun card m0 => sum_congr rfl fun u m1 => sum_congr rfl fun o m2 => sum_congr rfl fun v m3 => sum_congr rfl fun i m4 => ?_
  simp only [mem_range] at m0 m1 m2 m3 m4
  have pos := cells_pos fits (j := 0) (by omega)
  obtain ⟨a, b, d, ha, hb, hd, e⟩ := fine_ok fits
  have at' {s r} (h : Left point s r) a {d} (e : s.dims[a]? = some d) {i} (lt : i < d.size) := ((h.at a e).2.2 i lt).trans (congrArg (eqAtV · i) (h.at a e).1)
  have lt := (Run.below (Run.below (Run.below m1 m2) m3) m4).trans_eq (show _ = A.places / c by rw [e, ← ha, ← hb, ← hd])
  simp only [List.mapIdx_cons, List.mapIdx_nil, List.prod_cons, at' h 0 rfl m0, at' h 1 rfl m1, at' h 2 rfl m2, at' h 3 rfl m3, at' h 4 rfl m4,
    at' h' 0 rfl m0, at' h' 1 rfl lt, Nat.reduceAdd]
  have l : log2 (A.places / c) = d + (b + (a + log2 (A.gathers c)[0]!.1.cells)) := by
    rw [e, mul_comm, log2_mul _ (by positivity), mul_comm, log2_mul _ (by positivity), mul_comm, log2_mul _ pos]
  have la : log2 c = a := ha ▸ log2_pow a
  rw [hb] at m3; rw [hd] at m4; rw [ha] at m2
  simp [along, digits.V, fine, l, la, hb, hd, eqAtV_eq, eqBy_split _ _ _ m4, eqBy_split _ _ _ m3, show c * u = 2 ^ a * u by rw [← ha],
    eqBy_split _ _ _ m2, List.take_take, List.drop_take, add_comm d, add_comm a, add_left_comm, -List.getElem!_eq_getElem?_getD, -mul_eq_mul_left_iff]
  left; ring
theorem rows_eq : A.rows c = [1, 2, 2 + (A.gathers c)[1]!.1.planes, 2 + (A.gathers c)[1]!.1.planes + (A.gathers c)[2]!.1.planes] := by
  conv_lhs => rw [Matrix.rows, gathers_eq fits]
  rfl
end
attribute [local irreducible] log2 Matrix.gathers Matrix.rows Matrix.side gatherWeights onPlanes.V Gather.planes List.toChunks rest clip runs
theorem placeSummands_worth {p : Side.V × Reduced.V × List Reduced.V} (h : Held k T p.1)
    (on : ∀ j < 3, OnCubes (p.1.A.gathers c)[j]!.1 p.2.2[j]!) :
    ∑ j ∈ range 3, onCubes p.1 p.2.1 p.2.2[j]! j = ((placeSummands T p).map fun q => worth q.1 q.2).sum := by
  obtain ⟨s, parted, before⟩ := p
  have later j (m : j ∈ [1, 2]) : onCubes s parted before[j]! j = ∑ card ∈ range c, ∑ i ∈ range (s.A.places / c), onPlaces parted card i *
      ((runs (fun is row => T s.first [is[0]!, row, is[1]!]) (s.A.rows c)[j]!
        (gatherWeights (s.A.gathers c)[j]!.1 (coef before[j]! 0) before[j]! 0 1 2)).map (· [card, i])).prod := by
    unfold onCubes
    refine sum_congr rfl fun card a => sum_congr rfl fun i b => congrArg (HMul.hMul _) ?_
    have hj : j < 3 := by simp at m; omega
    have e := (gathers_at h.fits hj).1
    have lt := cube_lt h.fits string s.side hj (placeAt_ok h.fits (mem_range.1 a) (mem_range.1 b) (0 : Values)).1
    rw [runs_prod (by rw [(on j hj).1, e]) (h.planes.cubes j m card (mem_range.1 a) i (mem_range.1 b)) lt
      (by rw [e]; exact Nat.mod_lt _ (cards_pos h.fits)), (on j hj).2 _ lt, e, (deal_ok h.fits string s.side hj).2.1]
  rw [sum_range_succ, sum_range_succ, sum_range_one, later 1 (by simp), later 2 (by simp), add_assoc]
  refine congrArg₂ _ ?_ (by simp [worth, unknowns.V, stacked_sizes, overAll, along, digits.V])
  simp only [onCubes, worth, unknowns.V, stacked_sizes, fine, overAll, sum_fine h.fits]
  refine sum_congr rfl fun card m0 => sum_congr rfl fun u m1 => sum_congr rfl fun o m2 => sum_congr rfl fun v m3 => sum_congr rfl fun i m4 => ?_
  simp only [mem_range] at m0 m1 m2 m3 m4
  obtain ⟨good, e, -⟩ := deal_ok h.fits string s.side (j := 0) (by omega)
  obtain ⟨a, b⟩ := dealt_in_order h.fits string s.side m0 m1 m2 m3 m4
  obtain ⟨_, _, _, ha, hb, hd, n⟩ := fine_ok h.fits
  have sign := h.planes.signs card m0 _ ((Run.below (Run.below (Run.below m1 m2) m3) m4).trans_eq (by rw [n, ← ha, ← hb, ← hd]))
  have lt := b ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  have := good.sizes
  dsimp only at *
  rw [← e] at sign m3 ⊢
  simp only [Run.Deal.share, a, b, Run.split_at m2]
  generalize (s.A.side string s.side).deal 0 = D at *
  have on : onAddress D.k before[0]! [card, v, i] = ∑ q ∈ range (D.k + 1), coef before[0]! 0 * eq before[0]! 2 q * if Run.inHalf D.k
      (block * v + block / c * card + i) q then 1 else 0 := (clip_lt _ (.cons m0 (.cons m3 (.cons m4 .nil)))).trans (by
    rw [onFirst, onFirst, onFirst, onNone]
    refine sum_congr rfl fun q m => ?_
    have le := Nat.le_of_lt_succ (mem_range.1 m)
    rw [clip_lt _ (.cons ((le.trans this.2.1).trans_lt (by decide)) (.cons lt .nil)), onFirst, onFirst, onNone,
      halves_eq (Nat.zero_lt_of_lt this.1) le lt])
  simp [along, digits.V, -mul_ite, -ite_mul] at sign on ⊢
  rw [sign, on]
  simp only [mul_sum, sum_mul, Reduced.eq.V, List.getElem!_eq_getElem?_getD]
  exact sum_congr rfl fun q _ => by split <;> ring
theorem overPlaces_owes {sides : List (Side.V × Reduced.V × List Reduced.V)}
    (held : ∀ p ∈ sides, Held k T p.1 ∧ p.2.2.length = 3 ∧ ∀ j < 3, OnCubes (p.1.A.gathers c)[j]!.1 p.2.2[j]!) :
    B.Owes (x · + (sides.map fun p => ∑ j ∈ range 3, onCubes p.1 p.2.1 p.2.2[j]! j).sum) (overPlaces.V k sides) fun _ y => y = x := by
  simp only [overPlaces.V, cubeHalves.V, V.define, weights_eq, eqFrom.V, eqArray_eq, lift_pure, pure_bind, List.mapM_pure, flatMapM_pure]
  rw [← List.flatMap_def, List.flatMap_congr (g := fun p => (placeSummands T p).map (·.1)) fun p m => by
    rw [show (p.1.A.gathers c).tail = _ from congrArg _ (gathers_eq (held p m).1.fits)]; rfl, ← List.map_flatMap]
  refine movesOnIndex x (on := Prod.snd) (List.map_flatMap (f := Prod.snd) (g := placeSummands T)).symm
    (List.rel_flatten (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p m => ?_))))
    (List.forall_mem_flatMap.2 fun p m => List.forall_mem_cons.2 ⟨.byCard le_rfl (by simp; decide),
    List.forall_mem_map.2 fun j _ => ?_⟩) (fun μ => ?_) fun o n len left => ?_
  · obtain ⟨h, -, on⟩ := held p m
    obtain ⟨_, _, _, ha, hb, hd, e⟩ := fine_ok h.fits
    exact .cons (sourced_signs h.fits h.planes (by rw [e, ← ha, ← hb, ← hd]; simp [fine, mul_assoc])) (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j u =>
      have lt : j < 3 := by simp at u; omega
      sourced_cubes h.fits h.planes u (pairs_sizes (by rw [(on j lt).1, (gathers_at h.fits lt).1])))))
  · simpa only [List.length_cons, runs_length, add_comm] using .byCard (by simp [Gather.runs]; omega) nofun
  · rw [sum_flatMap]
    exact congrArg (x μ + List.sum ·) (List.map_congr_left fun p m => placeSummands_worth (held p m).1 (held p m).2.2)
  obtain ⟨-, three, zip⟩ := chunks (g := placeSummands T) (fun _ _ => rfl) len
  rw [zip, List.forall_mem_flatMap] at left; rw [zip, sum_flatMap]
  refine B.bind (each (fun _ _ => _) (fun p m => ?_) _) fun _ _ e => B.pure e
  obtain ⟨held, three', on⟩ := held _ (List.of_mem_zip m).1
  obtain ⟨r0, r1, r2, e⟩ := List.length_eq_three.1 (three _ (List.of_mem_zip m).2)
  obtain ⟨b0, b1, b2, e'⟩ := List.length_eq_three.1 three'
  replace left := left p m
  obtain ⟨⟨s, parted, before⟩, own⟩ := p
  subst e e'
  obtain ⟨whole, pos⟩ := periods_ok held.fits
  have rows := rows_eq held.fits
  have inner (f : Reduced.V → F) l := each (l := l) (f := fun r _ => lift (V.addKnown (f r)) >>= fun _ => Pure.pure (.yield ()))
    (fun r _ => f r + 0) fun r _ => .step (B.shown · (f r)) .done
  refine .cast (.step (inner _ _) (.step (B.rows · _ _ _ _ _ _ _ held.byPlace rfl
    (Nat.mul_pos (by simp [rows]) pos) (by decide)) .done)) fun _ => ?_
  simp only [placeSummands, List.map, List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons, List.sum_cons, List.sum_nil, add_zero] at left ⊢
  obtain ⟨h0, h1, h2, -⟩ := left
  have known r : overAll (r.weights.map fun x => Arr.size.V x) (fun is => coef r 0 * (is.mapIdx (eq r)).prod * eq parted 0 is[0]! *
      eq parted 1 (digits.V (is.zip (r.weights.map fun x => Arr.size.V x)).tail)) =
      coef r 0 * atPoint r (along (r.weights.map Arr.size.V) (onPlaces parted)) := by
    simp only [atPoint, ← overAll_mul, along, onPlaces, mul_assoc]
  have part j (hj : j < 3) := (on j hj).1.trans (congrArg (·.1.parts) (gathers_at held.fits hj).1).symm
  have same : atPoint r2 = atPoint r1 := h2.same h1 rfl
  rw [rest_two (Left.shape h0).2, rest_cons (List.ne_nil_of_length_pos (by rw [h1.shape.2]; omega)),
    rest_cons (List.ne_nil_of_length_pos (by rw [h2.shape.2]; omega)), runs_rest (rows := (s.A.rows c).getLast!) (part 1 (by omega)) _ _ (by simp [rows]),
    runs_rest (rows := (s.A.rows c).getLast!) (part 2 (by omega)) _ _ (by simp [rows]), known, known, known, (Left.shape h0).1, h1.shape.1, h2.shape.1,
    atPoint_fine held.fits h0 h1 (T s.first [·, 1, ·]), same]
  have order (a a' b b' d d' : F) : a + a' + (b + b' + (d + d')) = a + (b + d) + (a' + (b' + d')) := by ring
  refine (order ..).trans (congrArg (HAdd.hAdd _) ?_)
  simp only [atPoint, h1.shape.1, overAll, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun card _ => ?_
  conv_lhs => rw [whole, sum_range_mul, ← whole]
  rw [sum_comm (s := range (List.getLast! _))]
  refine sum_congr rfl fun u m => ?_
  rw [sum_comm (s := range (List.getLast! _))]
  refine sum_congr rfl fun i m' => ?_
  rw [← sum_same (n := (s.A.rows c).getLast!) (a := 1) (by simp [rows]; omega) fun row => coef r0 1 * (_ * along _ (T s.first [·, row, ·]) _),
    ← sum_add_distrib]
  refine sum_congr rfl fun row m'' => ?_
  have zip : ((s.A.gathers c).zip ((s.A.rows c).zip [(b0, r0), (b1, r1), (b2, r2)])).tail =
      [((s.A.gathers c)[1]!, (s.A.rows c)[1]!, b1, r1), ((s.A.gathers c)[2]!, (s.A.rows c)[2]!, b2, r2)] := by
    conv_lhs => rw [gathers_eq held.fits]
    rw [rows]; rfl
  simp only [onFirst, onNone, mul_assoc (ite ..), box_in' _ (mem_range.1 m'') (mem_range.1 m), zip]
  rw [clip_lt _ (.cons (mem_range.1 m'') .nil)]
  simp [onFirst, onNone, along, digits.V, h1.periods held.fits (mem_range.1 m) (mem_range.1 m'), eqArr, -mul_ite, -ite_mul]
  ring

/-! ## All four -/
theorem regroup {used : List Matrix} (apart : used.Nodup) (f : Matrix → ℕ → MatrixTerm.V × Reduced.V → F) : ∀ {terms : List (MatrixTerm.V × Reduced.V)},
    (∀ p ∈ terms, p.1.A ∈ used ∧ p.1.a.shape[0]! ≤ 2) →
    (terms.map fun p => ∑ s ∈ range p.1.a.shape[0]!, f p.1.A s p).sum = ((sidesOf.V used terms).map fun s => (s.terms.map (f s.A s.side)).sum).sum := by
  intro terms h
  have : ∀ s : Side.V, (if !s.terms.isEmpty then (s.terms.map (f s.A s.side)).sum else 0) = (s.terms.map (f s.A s.side)).sum := fun s => by
    cases s.terms <;> rfl
  simp only [sidesOf.V, sum_filter_map _ (fun s : Side.V => !s.terms.isEmpty), this, sum_flatMap, List.map_map, Function.comp_def]
  simp only [sum_filter_map, List.map, List.sum_cons, List.sum_nil, add_zero, ← List.sum_map_add]
  induction terms with
  | nil => simp
  | cons p terms ih =>
    simp only [List.map, List.sum_cons, List.sum_map_add (f := fun _ => _ + _), ih fun p m => h p (.tail _ m)]
    refine congrArg (· + _) ?_
    obtain ⟨m, le⟩ := h p (.head _)
    obtain ⟨i, lt, e⟩ := List.getElem_of_mem m
    rw [sum_hit (n := i) (by simpa) fun j hj ne => by
      have : p.1.A ≠ used[j]'(by simpa using hj) := fun u => ne (apart.getElem_inj_iff.1 (u.symm.trans e.symm))
      simp [this]]
    simp only [List.getElem_zipIdx, e]
    generalize p.1.a.shape[0]! = n at le
    interval_cases n <;> simp [sum_range_succ]
include ks in
/-- **All deferred terms come to the planes.** -/
theorem toPlanes_owes {used : List Matrix} {terms : List MatrixTerm.V} (apart : used.Nodup) (listed : ∀ t ∈ terms, t.A ∈ used ∧ t.a.shape[0]! ≤ 2)
    (held : ∀ q ∈ used.zipIdx, ∀ side < 2, ∀ l, Held k T ⟨q.1, side, 8 * q.2 + 4 * side, l⟩) :
    B.Owes (fun μ => x μ + (terms.map fun t => t.A.term string c (signs.boxed μ) t.a.shape[0]! t.a t.W).sum)
      (toPlanes.V k used terms signs) fun _ y => y = x := by
  refine B.bind (overSyndromes_owes B x ks fun t m => ?_) ?_
  · obtain ⟨i, lt, e⟩ := List.getElem_of_mem (listed t m).1
    exact (held (t.A, i) (by simp [List.mem_zipIdx_iff_getElem?, lt, e]) 0 two_pos []).fits
  rintro left _ ⟨on, rfl⟩
  have sides s (m : s ∈ sidesOf.V used (terms.zip left)) : Held k T s ∧ OnBlocks s.A s.terms[0]!.2 ∧
      ∀ p ∈ s.terms, column s.A c string s.side (eq p.2) = column s.A c string s.side (eq s.terms[0]!.2) := by
    obtain ⟨m, ne⟩ := List.mem_filter.1 m
    obtain ⟨q, a, m⟩ := List.mem_flatMap.1 m
    obtain ⟨side, b, e⟩ := List.mem_map.1 m
    have all p (m : p ∈ s.terms) : p ∈ terms.zip left ∧ p.1.A = s.A := by subst e; simp at m; exact ⟨m.1, m.2.1⟩
    have first := all s.terms[0]! (by cases e : s.terms <;> simp [e] at ne ⊢)
    exact ⟨e ▸ held q a side (by simp at b; omega) _, first.2 ▸ (on _ first.1).1,
      fun p m => (all p m).2 ▸ (on p (all p m).1).2 _ first.1 ((all p m).2.trans first.2.symm) _⟩
  refine B.bind (B.cast (overSigns_owes B x ks fun s m => (sides s m).1.fits) fun μ => congrArg (HAdd.hAdd _) ?_) ?_
  · rw [regroup apart (fun A s p => onSide (signs.boxed μ) A s p.2 (coef p.2 1 * p.1.a [s, ·, ·])) fun p m => listed _ (List.of_mem_zip m).1]
    refine congrArg _ (List.map_congr_left fun s m => ?_)
    rw [List.map_congr_left fun p a => by rw [onSide, (sides s m).2.2 p a]]
    simp only [onSide, weightOf, ← List.sum_map_mul_right]
    generalize eq s.terms[0]!.2 = y
    induction s.terms with
    | nil => simp
    | cons p l ih => simp only [List.map, List.sum_cons, ih, sum_add_distrib]
  rintro parted _ rfl
  refine B.bind (overFirstSums_owes B x fun p m => (sides _ (List.of_mem_zip m).1).imp_right (·.1)) ?_
  rintro before _ ⟨on, rfl⟩
  have zip : ∀ (a : List Side.V) (b : List Reduced.V) (d : List (List Reduced.V)), a.zip (b.zip d) = ((a.zip b).zip d).map fun p => (p.1.1, p.1.2, p.2) := by
    intro a; induction a <;> rintro (_ | _) (_ | _) <;> simp [*]
  rw [zip]
  exact B.bind (B.cast (overPlaces_owes B x (List.forall_mem_map.2 fun p m =>
    ⟨(sides _ (List.of_mem_zip (List.of_mem_zip m).1).1).1, on p m⟩)) fun _ => by rw [List.map_map]; rfl) fun _ _ e => e ▸ B.close _
end Readable.IndexEnd
