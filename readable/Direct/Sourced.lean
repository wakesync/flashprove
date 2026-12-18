-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The operands of the bare moves follow from their sources. -/
import Direct.Twins.Index
import Direct.Luck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Sumcheck
variable [Setting] {n : ℕ} {shape : List ℕ} {ops : List Values}
local notation "c" => Setting.parameters.cards
theorem flatMapM_pure {α β} (f : α → List β) : ∀ l : List α, l.flatMapM (fun a => (pure (f a) : V _)) = pure (l.flatMap f)
  | [] => rfl
  | a :: l => by rw [List.flatMapM_cons, flatMapM_pure f l]; rfl
theorem vector_at {y i} (h : i < y.1) : vector y [i] = y.2 i := clip_lt _ (by simpa)
theorem coinsIn_vector (r) : (coinsIn (vector (coinVector.V r))).map (·.val 0) = r.map (·.val 0) :=
  List.ext_getElem (by simp [coinsIn, vector, ArrV.held, coinVector.V]) fun i _ m => by
    simp only [coinsIn, List.getElem_map, List.getElem_range]
    rw [List.length_map] at m; rw [vector_at m]
    simp only [coinVector.V, List.mapIdx_eq_ofFn, List.sum_ofFn]
    rw [Fintype.sum_eq_single ⟨i, by simpa⟩ fun j ne => mul_eq_zero_of_left (if_neg fun e => ne (Fin.ext e.symm)) _]; simp
theorem sourced {known y} (len : ops.length = (openOperands y.1 (y.2.map vector)).length)
    (h : ∀ l, InBox l shape → ops.map (· l) = (openOperands y.1 (y.2.map vector)).map (· l)) : Sourced (unknowns.V n shape known, ops) y :=
  ⟨rfl, List.forall₂_iff_get.2 ⟨len, fun i a _ l m => by
    have := List.getElem_of_eq (h l (stacked_sizes shape ▸ m)) (i := i) (by simpa); rwa [List.getElem_map, List.getElem_map] at this⟩⟩
theorem sourced_factors {known file high U bits sigma m i p} (e : (inHalves (digitFactors file high U bits sigma) m)[i]! = p) :
    Sourced (unknowns.V n shape known, [p.1, p.2]) ([0, i, file, high, U, m] ++ bits, [coinVector.V sigma]) := sourced rfl fun _ _ => by
  rw [← e, show digitFactors file high U bits sigma = digitFactors file high U bits (coinsIn (vector (coinVector.V sigma))) by
    simp only [digitFactors, eqAtV_eqF, List.map_take, List.map_drop, coinsIn_vector]]; rfl
omit [Setting] in
theorem in_run : ∀ {l : List ℕ} {row}, row < l.sum → ∃ i < l.length, ∃ v < l[i]!, row = (l.take i).sum + v
  | a :: l, row, h => if u : row < a then ⟨0, by simp, row, u, by simp⟩ else
    let ⟨i, x, v, y, e⟩ := in_run (l := l) (row := row - a) (by simp at h; omega); ⟨i + 1, by simpa, v, y, by simp; omega⟩
theorem _root_.Readable.Gather.Spells.same {g : Gather} {first} {x y : ℕ → F} {value cell part} (a : g.Spells first x value cell part)
    (b : g.Spells first y value cell part) (row) (h : row < g.planes) : x (first + row) = y (first + row) := by
  obtain ⟨_ | i, lt, v, m, rfl⟩ := in_run h
  · simpa using (a.1 v m).trans (b.1 v m).symm
  rw [← add_assoc]
  rcases (show i ≤ g.bits.length by simp [Gather.runs] at lt; omega).lt_or_eq with u | rfl
  · replace m : v < 2 ^ g.bits[i]! := by simpa [Gather.runs, u, List.getElem?_append_left] using m
    rw [a.2 i u v m, b.2 i u v m]
  · replace m : v < g.parts := by simpa [Gather.runs] using m
    rw [show g.runs.take _ = g.runs.dropLast by simp [List.dropLast_eq_take, Gather.runs], a.3 v m, b.3 v m]
theorem runs_vector {x y : List ℕ → ℕ → F} {is} : ∀ {ws : List ArrV} {first}, (∀ row < ((pairs ws).map (·.1)).sum, x is (first + row) = y is (first + row)) →
    (runs x first ws).map (· is) = (runs y first ((pairs ws).map vector)).map (· is)
  | [], _, _ => rfl
  | w :: ws, first, h => by
    have := runs_vector (x := x) (y := y) (is := is) (ws := ws) (first := first + Arr.size.V w) fun row m => by rw [add_assoc, h _ (by simpa [pairs] using m)]
    have e : Arr.size.V (vector (Arr.size.V w, (w [·]))) = Arr.size.V w := mul_one _
    simp only [runs, pairs, List.map_cons, starts_cons, List.zip_cons_cons, e] at this ⊢
    exact congrArg₂ _ (sum_congr rfl fun v m => by
      rw [vector_at (mem_range.1 m), h v ((mem_range.1 m).trans_le (by simp [pairs]))]) this
variable {s : Side.V} {T : ℕ → Values} {j : ℕ} {r : Reduced.V} {ws : List ArrV} (fits : s.A.Fits c) (planes : s.A.PlanesOf Setting.string c s.side T)
include fits planes
theorem source_eq (kind) (pos : kind ≠ 0) : let y := Side.source.V s kind j c r ws; ∃ (U : ℕ → Values) (on : ℕ → ℕ → F), s.A.PlanesOf Setting.string c s.side U ∧
    (∀ card < c, ∀ i < s.A.places / c, onPlaces r card i = on card i) ∧ openOperands y.1 (y.2.map vector) = let ws := (pairs ws).map vector
    if kind = 1 then (fun is => firstSums s.A c Setting.string s.side j on is[0]! is[1]! is[2]!) ::
      runs (fun is row => if is[1]! < (s.A.gathers c)[j]!.1.cells then U (1 + j) [is[0]!, row, 16 * is[1]! + is[2]!] else 0) 0 ws
    else if kind = 2 then [along (fine s.A) on, along (fine s.A) (U 0 [·, 1, ·])]
    else along [c, s.A.places / c] on :: runs (fun is row => U 0 [is[0]!, row, is[1]!]) (s.A.rows c)[j]! ws := by
  obtain ⟨⟨_, d, _, _, _⟩, _, _, _⟩ := s
  obtain ⟨_, _, _, rfl⟩ := List.length_eq_three.1 (show d.length = 3 from fits.2.1)
  obtain _ | kind := kind; · cases pos rfl
  exact ⟨_, _, Classical.epsilon_spec ⟨T, planes⟩, fun _ a _ b => by rw [vector_at a, vector_at b]; rfl, rfl⟩
theorem sourced_sums (lt : j < 3) (size : (pairs ws).map (·.1) = (s.A.gathers c)[j]!.2.runs) {room} : Sourced (unknowns.V n [c, room, 16] [],
    (fun is => firstSums s.A c Setting.string s.side j (onPlaces r) is[0]! is[1]! is[2]!) ::
      runs (fun is row => if is[1]! < (s.A.gathers c)[j]!.1.cells then T (1 + j) [is[0]!, row, 16 * is[1]! + is[2]!] else 0) 0 ws) (Side.source.V s 1 j c r ws) := by
  obtain ⟨U, on, same, a, e⟩ := source_eq (j := j) (r := r) (ws := ws) fits planes 1 nofun
  refine sourced (by simp [e, runs, pairs]) ?_
  rintro _ (_ | ⟨x, _ | ⟨-, _ | ⟨z, ⟨⟩⟩⟩⟩)
  rw [e]; refine congrArg₂ List.cons (sum_congr rfl fun _ u => sum_congr rfl fun _ v => by rw [a _ (mem_range.1 u) _ (mem_range.1 v)]) (runs_vector fun row m => ite_congr rfl (fun y => ?_) fun _ => rfl)
  rw [size] at m
  exact (le_or_gt _ _).elim (fun q => (planes.mixes j lt _ x _ y _ z q).same (same.mixes j lt _ x _ y _ z q) row m)
    fun q => (planes.blank j lt _ x _ y _ z q _ (by rwa [zero_add])).trans (same.blank j lt _ x _ y _ z q _ (by rwa [zero_add])).symm
theorem sourced_cubes (m : j ∈ [1, 2]) (size : (pairs ws).map (·.1) = (s.A.gathers c)[j]!.1.runs) : Sourced (unknowns.V n [c, s.A.places / c] [],
    along [c, s.A.places / c] (onPlaces r) :: runs (fun is row => T 0 [is[0]!, row, is[1]!]) (s.A.rows c)[j]! ws) (Side.source.V s 3 j c r ws) := by
  obtain ⟨U, on, same, a, e⟩ := source_eq (j := j) (r := r) (ws := ws) fits planes 3 nofun
  refine sourced (by simp [e, runs, pairs]) ?_
  rintro _ (_ | ⟨x, _ | ⟨y, ⟨⟩⟩⟩)
  rw [e]; exact congrArg₂ List.cons (a _ x _ (by simpa [digits.V] using y)) (runs_vector fun row u => (planes.cubes j m _ x _ y).same (same.cubes j m _ x _ y) row (by rwa [size] at u))
theorem sourced_signs {known} (size : (fine s.A).tail.prod = s.A.places / c) : Sourced (unknowns.V n (fine s.A) known,
    [along (fine s.A) (onPlaces r), along (fine s.A) (T 0 [·, 1, ·])]) (Side.source.V s 2 0 c r []) := by
  obtain ⟨U, on, same, a, e⟩ := source_eq (j := 0) (r := r) (ws := []) fits planes 2 nofun
  refine sourced (by simp [e]) ?_
  rintro _ (_ | ⟨x, y⟩)
  have := (digitsV_lt y).trans_eq size
  rw [e]; exact congrArg₂ (fun a b => [a, b]) (a _ x _ this) ((planes.signs _ x _ this).trans (same.signs _ x _ this).symm)
end Readable.IndexEnd
