-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a bare move notes is right. -/
import Direct.BooksMove
import Direct.Sourced
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.IndexEnd
open KL Finset Direct Sumcheck
variable [Setting] {l l' : List Summand.V} {src : List SourceV} {ops : List (List Values)} {o : Outcome.V}
def knownOf (s : Summand.V) : List ArrV := s.known.map fun q => ArrV.held ⟨s.sizes q.1, q.2⟩
def noted (l : List Summand.V) (src : List SourceV) (o : Outcome.V) : VouchedV :=
  ⟨(l.zip src).map fun q => q.2.1 :: q.1.dims.map (·.size) :: q.1.known.map (·.1),
    [vector (coinVector.V o.point)] :: (l.zip src).map fun q => knownOf q.1 ++ q.2.2.map vector, (o.messages ++ [o.values]).map (·.toArrV)⟩
theorem moveOpenly_eq : moveOpenly.V l (pure src) = move.V l none true 1 >>= fun o =>
    if classed then lift (V.require (decide (o.values.shape = [padsOf.V l]))) >>= fun _ => lift (V.vouch (noted l src o)) >>= fun _ => pure o else pure o := by
  simp only [moveOpenly.V, V.define, lift_pure, pure_bind, List.mapM_pure, noted, List.map_cons, List.map_map, Function.comp_def, List.map_append, knownOf]; rfl
def strip (s : Summand.V) : Summand.V := { s with known := s.known.map (·.1, 0) }
theorem bareEntry_congr {n Y Y' ρ} (e : l.map strip = l'.map strip) (h : ∀ i < l.length, l[i]!.factor = l'[i]!.factor ∧
    ∀ j < l[i]!.unknown.length, ∀ ρ, l[i]!.operand ρ (Y i) j = l'[i]!.operand ρ (Y' i) j) :
    bareEntry (degrees.V n l true) l Y ρ = bareEntry (degrees.V n l' true) l' Y' ρ := by
  have d (l : List Summand.V) : degrees.V n (l.map strip) true = degrees.V n l true := by
    have this s : Summand.degreeAt.V (strip s) = Summand.degreeAt.V s := by unfold Summand.degreeAt.V Summand.operands.V strip; simp only [List.map_map]; rfl
    simp [degrees.V, Summand.lastDegree.V, List.flatMap_map, Function.comp_def, this]; rfl
  have p (l : List Summand.V) i : padsOf.V ((l.map strip).take i) = padsOf.V (l.take i) := by rw [← List.map_take, padsOf.V, List.filter_map, List.map_map]; rfl
  have len : l'.length = l.length := by simpa using congrArg List.length e.symm
  have at' i (m : i ∈ range l.length) : strip l'[i]! = strip l[i]! := by
    have m := mem_range.1 m; simpa [m, len] using (List.getElem_of_eq e (i := i) (by simpa)).symm
  funext a i
  simp only [bareEntry, ← d l', ← p l', ← e, d, p, len, sum_filter, Summand.V.product]
  congr 1
  · congr; funext x; congr; funext ρ
    refine sum_congr rfl fun k m => ?_
    rw [← (h k (mem_range.1 m)).1, show l'[k]!.unknown = l[k]!.unknown from congrArg (·.unknown) (at' k m)]
    exact congrArg _ (prod_congr rfl fun j u => by rw [(h k (mem_range.1 m)).2 j (mem_range.1 u)])
  · refine sum_congr rfl fun k m => ?_
    rw [show Summand.masked.V l'[k]! = Summand.masked.V l[k]! from (congrArg Summand.masked.V (at' k m) :), show l'[k]!.unknown = l[k]!.unknown from congrArg (·.unknown) (at' k m)]
    exact congrArg (ite _ · _) (sum_congr rfl fun j u => by rw [(h k (mem_range.1 m)).2 j (mem_range.1 u)])
theorem noted_entry (used : List.Forall₂ (Used · ·.length) l ops) (source : List.Forall₂ Sourced (l.zip ops) src) :
    (noted l src o).entry = bareEntry (degrees.V (roundsOf l 1) (Sumcheck.placed l 1) true) (Sumcheck.placed l 1) (fun n i => (ops[n]!)[i]!) (pointOf o.point) := by
  have len := used.length_eq; have len' : src.length = l.length := by simpa [len] using source.length_eq.symm
  let f (q : Summand.V × SourceV) := (({ q.1 with known := q.1.known.map fun y => (y.1, clip (tops (q.1.sizes y.1)) y.2) } : Summand.V), openOperands q.2.1 (q.2.2.map vector))
  have at' i (m : i < l.length) : Used l[i]! ops[i]!.length ∧ Sourced (l[i]!, ops[i]!) src[i]! :=
    ⟨at_both used m, by simpa [m, ← len] using at_both source (n := i) (by simpa [← len])⟩
  have all : (noted l src o).numbers.zipWith openSummand (noted l src o).read.tail = (List.range l.length).map fun i => f (l[i]!, src[i]!) := by
    refine List.ext_getElem (by simp [noted, len']) fun i _ m => ?_
    replace m : i < l.length := by simpa using m
    obtain ⟨u, card, v⟩ := at' i m
    simp only [noted, List.tail_cons, List.getElem_zipWith, List.getElem_map, List.getElem_zip, List.getElem_range, ← getElem!_pos l i m, ← getElem!_pos src i (len' ▸ m)]
    rw [v.length_eq] at u; generalize l[i]! = s at *
    have : (knownOf s ++ src[i]!.2.map vector).drop s.known.length = _ := List.drop_left' (List.length_map _)
    simp only [openSummand, List.length_cons, List.length_map, Nat.add_sub_cancel, add_assoc, this, List.getElem!_cons_zero, List.getElem!_cons_succ, List.drop_succ_cons, List.drop_zero, f]
    rw [List.map_append, ← List.append_nil (List.map Prod.fst _), List.zip_append (by simp [knownOf])]
    generalize List.length _ = n at u ⊢
    cases u; · cases card
    simp [unknowns.V, stacked_sizes, knownOf, List.zip_map', ArrV.held]
  have rounds : (((List.range l.length).map fun i => f (l[i]!, src[i]!)).map (Summand.rounds.V ·.1)).foldl max 1 = roundsOf l 1 := by
    conv_rhs => rw [← range_get l, roundsOf, List.map_map]
    rw [List.map_map]; rfl
  rw [VouchedV.entry, all, rounds, show pointOf (coinsIn ((noted l src o).read[0]!)[0]!) = pointOf o.point from funext fun _ => congrArg (List.getD · _ _) (coinsIn_vector _)]
  have size i (m : i < l.length) : (Summand.placed.V l[i]! (roundsOf l 1)).sizes = l[i]!.sizes := funext fun _ => List.map_congr_left fun a _ => by
    have (l : List Dim) : l[a]!.size = (l.map (·.size))[a]! := by by_cases h : a < l.length <;> simp [h]; rfl
    rw [this, this, (at' i m).1.sizes]
  refine (bareEntry_congr ?_ fun i m => ?_).symm
  · conv_lhs => rw [Sumcheck.placed]; arg 2; arg 2; rw [← range_get l]
    simp only [List.map_map]
    exact List.map_congr_left fun i m => by simp [Summand.placed.V, f, strip, show l[i]!.byCard from (at' i (List.mem_range.1 m)).2.1, -List.getElem!_eq_getElem?_getD]
  replace m : i < l.length := by simpa [Sumcheck.placed] using m
  obtain ⟨u, card, v⟩ := at' i m; replace size := size i m
  rw [placed_at m, List.map_map, getElem!_pos (List.map ..) i (by simpa), getElem!_pos (List.map ..) i (by simpa)]
  simp only [List.getElem_map, List.getElem_range, Function.comp, f, Summand.placed.V, show l[i]!.byCard from card, if_true] at size ⊢
  refine ⟨funext₂ fun ρ n => congrArg (fun l => _ * ite _ _ (List.prod l)) ?_,
    fun j lt ρ => Direct.overAll_congr fun is b => congrArg (· * _) ?_⟩
  · rw [List.map_map]; exact List.map_congr_left fun q _ => Direct.overAll_congr fun is b => congrArg (· * _) (clip_lt _ (size ▸ b)).symm
  · rw [size, u.form.1] at b; rw [u.form.1, List.length_replicate] at lt
    refine at_both v lt is ?_
    rw [getElem!_pos (List.replicate ..) j (by simpa using lt), List.getElem_replicate] at b
    conv => arg 2; rw [← range_get l[i]!.dims, List.map_map]
    exact b
end Readable.IndexEnd
