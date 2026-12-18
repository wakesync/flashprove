-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Vacancies of an oracle, for soundness and completeness alike. -/
import Mixed.VacantLuck
import Direct.CommitSteps
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open Finset Model Format
attribute [local irreducible] prime
variable [Setting] [M : Mixed] {weight : String → Atom.V} {oracle : ℕ}
local notation "c" => cardCount
variable (weight oracle) in
def vacanciesOf : List Vacancy := (vacancies.V weight).filter (·.1.reads = [oracle])
def vacantLimbs (own : List Vacancy) (bits : Atom.V) (θ : Tabs F) (k n l : ℕ) : F := vacantAt bits θ own[k]!.2.1 own[k]!.2.2 * own[k]!.1.limb θ n l
/-- **The tensors of kinds that aren't there are 0.** -/
def Vacates (own : List Vacancy) (bits : Atom.V) (θ : Tabs F) : Prop :=
  ∀ q ∈ own, ∀ n < volume q.1.axes, ∀ l < 4, vacantAt bits θ q.2.1 q.2.2 * q.1.limb θ n l = 0
structure Tenanted (weight : String → Atom.V) : Prop where
  bits : ∃ o, (weight "all/tenants").Weight o
  each : ∀ q ∈ vacancies.V weight, (∃ o, q.1.Weight o) ∧ q.2.1 < M.cards * (Atom.rowsOnCard.V (weight "all/tenants")).1 ∧ q.2.2 < 2
theorem Tenanted.own (h : Tenanted weight) {q} (m : q ∈ vacanciesOf weight oracle) : q.1.Weight oracle := by
  obtain ⟨m, e⟩ := List.mem_filter.1 m; obtain ⟨o, w⟩ := (h.each q m).1
  obtain rfl : o = oracle := by simpa [w.reads] using e
  exact w
theorem Tenanted.naught (h : Tenanted weight) (cards : c = M.cards) {θ} : let own := vacanciesOf weight oracle; let bits := weight "all/tenants"
    Naught (own.map (Atom.rowsOnCard.V ·.1)) (vacantLimbs own bits θ) ↔ Vacates own bits θ := by
  intro own bits
  rw [Vacates, List.forall_mem_iff_forall_getElem, Naught, List.length_map]
  refine forall_congr' fun k => forall_congr' fun lt => ?_
  obtain ⟨rows, _, e, d⟩ := (h.own (List.getElem_mem lt)).kind
  have : volume own[k].1.axes = c * (Atom.rowsOnCard.V own[k].1).1 * (Atom.rowsOnCard.V own[k].1).2 := by
    simp only [Atom.rowsOnCard.V]; rw [e, cards]; dsimp only
    erw [Nat.mul_div_cancel' d]; rw [volume, volume, volume, ← List.prod_append, ← List.map_append, List.take_append_drop]
  simp [this, vacantLimbs, lt]
variable [Walk] {I I' : Order} {d : Descent.V} {w : W} {r : Rider}
theorem adds_claimedRows {o part n m v} {a b : ArrV} (ha : a.shape = [c, n]) (hb : b.shape = [m]) : Adds I (claimRows.V o part a b v) fun θ =>
    ∑ card ∈ range c, ∑ i ∈ range n, ∑ j ∈ range m, a [card, i] * b [j] * limbed v (θ o) part (m * (n * card + i) + j) := fun d w r s => by
  unfold claimRows.V; goes
  cases u : d.commitments[o]?; · exact .fail
  exact Adds.lift (I := I) (fun _ _ _ => s.2.1.1 o _ u _ _ _ _ _ _ _ ha hb) _ _ r s
theorem goes_joinVacancies {lucky} (Φ : Floor I' lucky) (h : Tenanted weight) (cards : c = M.cards) (takes : Taking I' d)
    (none : vacanciesOf weight oracle = [] → ∀ K w r, I K w r → I' K w r) : let own := vacanciesOf weight oracle; let sizes := own.map (Atom.rowsOnCard.V ·.1)
    (∀ K w r, I K w r → go (fromP (drawFolds.V sizes)) w fun (y : Folds) w' => y.Sized sizes ∧
      I' K w' fun θ => r θ + y.of (vacantLimbs own (weight "all/tenants") θ)) → StandsOn I d w r →
    Goes (joinVacancies.V weight oracle) d w fun _ d' w' => d.Like d' ∧ StandsOn I' d' w' r := by
  intro own sizes draw s
  unfold joinVacancies.V; dsimp only; rw [← vacanciesOf, ← cards]
  refine .ite (fun e => .pure ⟨.refl, s.1, takes, none (List.isEmpty_iff.1 e) _ _ _ s.2.2⟩) fun _ => ?_
  refine .bind (.lift (Walk.mono (draw _ _ _ s.2.2) fun ⟨A, B, folds⟩ w ⟨⟨size, sized⟩, i⟩ => ?_))
  have len : folds.length = own.length := by simpa [sizes] using sized.length_eq.symm
  replace size : B.shape = [own.length] := by simpa [sizes] using size
  generalize hb : weight "all/tenants" = bits at i ⊢
  let X (k : ℕ) θ := Fold.of folds[k]! fun n => limbsUnder A (own[k]!.1.limb θ n); let Y (k : ℕ) θ := vacantAt bits θ own[k]!.2.1 own[k]!.2.2
  refine .bind (.lift (Walk.mono (Φ.move (J := Unit) (r := fun θ => r θ + d.owed θ) [] 0 (by simp) (same_rider i fun θ => congrArg _ ?_))
    fun _ _ k => .bind (.lift (Walk.mono k fun x w ⟨_, _, _, i⟩ => ?_))))
  · simp [Folds.of, len, size, Summand.V.total, stacked, vacancyOperands, List.replicate, List.mapIdx_cons, -List.getElem!_eq_getElem?_getD]
    refine sum_congr rfl fun k _ => congrArg _ ?_
    rw [mul_comm, ← Fold.of_mul]; simp only [limbsUnder, vacantLimbs, mul_sum, mul_left_comm]; rfl
  obtain ⟨_, _ | ⟨u, _ | _⟩, _⟩ := x <;> try exact .fail
  let a k := Reduced.coef.V u 0 * Reduced.eq.V u 0 k; let b k := Reduced.coef.V u 1 * Reduced.eq.V u 0 k
  let value θ j := inUnitsOf 0 (bits.limb θ j)
  let rest θ := ∑ k ∈ range own.length, ((2 * own[k]!.2.2 - 1 : ℤ) : F) * b k * value θ own[k]!.2.1
  have at' (k : ℕ) (lt : k < own.length) := h.each own[k]! (by simpa [lt] using List.mem_of_mem_filter (List.getElem_mem lt))
  refine (Adds.forIn (I := I') (fun q θ => a q.2 * X q.2 θ + if q.1.1.2.2 = 0 then b q.2 else 0) (fun q m d w r s => ?_) d w
    (fun θ => r θ + rest θ) ⟨s.1, takes, same_rider i fun θ => ?_⟩).then fun _ d w ⟨l, s⟩ => ?_
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
    obtain ⟨lt, lt'⟩ : q.2 < own.length ∧ q.2 < folds.length := by simpa using lt
    have g := h.own (List.getElem_mem lt); obtain ⟨_, _, k, -⟩ := g.kind
    rw [← e, List.getElem_zip] at s ⊢; dsimp only at s ⊢; erw [k]; dsimp only
    refine (adds_claimedRows (I := I') rfl rfl d w (fun θ => r θ + if own[q.2].2.2 = 0 then b q.2 else 0) (s.congr fun θ => ?_)).then fun _ d w ⟨l, s⟩ => ?_
    · rw [← add_assoc, add_right_comm]; refine congrArg _ ?_
      simp only [X, a, Fold.of, lt, lt', getElem!_pos, mul_sum, limbed, limbsUnder, Option.elim, Atom.V.limb, g.reads, onFirst, onNone, List.headD]
      iterate 4 refine sum_congr rfl fun _ _ => ?_
      ring
    refine .ite (fun e => (Adds.lift (I := I') (x := fun _ => b q.2) (fun _ _ _ => Φ.known) d w r (by simpa [show own[q.2].2.2 = 0 from e] using s)).then
      fun _ _ _ k => .pure ⟨rfl, l.trans k.1, k.2⟩) fun e => .pure ⟨rfl, l, by simpa [show ¬own[q.2].2.2 = 0 from e] using s⟩
  · rw [add_right_comm]; refine congrArg (· + _) ?_
    beta_reduce
    rw [add_assoc, show ∀ (l : List (Vacancy × Fold)) (g : _ → F), (l.zipIdx.map g).sum = ∑ k ∈ range l.length, g (l[k]!, k) from fun l g => by
      rw [← Sumcheck.sum_mapIdx l fun k x => g (x, k), List.mapIdx_eq_zipIdx_map], List.length_zip]
    erw [len, min_self, ← sum_add_distrib]; refine congrArg _ ?_
    simp [Summand.V.rest, size, stacked, vacancyOperands, List.replicate, List.mapIdx_cons, mul_sum, ← sum_add_distrib, -List.getElem!_eq_getElem?_getD]
    refine sum_congr rfl fun k m => ?_
    have lt := mem_range.1 m
    have e : (own.zip folds)[k]! = (own[k]!, folds[k]!) := by simp [lt, len]
    rw [e]; simp only [vacantAt]
    obtain s | s : own[k]!.2.2 = 0 ∨ own[k]!.2.2 = 1 := by have := (at' k lt).2.2; omega
    all_goals erw [s]; simp only [a, b, X, value, own, Reduced.coef.V]; simp [-List.getElem!_eq_getElem?_getD]; ring
  obtain ⟨o, g⟩ := hb ▸ h.bits; obtain ⟨_, _, k, -⟩ := g.kind
  rw [k]; dsimp only
  have fixed (xs) : ∃ y : LeafV, constants.V xs = pure y ∧ ∀ i (h : i < xs.length), y [i] = xs[i] := ⟨_, rfl, fun _ => Sumcheck.constantsF_at xs⟩
  have defined (n) (f : ℕ → F) : ∃ y : LeafV, V.define ⟨[n], onFirst fun i => onNone (f i)⟩ = pure y ∧ ∀ i < n, y [i] = f i :=
    ⟨_, rfl, fun _ => Sumcheck.held_one f⟩
  obtain ⟨U, e, unit⟩ := fixed ((List.range 4).map fun l => fraction (2 ^ (64 * l)) (2 ^ 133)); rw [e]
  obtain ⟨y, e, on⟩ := defined (c * (Atom.rowsOnCard.V bits).1) fun j => (own.mapIdx fun k x =>
    (((2 * x.2.2 - 1 : ℤ) : F) * if j = x.2.1 then 1 else 0) * Reduced.coef.V u 1 * Reduced.eq.V u 0 k).sum
  erw [e]
  refine .bind (.liftPure (.bind (.liftPure ((adds_claimedRows (I := I') rfl rfl d w r (s.congr fun θ => congrArg _ ?_)).mono fun _ _ _ q => ⟨l.trans q.1, q.2⟩))))
  replace unit n : limbed (some ⟨U.shape, U.entry⟩) (θ o) bits.part n = value θ n := by
    simp only [limbed, Option.elim, value, inUnitsOf]
    exact sum_congr rfl fun l m => by rw [unit l (by simpa using m)]; simp [Atom.V.limb, g.reads]
  simp only [unit, sum_range_one, onFirst, onNone, mul_one, one_mul, add_zero]
  rw [← KL.sum_range_mul (fun j => y [j] * value θ j), sum_congr rfl fun j m => by rw [on j (mem_range.1 m)]]
  simp only [Sumcheck.sum_mapIdx, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun k m => ?_
  simp [hb ▸ cards ▸ (at' k (mem_range.1 m)).2.1, b, mul_assoc, -List.getElem!_eq_getElem?_getD]
end Readable.Direct
