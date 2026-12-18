-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The terms of a late claim, with spelled residues. -/
import Floats.Identity
import Floats.Lay
import Floats.Rides
import Direct.HonestFloor
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
variable [Judge] [Walk] {Φ : Vault} {d : Descent.V} {x : LateSum.V} {u : LeafV × LeafV}
/-- What the closing leaves. -/
def _root_.Readable.LateSum.V.Left (x : LateSum.V) (ids : ℕ × ℕ) (y : List Page.V × List Ride × List ((ℕ → F) × (ℕ → F))) : Prop :=
  (∀ p ∈ y.1, p.Made ∧ p.q = x.q) ∧ y.1.map (·.table.id) <+: [ids.1, ids.2] ∧ (∀ r ∈ y.2.1, r.Fine x.named x.ids) ∧ y.2.2.length = x.cells.length
omit [Setting] [Judge] [Walk] in
theorem sum_zipped {α β} {R : α → β → Prop} {l m} (h : List.Forall₂ R l m) {f : α × β → F} {g : α → F} (κ : F)
    (e : ∀ a ∈ l, ∀ b, R a b → f (a, b) = κ * g a) : ((l.zip m).map f).sum = κ * (l.map g).sum := by
  induction h with
  | nil => simp
  | cons p _ ih => simp [e _ (.head _) _ p, ih fun a m => e a (.tail _ m), mul_add]
theorem pending_eq (fine : x.Fine) {κ θ} {e : ℕ → F} {l : Cells} (h : List.Forall₂ (fun a z => (∀ i < a.1.shape.prod, z.1 i = κ * e (a.1.res i)) ∧
    ∀ j < a.2.1.shape.prod, z.2 j = e (a.2.1.res j)) x.cells l) : x.pending l θ = κ * x.onCells e (x.read θ) := by
  have swap {α} (s : Finset ℕ) (l : List α) (f : ℕ → α → F) : ∑ j ∈ s, (l.map (f j)).sum = (l.map fun y => ∑ j ∈ s, f j y).sum := by
    induction l <;> simp [sum_add_distrib, *]
  have same := fine.cells; unfold LateSum.V.pending LateSum.V.onCells LateSum.V.folded; generalize x.cells = m at *
  obtain _ | @⟨a, z, m, l, first, rest⟩ := id h; · simp
  simp only [List.take_succ_cons, List.take_zero, List.map_singleton, List.sum_singleton, ← List.sum_map_mul_left]
  refine (swap ..).trans (congrArg List.sum (List.map_congr_left fun y u => ?_))
  obtain ⟨lt, v⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 u)
  have k := (h.get lt (h.length_eq ▸ lt)).1; have b : y.1.2.1.toArrV = a.2.1.toArrV := (same _ (List.fst_mem_of_mem_zipIdx u)).2.2.1
  simp only [List.get_eq_getElem, v, mul_sum, LeafV.res, Leaf.numbered.V, b] at k first ⊢
  refine sum_comm.trans (sum_congr rfl fun i p => sum_congr rfl fun j q => ?_)
  rw [getElem!_pos (z :: l) _ (h.length_eq ▸ lt), k i (mem_range.1 p), ← first.2 j (mem_range.1 q)]; exact by simp [LateSum.V.read]; ring
theorem Ordered'.laid {kinds σ s} (o : Ordered' x kinds σ) (m : s ∈ σ) : s.Laid x.modulus := by
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m; simpa [lt] using (o.2 k (o.1 ▸ lt)).2.1
theorem turns_all {α named ids m m' a a' last φ} {z : α} {e : α → Load} (h : Φ.Rides named ids m d a) (g : Φ.Rides named ids m' d a') (f : ∀ y ∈ last, y.Fine named ids) :
    Φ.Turns (do let l ← m; let l' ← m'; StateT.lift (fromP (V.addKnown φ)); pure (l ++ l' ++ last, z)) d
      (fun θ μ => a θ μ + a' θ μ + riding last θ μ + e z θ μ + φ) (fun y θ μ => riding y.1 θ μ + e y.2 θ μ)
      fun y => (∀ r ∈ y.1, r.Fine named ids) ∧ y.2 = z := fun P w r k => by
  refine (h P w (fun θ μ => r θ μ + a' θ μ + riding last θ μ + e z θ μ + φ) (Vault.congr k fun _ _ => by ring)).then ?_
  rintro l _ w ⟨rfl, p, k⟩
  refine (g P w (fun θ μ => r θ μ + riding l θ μ + riding last θ μ + e z θ μ + φ) (Vault.congr k fun _ _ => by ring)).then ?_
  rintro l' _ w ⟨rfl, q, k⟩
  exact .bind (.lift (Walk.mono (Vault.known (Vault.congr k fun _ _ => add_right_comm ..)) fun _ _ k =>
    .pure ⟨rfl, ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨p, q⟩, f⟩, rfl⟩, Vault.congr k fun _ _ => by simp [riding]; ring⟩))
def kindsOf (u : LeafV × LeafV) (k : ℕ) : ℕ × Bool × LeafV := (if k / 2 % 3 = 0 then 4 else 16, k / 2 = 1, if k ∈ [1, 2, 4, 7] then u.1 else u.2)
variable (powers : Powers (u.1 [0]) (u.2 [1]) u)
include powers
theorem spell_eq {s : Section.V} {k} (e : (s.digits, s.signed, s.powers) = kindsOf u k) (n) : s.spell n =
    (if k ∈ [1, 2, 4, 7] then u.1 [0] else 1) * spellAt (if k / 2 % 3 = 0 then 4 else 16) (k / 2 = 1) (u.2 [1]) n := by
  obtain ⟨a, b, e⟩ : _ ∧ _ ∧ _ := by simpa only [kindsOf, Prod.mk.injEq] using e
  rw [spellAt, ← a, ← b, mul_sum]
  refine sum_congr rfl fun i m => ?_
  have := powers (16 / s.digits * i) (by have := mem_range.1 m; rw [a] at this ⊢; split at this <;> simp [*] <;> omega)
  rw [Section.w.V, e]; split <;> simp [this, mul_assoc]
theorem turns_spell {lasting σ p} (fine : x.Fine) (takes : Φ.Takes d) (opens : ∀ i ∈ x.ids, Φ.Opens i) (o : Ordered' x (kindsOf u) σ)
    (told : ∀ s ∈ σ, 0 < s.size → s.Advised) (spots : Spotted x σ p) : Φ.Turns (LateSum.spell.V x c lasting u.2 p σ) d (x.due u)
      (fun y θ μ => riding y.1 θ μ + x.pending y.2 θ) fun y => (∀ r ∈ y.1, Ride.Fine r x.named x.ids) ∧ y.2.length = x.cells.length := fun P w r h => by
  have mem {k} (lt : k < 8) : σ[k]! ∈ σ := by simp [o.1, lt]
  choose! part is right using fun s m => parts_read (o.laid m) (told s m)
  have all : σ.mapM Section.parts.V = pure (σ.map part) := by clear * - is; induction σ <;> simp_all
  have read {k y z} (lt : k < 8) (a : LiesAt σ k y z) {j} (b : j < y.shape.prod) := Eq.trans (a := ((σ.map part)[z.1]!)[z.2]! j) (by
    obtain ⟨rfl, v, m, e, f⟩ := a
    rw [show (σ.map part)[z.1]! = part σ[z.1]! by simp [o.1, lt], right _ (mem lt) _ v m e j (f ▸ b), LeafV.res, LeafV.res, Leaf.numbered.V, f]
    rfl) (spell_eq powers (o.2 _ lt).1 (y.res j))
  unfold LateSum.spell.V; simp only [all]
  generalize hn : (x.numbers.take 1).map _ = last
  have numbers : (∀ y ∈ last, Ride.Fine y x.named x.ids) ∧ ∀ θ μ, riding last θ μ = u.1 [0] * (x.numbers.map fun y => ∑ card ∈ range c,
      ∑ k ∈ range 8, spellAt 4 false (u.2 [1]) (y.1.res (8 * card + k)) * y.2.at μ [card, k]).sum := by
    obtain ⟨first, at'⟩ := spots.numbers; subst hn
    cases e : x.numbers with
    | nil => simp [riding]
    | cons a l =>
      obtain ⟨f, v⟩ := fine_numbers (ids := x.ids) (List.subset_append_left (x.numbers.map (·.2)) x.returned)
        (a := onFirst fun card => onFirst fun i => onNone (σ[1]!.spelled [card, Run.place.V σ[1]!.runs[p.numbers]! 0 i]))
      rw [List.length_map] at f v
      refine ⟨List.forall_mem_singleton.2 f, fun θ μ => (List.sum_singleton.trans (v θ μ)).trans ?_⟩
      rw [← e, List.zipIdx_map, List.map_map, ← List.sum_map_mul_left]; conv_rhs => rw [← List.zipIdx_map_fst 0 x.numbers, List.map_map]
      refine congrArg _ (List.map_congr_left fun y m => ?_)
      simp only [Function.comp, mul_sum, getElem!_def σ[1]!.runs, show σ[1]!.runs[p.numbers]? = _ from at' 0 a (by simp [e])]
      refine sum_congr rfl fun card b => sum_congr rfl fun k g => ?_
      have := spelled_place (o.2 1 (by decide)).2.1 (told _ (mem (by decide))) (List.mem_of_getElem? (at' _ _ (List.mem_zipIdx_iff_getElem?.1 m)))
        (mem_range.1 b) one_pos (mem_range.1 g)
      rw [spell_eq powers (o.2 1 (by decide)).1] at this
      simp [Run.place.V, Run.number.V, add_assoc, mul_comm y.2] at this ⊢; rw [this, mul_assoc]
  refine .bind (.liftPure (.mono ((turns_all (e := fun z θ _ => x.pending z θ) (rides_all fun a m =>
    have := List.mem_map_of_mem (f := (·.1.id)) (List.of_mem_zip m).1
    rides_table this (opens _ this)) (rides_all fun _ _ => rides_weights takes) numbers.1).congr (fun θ μ => ?_) P w r h)
    fun _ _ _ q => ⟨q.1, q.2.1.imp_right fun e => by rw [e, List.length_map, spots.cells.length_eq], q.2.2⟩))
  rw [numbers.2, LateSum.V.due, LateSum.V.spelt, show x.terms _ _ _ (x.read θ) _ = x.terms _ _ _ θ _ from rfl, LateSum.V.terms,
    read (by decide) spots.phi (by simp [fine.phi.2]), mul_sub, mul_add, mul_add,
    mul_add, sub_eq_add_neg]
  refine congrArg₂ _ (congrArg₂ _ (congrArg (· + _) (congrArg₂ _ (sum_zipped spots.tables _ ?_) (sum_zipped spots.weights _ ?_))) ?_) (by simp)
  rotate_right
  · refine pending_eq fine (List.forall₂_map_right_iff.2 (spots.cells.imp fun a z ⟨e, f⟩ => ⟨fun i b => ?_, fun j b => ?_⟩))
    exacts [read (by decide) e b, (read (by decide) f b).trans (one_mul _)]
  swap
  · rintro a m z ⟨e, f⟩
    simp only [onWeights', sum_range_mul, mul_sum]
    refine sum_congr rfl fun card b => sum_congr rfl fun i g => sum_congr rfl fun j v => ?_
    rw [mem_range] at b g v
    simp only [onFirst, onNone, read (by split <;> decide) f v,
      read (by split <;> decide) e (lt_of_lt_of_le (by nlinarith : a.2.1.shape.prod / c * card + i < c * _) (Nat.mul_div_le ..))]
    split
    · simp only [limbed, Option.elim, onFirst, onNone]
      rw [sum_congr rfl fun l t => by rw [(powers (8 * l) (by have := mem_range.1 t; omega)).2]]; simp [mul_sum, mul_assoc]
    · simp; ring
  · rintro a m z ⟨k, hk, e, f⟩; obtain ⟨-, -, s, t⟩ := fine.tables a m
    rw [onTable', ← overAll_mul]; refine overAll_congr fun l b => ?_
    simp only [mul_sum]; refine sum_congr rfl fun i g => sum_congr rfl fun j v => ?_
    rw [mem_range] at g v
    rw [read (by fin_cases hk <;> decide) e ((digitsV_lt b).trans_eq (by rw [s])), read (by fin_cases hk <;> decide) f (by omega)]
    fin_cases hk <;> simp [mul_assoc]
omit powers
theorem turns_advise {lasting ids} (fine : x.Fine) (powers : Powers (u.1 [0]) (u.2 [1]) u) (takes : Φ.Takes d) (opens : ∀ i ∈ x.ids, Φ.Opens i) :
    Φ.Turns (LateSum.advise.V x c lasting u.1 u.2 ids) d (x.due u) (fun y θ μ => riding y.2.1 θ μ + x.pending y.2.2 θ) (x.Left ids) := fun P w r h => by
  refine .bind (.lift (Walk.mono (Vault.idle (fun _ f => wp_mono ((lays (kinds := kindsOf u) fine _ ⟨rfl, fun k lt => ?_⟩).sure f) fun _ _ => .symm) h) ?_))
  · interval_cases k <;> exact ⟨by simp [kindsOf], ⟨by simp, List.forall_mem_nil _, .nil⟩, List.forall_mem_nil _⟩
  rintro ⟨p, σ⟩ w ⟨⟨o, -, spots⟩, h⟩
  obtain ⟨-, _, -, ⟨le, -⟩, e⟩ := (spots σ fun _ _ _ => id).phi
  have pos : 0 < c := Nat.pos_of_ne_zero fun z => by simp [z, e, fine.phi.2] at le
  refine .bind (.lift (Walk.mono (Vault.idle (fun s f => wp_mapM_each (Gains s · 0) _ (.refl f) fun a m _ g => wp_mono
    ((makes_advise (o.laid m) fine.q.2.2 pos).sure g.fine) fun _ _ k => ⟨k.2, (g.trans k.1).congr (by simp)⟩) h) fun τ w ⟨e, h⟩ => ?_))
  have at' (k : ℕ) : τ[k]! = { σ[k]! with spelled := τ[k]!.spelled } := by
    clear * - e; dsimp only at e; induction e generalizing k with | nil => rfl | cons a _ ih => cases k; exacts [a.1, ih _]
  have o' : Ordered' x (kindsOf u) τ := ⟨e.length_eq ▸ o.1, fun k lt => at' k ▸ (o.2 k lt).imp_right (.imp_left ({ · with }))⟩
  have told s (m : s ∈ τ) (z : 0 < s.size) : s.Advised := let ⟨_, _, a, b⟩ := forall₂_right_mem e m; b (by rwa [a] at z)
  have made {l : Sections} (sub : l ⊆ τ) s (m : s ∈ l.filter (·.size > 0)) : s.Laid x.modulus ∧ s.Advised ∧ 0 < s.size :=
    let ⟨m, z⟩ := List.mem_filter.1 m; ⟨o'.laid (sub m), told _ (sub m) (of_decide_eq_true z), of_decide_eq_true z⟩
  refine (turns_spell powers fine takes opens o' told (spots τ fun k => at' k ▸ fun _ _ => id) P w r h).then
    fun y _ w ⟨a, b, k⟩ => .bind (.lift (Φ.get fun S => .pure ⟨a, ⟨List.forall_mem_cons.2 ⟨⟨⟨fine.q, made (List.take_subset ..), _, rfl⟩, rfl⟩,
      List.forall_mem_map.2 fun _ _ => ⟨⟨fine.q, made (List.drop_subset ..), _, rfl⟩, rfl⟩⟩, ?_, b⟩, k⟩))
  generalize (List.partition _ _).1 = l; cases l <;> simp
end Readable.Direct
