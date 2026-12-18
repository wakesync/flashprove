-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The lead of the prime's stage, modulo q. -/
import Chain.ByTiles
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open Direct
variable [M : Far]
/-- What it leaves. -/
structure Primed [Setting] (T : Chain.Tiling) (y : Folds.V) (x : Rest) : Prop where
  (small : ∀ l, (x.left.head! l).val < 2 ^ 42) (unseen : x.unseen = uOfLots T x.left.head! y.lows)
  cells : List.Forall₂ (fun lot z => z.1.shape = [M.cards, units, 3, lot.pages] ∧ z.2.1.shape = [page] ∧ z.2.2 = g * largest KL.Far.curve * 2 ^ 42)
    T.lots x.cells
theorem room (f : Framed) : g * largest KL.Far.curve * 2 ^ 42 ≤ 2 ^ 63 := by
  have := curve_le; generalize largest _ = n at *; rcases f.g with e | e <;> rw [e] <;> omega
end Chain
namespace Direct.Mod
open Readable.Chain Finset Model
variable [Setting] [M : Far] {T y P held}
local notation "c" => Setting.parameters.cards
theorem makes_returns {gain} : ∀ l : List ((Dy.Tensor.V × Fold.V) × CoinV), Makes (l.flatMapM fun q => Chain.Fold.numbers.V q.1.2 (-(gain * q.2.val 0)))
    fun a => a.map (·.2) = l.flatMap (·.1.2.words) ∧ (∀ y ∈ a, y.1.Residue) ∧
      ∀ words, onWords a words = gain * -(l.map fun q => q.2.val 0 * q.1.2.number words).sum
  | [] => .pure (by simp [onWords])
  | q :: l => by rw [List.flatMapM_cons]; exact makes_foldNumbers.bind fun _ a => (makes_returns l).bind fun _ b => .pure ⟨by simp [a.1, b.1],
    List.forall_mem_append.2 ⟨a.2.1, b.2.1⟩, fun w => by
      have := a.2.2 w; have := b.2.2 w; simp only [onWords, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at *; grind⟩
theorem cells_eq (h : Chain.Folded y P held) {x : Readable.LateSum.V} {rows : List LeafV} {onPlace : Values} {gain n limbs θ} {z : Tabs F}
    (fine : List.Forall₂ (fun lot a => a.Residue ∧ a.shape = [c, units, 3, lot.pages]) T.lots rows)
    (e : x.cells = rows.map (·.held, (ArrV.residue ⟨[page], onFirst fun i => onNone (gain * onPlace [i])⟩).held, n))
    (u : ∀ k i j, z 0 [k, i, j, 0] = uOfRow T (P (onlyBits θ)).low limbs k i j) : x.onCells (↑) z = gain * onCells T y.lows limbs rows onPlace θ := by
  have ll := fine.length_eq; unfold onCells; generalize page = N at *
  as_aux_lemma =>
  simp only [LateSum.V.onCells, e, sum_byPlace', List.length_map, List.length_zip, List.length_zipIdx, ← ll, min_self,
    u, mul_assoc, ← mul_sum, h.lows, lowOf_lows]
  rw [mul_sum]
  outermost T.lots.length k lt; obtain ⟨res, shape⟩ : rows[k].Residue ∧ rows[k].shape = _ := fine.get lt _
  have := sum_rows (T := T) (low := (P (onlyBits θ)).low) (limbs := limbs) (lot := k) (rows[k].held.res · : ℕ → F) fun u => ∑ j ∈ range N, gain * onPlace [j] * u j
  simp only [getElem!_pos T.lots k lt, ← h.cards] at this; simp [lt, ← ll]
  refine (sum_congr (congrArg (range ·.prod) shape) fun _ _ => congrArg _ (sum_congr (congrArg _ (mul_one _)) fun j m => ?_)).trans (this.trans ?_)
  · have box : InBox [j] [N] := .cons (mem_range.1 m) .nil
    rw [show gain * _ = _ from (residue_at box).symm.trans ((residue_define ⟨_, onFirst fun i => onNone (gain * onPlace [i])⟩).res box).symm]
    simp [digits.V, ArrV.residue]
  simp only [Lot.rows, mul_sum, ← h.cards]
  outermost c card a; outermost units unit b; outermost 3 l e; outermost T.lots[k].pages i o
  rw [← res.res (shape ▸ .cons a (.cons b (.cons e (.cons o .nil)))), shape]; simp [digits.V, mul_assoc, mul_left_comm]
theorem runs_prime (h : Chain.Folded y P held) (tiles : T.Tiles) : Runs (y.all.flatMap (·.2.words)) ⟨y.all.mapIdx (foldGap P), 0, Primed T y,
    fun x θ u _ => ∀ k i j, u k i j = uOfRow T (P (onlyBits θ)).low x.left.head! k i j⟩ (Chain.primeRun.V T y) held := by
  intro _ R I J lucky lucky' d w first sub Φ A S pass old none s
  replace h : Chain.Folded y P R := { h with
    pairs _ _ e := h.pairs _ _ fun j m => e j (sub m), keys z m := (h.keys z m).imp_right (.imp_left (List.Subset.trans · sub)) }
  refine (goes_byKeys h A pass old none s).then fun ⟨back, s, limbs, onUnit⟩ d₁ w ⟨k₁, lb, len, small, shape, G₁, a⟩ => .bind (a.count A fun w a =>
    (goes_byTiles h tiles A len shape a.bank).then fun ⟨lots, onPlace⟩ d₂ w ⟨k₂, fine, G, a⟩ => .bind (a.count A fun w ⟨le, old, st⟩ => ?_))
  rw [List.forall_mem_append] at le; generalize hE : List.cons (0, _) [] = E at le st
  refine (Ahead.adds (R := R) (first := first) (E := E ++ [(G.length, onCells T y.lows limbs.raw lots onPlace)]) (r := 0)
    (Adds.forIn (fun q θ => G[G₁.length]?.getD 1 * onKeys q.1 q.2 s θ) fun q m d w r u => .bind (.lift (Walk.mono (S G u.2.2) ?_)))
    ⟨List.forall_mem_append.2 ⟨le.1, by simp⟩, old, st.congr fun θ => by simp [aged, List.sum_map_mul_left]; ring⟩).then ?_
  · rintro _ w ⟨rfl, v⟩; obtain ⟨good, -, axes⟩ := h.keys _ (List.fst_mem_of_mem_zipIdx m)
    exact (adds_claimOnKeys (A.floor G) h.framed h.cards good axes len d w r ⟨u.1, trivial, v⟩).then fun _ _ _ q => .pure ⟨rfl, q⟩
  rintro _ d₃ w ⟨k₃, le, old, st⟩
  refine .pure ⟨⟨k₃.1.trans (k₂.1.trans k₁.1), k₃.2.trans (k₂.2.trans k₁.2)⟩, G, _, le, old, st.congr fun _ => add_zero _, ?_⟩
  intro I G' _ x x₀ before l d w r Φ S good ok f ⟨a, b, none, bare, _⟩ s
  refine .bind (.lift (Walk.mono (S s.2.2) ?_)); rintro _ w ⟨rfl, v⟩
  refine .bind (Φ.make (makes_returns _) ⟨s.1, trivial, v⟩ fun numbers w ⟨names, res, val⟩ s => .bind (.lift (Walk.mono (S s.2.2) ?_)))
  rintro _ w ⟨rfl, v⟩
  have zipped : (y.all.zip back).map (·.1) = y.all := List.map_fst_zip (by rw [lb, h.length])
  refine .bind (.liftPure ?_); extract_lets x'
  have cells' : x'.out.cells = lots.map (·.held, _, _) := List.map_map
  refine (goes_addMatrices (x := x') (x₀ := x₀) Φ S good ok ⟨?_, f.2⟩ ⟨s.1, trivial, v⟩).mono fun z _ _ ⟨e, s, made, ⟨left, unseen, cells⟩, worth⟩ => ?_
  · have q : x.out.modulus = Setting.q := congrArg (KL.oddPart <| · [0]) f.2
    have under {a : LeafV} (r : a.Residue) : a.held.Under x.out.modulus := q ▸ r.under
    refine { f.1 with
      fine := { f.1.fine with
        cells u m := ?_, numbers := List.forall_mem_map.2 (List.forall_mem_append.2 ⟨List.forall_mem_map.1 f.1.fine.numbers, fun u m => under (res u m)⟩) }
      same := ⟨f.1.same.1, f.1.same.2.1, a.trans b.symm, f.1.same.2.2.2⟩, numbers := ?_ }
    · erw [cells'] at m ⊢; obtain ⟨u, o, rfl⟩ := List.mem_map.1 m; obtain ⟨_, -, k, -⟩ := forall₂_right_mem fine o
      exact ⟨under k, under (residue_define _), by cases lots; exacts [(nomatch o), rfl], (room h.framed).trans (by decide)⟩
    have := f.1.numbers; rw [← zipped, List.flatMap_map, ← names] at a
    simp_all [x', LateClaim.V.out, LateSum.V.out, Function.comp_def]
  have head : z.out.rest.left.head! = limbs.held := congrArg (List.head! <| ·.map LeafV.held) left
  refine ⟨e, s, ⟨made.1.made, made.2⟩, ⟨head ▸ small, head ▸ unseen, ?_⟩, fun θ u words lim kept carries owed => ?_⟩
  · rw [show z.out.rest.cells = _ from (congrArg (List.map _) cells).trans cells', ← h.cards]; exact List.forall₂_map_right_iff.2 (fine.imp fun _ _ k => ⟨k.2, rfl, rfl⟩)
  have : x'.out.terms _ _ _ u words + _ = _ := worth_numbers (x := x) (l := numbers) (next := x.next) (left := []) (unseen := 0) (z := u) (words := words)
  rw [val, List.map_congr_left (g := fun q => q.2.val 0 * q.1.2.number (Mod.kept θ)) fun q m => by
    have k n v := kept n (List.mem_flatMap.2 ⟨_, (List.of_mem_zip m).1, v⟩); simp only [Fold.V.number, k _ (.head _), k _ (.tail _ (.head _))]] at this
  rw [(worth θ u words lim carries).2, aged_append, LateClaim.V.worth, eq_sub_of_add_eq this,
    cells_eq (limbs := limbs.raw) h fine cells' fun k i j => (owed k i j).trans (by rw [head]; rfl), ← hE]
  simp [LateSum.V.onCells, LateClaim.V.out, LateSum.V.out, bare, aged]; ring
end Readable.Direct.Mod
