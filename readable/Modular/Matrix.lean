-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on tables, matrices and numbers as the closing reads them. -/
import Modular.Twins.Late
import Modular.DescentHand
import Modular.CopiesDeferMath
import Direct.HonestLedger
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset
variable [Setting]
local notation "c" => Setting.parameters.cards
/-- The verifier holds the entries as numbers under q. -/
def LeafV.Residue (x : LeafV) : Prop := ∀ l, x.raw l = (x l).val
theorem residue_define (a : ArrV) : a.residue.Residue := fun _ => rfl
namespace LeafV.Residue
variable {x : LeafV} (h : x.Residue)
include h
theorem val (l) : (x.held l).val = (x l).val := (congrArg _ (h l)).trans (val_residue (x l).val_lt)
theorem under : x.held.Under Setting.q := fun l => (h.val l).trans_lt (x l).val_lt
theorem short : x.held.Under (2 ^ 126) := fun l => (h.under l).trans q_odd.2
theorem lift (l) : ((x.held l).valMinAbs : F) = x l := by
  rw [ZMod.valMinAbs_def_pos, if_pos ((h.short l).le.trans (by decide)), h.val, Int.cast_natCast, ZMod.natCast_zmod_val]
theorem res {l} (box : InBox l x.shape) : (x.held.res (digits.V (l.zip x.shape)) : F) = x l := by
  obtain ⟨u, back, -⟩ := overAll_digits x.shape
  rw [← ZMod.natCast_zmod_val (x l), ← h.val, LeafV.res, Leaf.numbered.V]; congr 2
  refine (Direct.overAll_congr fun i m => ?_).trans ((Direct.overAll_same _ l x.held).trans (if_pos box))
  rw [mul_comm, Direct.V.sameAll]; congr 2
  exact propext ⟨fun e => (back i m).symm.trans ((congrArg u e).symm.trans (back l box)), fun e => e ▸ rfl⟩
end LeafV.Residue
def OnTables (T : List (LeafV × List (Table.V × LeafV))) : Prop := ∀ g ∈ T, ∀ y ∈ g.2, g.1.Residue ∧ y.2.Residue ∧
  g.1.shape = [y.1.A, 32] ∧ y.2.shape = [c, y.1.J1, y.1.J2, Table.rows.V y.1]
def onTables (T : List (LeafV × List (Table.V × LeafV))) : Rider := fun θ =>
  (T.map fun g => (g.2.map fun y => overAll y.2.shape fun i => y.2 i * y.1.slab.read c (g.1 [·, ·]) θ i).sum).sum
def sumOf (y : Readable.Carried.V) (θ : Tabs F) : ℕ → F := cardSum y.x.axes (y.x.toM.val θ) y.a y.b
namespace LateClaim.V
variable (x : LateClaim.V) (θ z : Tabs F) (words : Number → Values)
def worth : F := x.out.terms (↑) (↑) (fun l => 2 ^ (64 * l)) z words + x.out.onCells (↑) z
def Carries : Prop := ∀ y ∈ x.out.carried, ∀ card < c, numberOf (words y.number) card = sumOf y θ card
/-- But for phi, which comes last. -/
def From (x₀ : Readable.LateClaim.V) : Prop := (out { x with phi := number 0 }).From x₀ ∧ x.q.raw = Setting.modulus
end LateClaim.V
theorem makes_onNumber {u : ℕ → F} : Makes (onNumber.V u) fun a => a.Residue ∧ ∀ words : Values,
    ∑ card ∈ range c, ∑ k ∈ range 8, (a.held.res (8 * card + k) : F) * words [card, k] = ∑ card ∈ range c,
        u card * numberOf words card := by
  refine .pure ⟨residue_define _, fun words => sum_congr rfl fun i m => ?_⟩
  rw [numberOf, mul_sum]; refine sum_congr rfl fun k n => ?_
  have lt : 8 * i + k < c * 8 := by have := mem_range.1 m; have := mem_range.1 n; omega
  have := mem_range.1 n
  erw [show 8 * i + k = digits.V ([0, 8 * i + k].zip [1, 8 * c]) by simp [digits.V],
      (residue_define _).res (by simp [ArrV.residue]; omega)]
  rw [show ArrV.entry _ [0, 8 * i + k] = _ from if_pos (.cons le_rfl (.cons (Nat.le_sub_one_of_lt (by omega)) .nil))]
  simp only [onFirst, onNone, mul_assoc, sum_split lt, show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]; ring
/-- The claims on tables, as the closing reads them. -/
theorem worth_tables {x : LateClaim.V} {θ z words} (h : OnTables x.tables) (e : ∀ i l, l.length = 5 → θ i l = z i l) :
    x.worth z words = onTables x.tables θ + LateClaim.V.worth { x with tables := [] } z words := by
  simp only [LateClaim.V.worth, LateSum.V.terms, LateSum.V.onCells, LateClaim.V.out, LateSum.V.out, LateSum.claims.V, onTables,
      List.map_nil, List.sum_nil,
    zero_add, add_assoc, add_left_inj, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map]
  refine congrArg _ (List.map_congr_left fun g m => ?_)
  simp only [Function.comp_def, Prod.map, List.map_map, id]
  refine congrArg _ (List.map_congr_left fun y k => ?_)
  obtain ⟨a, b, u, v⟩ := h g m y k; rw [← v]
  refine Direct.overAll_congr fun i box => ?_
  erw [b.res box]; rw [v] at box
  rw [Slab.read, KL.clip, if_pos (by exact List.forall₂_map_right_iff.2 (box.imp fun _ _ => Nat.le_sub_one_of_lt)), mul_sum]
  refine sum_congr rfl fun p m => ?_; rw [mul_sum]; refine sum_congr rfl fun l n => ?_
  rw [← a.res (l := [p, l]) (by simpa [u] using ⟨mem_range.1 m, mem_range.1 n⟩), u, mul_assoc]; simp [Slab.entry, e, digits.V]
variable {A B : Axes} {p : TermV} {θ : Tabs F}
/-- a has the values of p on the axes A. -/
structure Weighs (A : Axes) (p : TermV) (a : LeafV × Axes) : Prop where
  (residue : a.1.Residue) (axes : a.2 = live A) (shape : a.1.shape = sizes (live A))
  val : ∀ θ η, InRange η → a.1 (a.2.map η) = p.val θ A η
theorem box_live (pos : ∀ v ∈ A, 0 < v.size) {η} (r : InRange η) : InBox ((live A).map η) (sizes (live A)) :=
  Defer.below r fun v m => pos v (List.mem_filter.1 m).1
theorem makes_weightsOver (h : p.Good ∧ AllShown p.factors) (u : ∀ v ∈ A, 0 < v.size ∧ v.masks = []) :
    Makes (weightsOver.V A p) (Weighs A p) :=
  .pure ⟨residue_define _, rfl, rfl, fun θ η r => by
    refine (if_pos (List.forall₂_map_right_iff.2 ((box_live (u · · |>.1) r).imp fun _ _ => Nat.le_sub_one_of_lt))).trans ?_
    rw [array_eq (θ := θ) (A := live A) (by simpa) fun v m => (u v (List.mem_filter.1 m).1).2, sumVal, sumVal, add_zero]
    exact val_free_congr r fun v m ne => by have := (h.1.pos v m).1; simp [live]; omega⟩
theorem res_index {x : LeafV} (h : x.Residue) (shape : x.shape = sizes (live A)) (pos : ∀ v ∈ A, 0 < v.size) {η} (r : InRange η) :
    (x.held.res (index A η) : F) = x ((live A).map η) ∧ x.shape.prod = volume A := by
  have := index_live (Defer.volume_pos pos) r
  exact ⟨by rw [← this.1, ← flat_map', ← h.res (shape ▸ box_live pos r), shape]; rfl, shape ▸ this.2⟩
theorem sumOn_two (n : (A ++ B).Nodup) {f : Place → F} {g : ℕ → ℕ → F} (h : ∀ η, InRange η → f η = g (index A η) (index B η)) :
    sumOn (A ++ B) f 0 = ∑ i ∈ range (volume A), ∑ j ∈ range (volume B), g i j := by
  obtain ⟨a, b, apart⟩ := List.nodup_append.1 n
  exact sumOn_append.trans (sumOn_index a .zero fun ξ r _ => sumOn_index b r fun ζ s e => by
    rw [h ζ s, index_congr fun v m => e v fun k => apart v m v k rfl])
variable [Walk] {I : Order} {G : List F} {d : Descent.V} {w : W} {r : Rider} {x : LateClaim.V} {x₀ : Readable.LateClaim.V}
def Since (I : Order) (G : List F) : Prop := ∀ {n w r K}, I K w r → go (fromP (V.since n)) w fun x w' => x =
    G[n]?.getD 1 ∧ I K w' r
theorem goes_addMatrix {lucky t k age} (Φ : Floor I lucky) (S : Since I G) (good : ∀ a ∈ x.named, a.Good) (h : t.Good)
    (f : x.From x₀) (s : StandsOn I d w r) : Goes (LateClaim.addMatrix.V x (t, k, age)) d w fun x' d' w' => d' =
        d ∧ StandsOn I d w' r ∧ x'.From x₀ ∧
      (x'.left = x.left ∧ x'.unseen = x.unseen ∧ x'.cells = x.cells) ∧ ∀ θ z words, Limbs (weightsOf x₀.named) θ z → x'.Carries θ words →
        x.Carries θ words ∧ x'.worth z words = x.worth z words + G[age]?.getD 1 * t.val θ [] 0 := by
  unfold LateClaim.addMatrix.V
  obtain ⟨co, _ | ⟨⟨a, vs⟩, fs⟩⟩ := t; · exact .fail
  dsimp only; cases e : x.named.find? (·.toM == a) with | none => exact .fail | some y => ?_
  have mem := List.mem_of_find?_eq_some e; have gy := good y mem
  have alike θ := gy.toM.alike (θ := θ) (h.atoms _ List.mem_cons_self) (List.find?_some e :)
  refine .bind (.require fun n => ?_); replace n : vs.Nodup := of_decide_eq_true n
  have pos v (m : v ∈ vs) := h.pos v (mem_varsV.2 ⟨_, List.mem_cons_self, m⟩)
  refine (goes_parted Φ h n (by simp) s).then ?_
  rintro (_ | ⟨p, _ | ⟨q, _ | _⟩⟩) _ w ⟨rfl, s, ⟨⟩, ok, val⟩
  simp only [List.forall_mem_cons] at ok
  refine .bind (.lift (Walk.mono (S s.2.2) ?_)); rintro _ w ⟨rfl, s'⟩
  refine .bind (Φ.make (makes_weightsOver ok.2.1 fun v m => pos v (List.mem_of_mem_drop m)) ⟨s.1, s.2.1, s'⟩ fun b w hb s => ?_)
  have kinds {β} {P : β → Prop} {u v} (κ : Kind.V) (a : P u) (b : ∀ i j m l, κ = .weight i j m l → P (v i j m l)) :
      P (Kind.V.rec (motive := fun _ => β)
      (fun _ _ => u) (fun _ _ _ => u) v (fun _ => u) (fun _ => u) u (fun _ _ => u) (fun _ _ _ _ _ => u) κ) := by
    cases κ <;> first | exact a | exact b _ _ _ _ rfl
  have split θ := (val θ).trans (sumOn_congr (g := fun η =>
      p.val θ (vs.take k) η * b.1 (b.2.map η) * y.toM.val θ (vs.map η)) .zero
    fun η r _ => by simp [hb.val θ η r, (alike θ).2])
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at split
  obtain ⟨f, mod⟩ := f; have named : x.named = x₀.named := f.named
  have under {a : LeafV} (h : a.Residue) : a.held.Under (KL.oddPart (x.q.raw [0])) := mod ▸ h.under
  have more {α β} {l : List α} {g : α → β} {P : β → Prop} {a} (h : ∀ b ∈ l.map g, P b) (k : P (g a)) :
      ∀ b ∈ (l ++ [a]).map g, P b := by
    rw [List.map_append, List.forall_mem_append]; exact ⟨h, List.forall_mem_singleton.2 k⟩
  refine kinds (P := (Goes · _ _ _)) _ ?_ fun cm part rows line kind => ?_
  · goesM; rename_i req; obtain ⟨car, rfl, k0, -, card, two, size⟩ := of_decide_eq_true req
    simp only [List.partition_eq_filter_filter]
    generalize hu : (List.filter _ (grouped.V ..)).flatten = us, hv : (List.filter (not ∘ _) (grouped.V ..)).flatten = rest
    have sub {g} : (List.filter g (grouped.V p.factors y.toM.axes)).flatten ⊆ p.factors := fun f m =>
      let ⟨_, a, b⟩ := List.mem_flatten.1 m; mem_grouped (List.mem_filter.1 a).1 b
    have fine {fs co} (u : fs ⊆ p.factors) (d : Dyad co) : TermOf.Good (⟨co, fs⟩ : TermV) ∧ AllShown fs :=
        ⟨ok.1.1.sub d u, fun f m => ok.1.2 f (u m)⟩
    have gu : Goods us := (fine (hu ▸ sub) .one).1; have gv : Goods rest := (fine (hv ▸ sub) .one).1
    have apart v (m : v ∈ variablesOf.V us) : v ∉ live y.toM.axes.tail := fun k => by
      obtain ⟨f, m, u⟩ := mem_variablesOf.1 m; obtain ⟨g, a, b⟩ := List.mem_flatten.1 (hu ▸ m)
      have := (List.mem_filter.1 a).2; simp [meets, -Dy.toM_axes] at this; exact this v k (mem_variablesOf.2 ⟨f, b, u⟩)
    refine Φ.make (makes_weightsOver (fine (hv ▸ sub) .one) fun v m =>
        pos v (List.mem_of_mem_take (List.mem_filter.1 m).1)) s fun a w ha s => ?_
    goesM; rename_i parts
    refine Φ.make (makes_weightsOver (fine (hu ▸ sub) ok.1.1.coef) fun v m =>
        pos v (List.mem_of_mem_take m)) s fun o w ho s => .bind ?_
    refine Φ.make makes_onNumber s fun N w ⟨hN, total⟩ s => .pure ⟨rfl, s, ⟨?_, mod⟩, ⟨rfl, rfl, rfl⟩, fun θ z words _ right => ?_⟩
    · have ne : y.axes ≠ [] := fun z => by rw [← card, Dy.toM_axes, z] at two; revert two; decide
      rw [Dy.atom_toM] at car; rw [Dy.toM_axes] at card size ha hb
      have next : x.next = x₀.next.later (x.carried.map Carried.V.held).length := f.next.1
      refine ⟨{ f.fine with numbers := more f.fine.numbers (under hN) }, f.same, f.named, more f.carried ⟨⟨gy, car, ⟨ne,
          card⟩, two, size,
        ⟨ha.axes ▸ (List.filter_sublist.trans List.filter_sublist).trans (List.take_sublist ..), ha.residue.short⟩,
        hb.axes ▸ List.filter_sublist.trans (List.drop_sublist ..), hb.residue.short⟩, named ▸ mem⟩, f.weights, ?_, ?_, ?_⟩
      · simpa [LateClaim.V.out, LateSum.V.out, Carried.V.held, ← List.append_assoc] using f.numbers
      · simp [LateClaim.V.out, next, Number.later, add_assoc]
      · simpa [LateClaim.V.out, Carried.V.held, List.range_succ, next] using f.next.2
    rw [LateClaim.V.Carries, LateClaim.V.out, List.map_append, List.forall_mem_append] at right
    refine ⟨right.1, ?_⟩
    replace right : ∀ i < c, numberOf (words x.next) i = cardSum y.axes (y.toM.val θ) (a.1.held, a.2) (b.1.held,
        b.2) i := fun i m => by
      simpa only [sumOf, Carried.V.held, Prod.map, id] using right.2 _ List.mem_cons_self i m
    simp only [LateClaim.V.worth, LateSum.V.terms, LateSum.V.onCells, LateClaim.V.out, LateSum.V.out, LateSum.claims.V, List.map_append,
        List.sum_append, List.map_singleton,
      List.sum_singleton, Prod.map, id, total, add_assoc, add_right_inj, split, List.take_append_drop]
    rw [add_comm, add_right_inj]
    rw [← Dy.toM_axes] at right; clear hu hv sub; generalize y.toM.axes = vs at *
    obtain _ | ⟨v, vs⟩ := vs; · exact absurd (card ▸ two) (by decide)
    obtain _ | k := k; · cases k0
    replace card : v.size = c := card
    rw [sumOn, card, mul_sum]; refine sum_congr rfl fun i m => ?_
    rw [right i (mem_range.1 m), cardSum, mul_assoc, ← sumOn_smul]
    refine congrArg _ (sumOn_congr (InRange.zero.update (card ▸ mem_range.1 m)) fun η r e => ?_)
    have one : o.1 [i] = TermOf.val θ [v] ⟨p.coef, us⟩ η := by
      simpa [ho.axes, live, card, two, e v (List.nodup_cons.1 n).1] using ho.val θ η r
    rw [ha.residue.lift, hb.residue.lift, one, ha.val θ η r, show p.val θ _ η = _ from val_coef, val_coef (fs := us),
      splits_val ok.1.1.goods (by simpa using ⟨gu, gv⟩) parts (fun _ => id) r, val_free_congr (B :=
          (v :: vs).take (k + 1)) r fun u m ne => ?_,
      val_free_congr (A := List.filter _ _) (B := (v :: vs).take (k + 1)) r fun u m ne =>
          by simp [show u ∈ variablesOf.V rest from m]]
    · simp [mul_assoc]
    have := (gu.pos u m).1
    simpa using fun k => (apart u m (List.mem_filter.2 ⟨List.mem_of_mem_take k, by simp; omega⟩)).elim
  goesM; rename_i req; have dvd := (of_decide_eq_true req).2
  refine Φ.make (makes_weightsOver ok.1 fun v m => pos v (List.mem_of_mem_take m)) s fun u w hu s => .bind (.liftPure (.pure ?_))
  have among : (cm, part, y.toM.bits) ∈ weightsOf x₀.named := ⟨y, named ▸ mem, rows, line, by
    rw [Dy.toM_kind] at kind; revert kind; cases y.kind <;> rintro ⟨⟩; rfl, by rw [Dy.atom_toM]⟩
  refine ⟨rfl, s, ⟨⟨{ f.fine with weights := more f.fine.weights ⟨under hu.residue, under (residue_define _)⟩ }, f.same, f.named,
    f.carried, more f.weights among, f.numbers, f.next⟩, mod⟩,
    ⟨rfl, rfl, rfl⟩, fun θ z words limbs right => ⟨right, ?_⟩⟩
  generalize hb' : ArrV.residue _ = b'
  have ua η r := res_index (η := η) hu.residue hu.shape (fun v m => (pos v (List.mem_of_mem_take m)).1) r
  have pb v (m : v ∈ vs.drop k) := (pos v (List.mem_of_mem_drop m)).1
  have ub η r := res_index (η := η) (x := b') (hb' ▸ residue_define _) (hb' ▸ hb.shape) pb r
  simp only [LateClaim.V.worth, LateSum.V.terms, LateSum.V.onCells, LateClaim.V.out, LateSum.V.out, LateSum.claims.V, List.map_append,
      List.sum_append, List.map_singleton,
    List.sum_singleton, Prod.map, id, split]
  rw [← add_assoc, add_right_comm _ (Finset.sum ..), add_right_comm _ (Finset.sum ..), add_right_inj, ← sumOn_smul, show u.1.held.shape.prod = _ from (ua 0 .zero).2,
      Nat.mul_div_cancel' dvd,
    show b'.held.shape.prod = _ from (ub 0 .zero).2]
  refine (sumOn_two (by simpa) fun η r => ?_).symm
  have : b' ((live (vs.drop k)).map η) = _ := (congrArg (fun u : LeafV => u _) hb').symm.trans
    (if_pos (List.forall₂_map_right_iff.2 ((hb.shape ▸ box_live pb r).imp fun _ _ => Nat.le_sub_one_of_lt)))
  rw [(ua η r).1, (ub η r).1, this, ← hu.axes, hu.val θ η r, ← index_append, List.take_append_drop, atom_val_eq, kind,
      Kind.V.val, (alike θ).1, ← flat_map',
    flat.V, flat.V, (h.vars _ List.mem_cons_self).1, limbs.2 _ among, hb.axes]
  split <;> ring
end Readable.Direct.Mod
