-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Equations behind the two moves that reduce a stack. -/
import Direct.Sumcheck
import Direct.Oracles
import Direct.Cell
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
open Sumcheck
/-- overColumns, with the limbs' rounds from first on. -/
def columnsAt (b : ArrV) (limbs : ℕ) (onLimb : ℕ → F) (first : ℕ) : Summand.V :=
  { overColumns.V c b limbs onLimb with dims := [⟨c, 0⟩, ⟨Arr.size.V b, 0⟩, ⟨limbs, first⟩] }
section
variable {b w : ArrV} {limbs first n m k : ℕ} {onLimb : ℕ → F} {Y : ℕ → Values} {y : Reduced.V} {r : List CoinV} {x : Summand.V}
theorem overColumns_eq : overColumns.V c b limbs onLimb = columnsAt b limbs onLimb 0 := rfl
theorem overColumns_set : (let x := overColumns.V c b limbs onLimb; { x with dims := x.dims.set 2 ⟨limbs, first⟩ }) = columnsAt b limbs onLimb first := rfl
theorem value_columns : (columnsAt b limbs onLimb first).value Y =
    ∑ card ∈ range c, ∑ i ∈ range (Arr.size.V b), ∑ l ∈ range limbs, b [i] * onLimb l * Y 0 [card, i, l] := by
  simp [columnsAt, overColumns.V, Summand.V.value]
theorem owed_columns : y.owed (columnsAt b limbs onLimb first) Y = Reduced.coef.V y 0 * ∑ card ∈ range c, ∑ i ∈ range (Arr.size.V b), ∑ l ∈ range limbs,
    Y 0 [card, i, l] * (Reduced.eq.V y 0 card * (Reduced.eq.V y 1 i * Reduced.eq.V y 2 l)) := by
  simp [columnsAt, overColumns.V, Reduced.V.owed, Summand.V.under, Summand.V.sizes]
theorem dense_dims (h : w.shape = [n, m, k]) : (Summand.dense.V w 1).dims = [⟨n, log2 m + log2 k⟩, ⟨m, log2 k⟩, ⟨k, 0⟩] := by
  simp [Summand.dense.V, h, stacked]
theorem value_dense (h : w.shape = [n, m, k]) : (Summand.dense.V w 1).value Y =
    ∑ a ∈ range n, ∑ i ∈ range m, ∑ j ∈ range k, w [a, i, j] * Y 0 [a, i, j] := by
  rw [Summand.V.value, dense_dims h]; simp [Summand.dense.V, h, List.range_succ]
theorem owed_dense (h : w.shape = [n, m, k]) : y.owed (Summand.dense.V w 1) Y = Reduced.coef.V y 0 * ∑ a ∈ range n, ∑ i ∈ range m, ∑ j ∈ range k,
    Y 0 [a, i, j] * (Reduced.eq.V y 0 a * (Reduced.eq.V y 1 i * Reduced.eq.V y 2 j)) := by
  simp only [Reduced.V.owed, Summand.V.under, Summand.V.sizes, dense_dims h]; simp [Summand.dense.V, h, List.range_succ]
theorem sum_spot {a i j} (ha : a < n) (hi : i < m) (hj : j < k) (f : ℕ → ℕ → ℕ → F) :
    ∑ a' ∈ range n, ∑ i' ∈ range m, ∑ j' ∈ range k, f a' i' j' * (if [a', i', j'] = [a, i, j] then 1 else 0) = f a i j := by
  simp [ite_and, ha, hi, hj]
theorem lively_columns {i l} (cards : 0 < c) (hi : i < Arr.size.V b) (hl : l < limbs) (ne : b [i] ≠ 0) (ne' : onLimb l ≠ 0) :
    let x := columnsAt b limbs onLimb first; ¬ Summand.masked.V x ∧ x.known.length ≤ 1 ∧ x.lanes = none ∧ ∃ Y, x.value Y ≠ 0 :=
  ⟨by simp [columnsAt, overColumns.V, Summand.masked.V], le_rfl, rfl,
  fun _ u => if u = [0, i, l] then 1 else 0, by rw [value_columns, sum_spot cards hi hl fun _ i l => b [i] * onLimb l]; exact mul_ne_zero ne ne'⟩
theorem lively_dense {a i j} (h : w.shape = [n, m, k]) (ha : a < n) (hi : i < m) (hj : j < k) (ne : w [a, i, j] ≠ 0) :
    let x := Summand.dense.V w 1; ¬ Summand.masked.V x ∧ x.known.length ≤ 1 ∧ x.lanes = none ∧ ∃ Y, x.value Y ≠ 0 :=
  ⟨by simp [Summand.dense.V, Summand.masked.V], le_rfl, rfl,
  fun _ u => if u = [a, i, j] then 1 else 0, by rwa [value_dense h, sum_spot ha hi hj fun a i j => w [a, i, j]]⟩
/-- The coins of an axis of this size from round first on, and the weights on it. -/
def coinsAt (r : List CoinV) (first size : ℕ) : List CoinV := (r.drop first).take (log2 size)
theorem eqAtV_ne (h : ∀ k ∈ r, k.size = 1 ∧ k.Drawn) (i) : eqAtV r i ≠ 0 := by
  induction r generalizing i with
  | nil => exact one_ne_zero
  | cons k r ih =>
    have := (h k (by simp)).2.ne 0
    rw [eqAtV_cons]; refine mul_ne_zero ?_ (ih (fun k m => h k (by simp [m])) _)
    split; exacts [this.1, sub_ne_zero.2 this.2.symm]
theorem coinsAt_ne (h : ∀ k ∈ r, k.size = 1 ∧ k.Drawn) (i) : eqAtV (coinsAt r first n) i ≠ 0 :=
  eqAtV_ne (fun k m => h k (List.mem_of_mem_drop (List.mem_of_mem_take m))) i
theorem eqArray_at {i} : (if n = 1 then 1 else eqAtV (coinsAt r first n) i) = eqAtV (coinsAt r first n) i := by
  split; swap; rfl
  subst n; simp [coinsAt, log2]
/-- Axis a of y is bound from round first on. -/
structure OnAxis (r : List CoinV) (y : Reduced.V) (a first size : ℕ) : Prop where
  points : y.points[a]! = coinsAt r first size
  length : (coinsAt r first size).length = log2 size
  shape : y.weights[a]!.shape = [size]
  eq : ∀ i < size, Reduced.eq.V y a i = eqAtV (coinsAt r first size) i
theorem axis_of (lanes : x.lanes = none) (left : IsLeft x r y) (within : x.Within r.length) {a} (h : a < x.dims.length) :
    OnAxis r y a x.dims[a]!.first x.dims[a]!.size := by
  have fit b (u : b < log2 x.dims[a]!.size) : x.dims[a]!.first + b < r.length :=
    within.1 _ (List.mem_flatMap.2 ⟨x.dims[a]!, by simp [h], by simp only [Dim.rounds, List.mem_range'_1]; omega⟩)
  refine ⟨by simp [left.points, h, Dim.point.V, coinsAt], ?_, (left.weights a h).1, fun i u => ?_⟩
  · rw [coinsAt, List.length_take, List.length_drop]; have := fit (log2 x.dims[a]!.size - 1); omega
  · rw [coinsAt, eqAtV_take fit]; exact ((left.weights a h).2 i u).trans (if_neg (by simp [lanes]))
/-- What Moved says of a summand on the cards and two more axes. -/
theorem axes_of {f₀ f₁ f₂} (dims : x.dims = [⟨n, f₀⟩, ⟨m, f₁⟩, ⟨k, f₂⟩]) (byCard : x.byCard) (lanes : x.lanes = none)
    (left : IsLeft (Summand.placed.V x r.length) r y) (within : (Summand.placed.V x r.length).Within r.length) :
    OnAxis r y 0 (r.length - log2 n) n ∧ OnAxis r y 1 f₁ m ∧ OnAxis r y 2 f₂ k ∧ y.points.length = 3 := by
  have e : (Summand.placed.V x r.length).dims = [⟨n, r.length - log2 n⟩, ⟨m, f₁⟩, ⟨k, f₂⟩] := by simp [Summand.placed.V, byCard, dims]
  have a := @axis_of _ _ _ _ (by simp [Summand.placed.V, byCard, lanes]) left within
  rw [e] at a
  exact ⟨@a 0 (by simp), @a 1 (by simp), @a 2 (by simp), by simp [left.points, e]⟩
end

variable [Decoding] (z : Stack.V) (onLimb onWord : ℕ → F)
/-- A place of a card's run, under weights on limbs and words. -/
def merged (card place row : ℕ) : F := ∑ l ∈ range z.limbs, ∑ e ∈ range z.width, onLimb l * onWord e * z.entry card l (z.width * place + e) row
def stackPlaces : ℕ := z.oracle.code.length / (c * z.limbs * z.width)
/-- The operands over columns: of a claim, and of the fold. -/
def claimColumns (x : RowClaim.V) : Values := fun u =>
  ∑ line ∈ range x.a.shape[1]!, x.a [u[0]!, line] * z.read x.place x.tensor.part u[0]! u[2]! (x.tensor.first + Arr.size.V x.b * line + u[1]!)
def foldColumns (onFold : ℕ → F) : Values := fun u => ∑ f ∈ range 2, ∑ j ∈ range (stackPlaces z),
  onFold f * z.onRun u[0]! j * foldOf z.blocks f (z.entry u[0]! u[2]! (z.width * j + u[1]!))
/-- The operands over places. -/
def keptPlaces (first rows : ℕ) : Values := fun u => merged z onLimb onWord u[0]! u[2]! (first + c * (u[1]! % rows) + u[1]! / rows)
def foldPlaces : Values := fun u => foldOf z.blocks u[1]! (merged z onLimb onWord u[0]! u[2]!)
variable {z onLimb onWord} {first : ℕ} {Y : ℕ → Values} {y : Reduced.V} {b w : ArrV} {onFold : ℕ → F}
omit [Decoding] in
theorem foldOf_finsum {ι} (S : Finset ι) (blocks f) (g : ι → ℕ → F) : foldOf blocks f (fun row => ∑ i ∈ S, g i row) = ∑ i ∈ S, foldOf blocks f (g i) := by
  unfold foldOf; induction blocks with
  | nil => simp
  | cons b l ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]; simp only [mul_sum]; rw [sum_comm]
omit [Decoding] in
theorem foldOf_mul (a : F) (blocks f) (g : ℕ → F) : foldOf blocks f (fun row => a * g row) = a * foldOf blocks f g := by
  simp only [foldOf, ← List.sum_map_mul_left, mul_sum, mul_left_comm a]
theorem fold_merged (card j f) : foldOf z.blocks f (merged z onLimb onWord card j) =
    ∑ l ∈ range z.limbs, ∑ e ∈ range z.width, onLimb l * onWord e * foldOf z.blocks f (z.entry card l (z.width * j + e)) := by
  unfold merged; simp only [foldOf_finsum, foldOf_mul]
omit [Decoding] in
theorem sum_four (a b d e : ℕ) (g : ℕ → ℕ → ℕ → ℕ → F) : ∑ i ∈ range a, ∑ l ∈ range b, ∑ f ∈ range d, ∑ j ∈ range e, g i l f j =
    ∑ f ∈ range d, ∑ j ∈ range e, ∑ l ∈ range b, ∑ i ∈ range a, g i l f j := by
  rw [sum_comm]; simp only [sum_comm (s := range a) (t := range d), sum_comm (s := range a) (t := range e)]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
theorem rowValue_eq (row) : z.rowValue row = ∑ card ∈ range c, ∑ j ∈ range (stackPlaces z), z.onRun card j * merged z z.onLimb z.onWord card j row := by
  refine sum_congr rfl fun card _ => sum_comm.trans (sum_congr rfl fun j _ => ?_)
  simp only [merged, mul_sum, mul_assoc]
theorem fold_rowValue (f) : foldOf z.blocks f z.rowValue =
    ∑ card ∈ range c, ∑ j ∈ range (stackPlaces z), z.onRun card j * foldOf z.blocks f (merged z z.onLimb z.onWord card j) := by
  rw [funext rowValue_eq]; simp only [foldOf_finsum, foldOf_mul]
theorem value_claim {x : RowClaim.V} (h : Y 0 = claimColumns z x) : (columnsAt x.b z.limbs x.onLimb first).value Y = x.worth z := by
  rw [value_columns, h]; refine sum_congr rfl fun card _ => .trans (sum_congr rfl fun i _ => ?_) sum_comm
  rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
  rw [claimColumns, mul_sum]; exact sum_congr rfl fun _ _ => by simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
theorem value_fold (size : Arr.size.V b = z.width) (hb : ∀ e < z.width, b [e] = z.onWord e) (h : Y 0 = foldColumns z onFold) :
    (columnsAt b z.limbs z.onLimb first).value Y = ∑ f ∈ range 2, onFold f * foldOf z.blocks f z.rowValue := by
  simp only [value_columns, h, size, fold_rowValue, fold_merged, foldColumns, mul_sum, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [sum_comm (s := range 2)]; refine sum_congr rfl fun card _ => (sum_four ..).trans ?_
  iterate 3 refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun e m => by rw [hb e (mem_range.1 m)]; ring
/-- What the first move leaves of the fold. -/
theorem owed_fold {g} (size : Arr.size.V b = z.width) (h : Y 0 = foldColumns z onFold) (word : ∀ e < z.width, Reduced.eq.V y 1 e = onWord e)
    (limb : ∀ l < z.limbs, Reduced.eq.V y 2 l = onLimb l) : y.owed (columnsAt b z.limbs g first) Y =
    ∑ card ∈ range c, ∑ f ∈ range 2, ∑ j ∈ range (stackPlaces z),
      Reduced.coef.V y 0 * Reduced.eq.V y 0 card * onFold f * z.onRun card j * foldPlaces z onLimb onWord [card, f, j] := by
  simp only [owed_columns, h, size, foldPlaces, fold_merged, foldColumns, mul_sum, sum_mul, List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine sum_congr rfl fun card _ => (sum_four ..).trans ?_
  iterate 2 refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun l n => sum_congr rfl fun e m => by rw [word e (mem_range.1 m), limb l (mem_range.1 n)]; ring
/-- What the second move leaves, in terms of the new weights, which z has. -/
theorem owed_foldPlaces (shape : w.shape = [c, 2, stackPlaces z]) (h : Y 0 = foldPlaces z z.onLimb z.onWord)
    (run : ∀ card < c, ∀ j < stackPlaces z, z.onRun card j = Reduced.eq.V y 0 card * Reduced.eq.V y 2 j) :
    y.owed (Summand.dense.V w 1) Y = ∑ f ∈ range 2, Reduced.coef.V y 0 * Reduced.eq.V y 1 f * foldOf z.blocks f z.rowValue := by
  simp only [owed_dense shape, h, foldPlaces, fold_rowValue, mul_sum, List.getElem!_cons_zero, List.getElem!_cons_succ]
  exact sum_comm.trans (sum_congr rfl fun f _ => sum_congr rfl fun card n => sum_congr rfl fun j m => by
    rw [run _ (mem_range.1 n) _ (mem_range.1 m)]; ring)
theorem owed_keptPlaces {rows} (shape : w.shape = [c, c * rows, stackPlaces z]) (h : Y 0 = keptPlaces z z.onLimb z.onWord first rows)
    (run : ∀ card < c, ∀ j < stackPlaces z, z.onRun card j = Reduced.eq.V y 0 card * Reduced.eq.V y 2 j) :
    y.owed (Summand.dense.V w 1) Y = ∑ card ∈ range c, ∑ row ∈ range rows,
      Reduced.coef.V y 0 * Reduced.eq.V y 1 (rows * card + row) * z.rowValue (first + c * row + card) := by
  simp only [owed_dense shape, h, keptPlaces, rowValue_eq, mul_sum, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [sum_comm, KL.sum_range_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun row u => sum_congr rfl fun card n => sum_congr rfl fun j m => by
    rw [run _ (mem_range.1 n) _ (mem_range.1 m), (cut_up (mem_range.1 u)).1, (cut_up (mem_range.1 u)).2]; ring
omit [Decoding] in
theorem cut_places {W n t e : ℕ} (h : e < W) : (W * t + e) / (W * n) = t / n ∧ (W * t + e) % (W * n) = W * (t % n) + e := by
  rw [← Nat.div_div_eq_div_mul, Nat.mod_mul, (cut_up h).1, (cut_up h).2, add_comm]; exact ⟨rfl, rfl⟩
/-- What the first move leaves of a claim: weights on the places t of its part, which has n places a row. -/
theorem owed_claim {x : RowClaim.V} {high a n} {onHigh : ℕ → F} (size : Arr.size.V x.b = high * z.width) (start : x.tensor.first = z.width * a)
    (columns : x.place.2.2.2[x.tensor.part]!.2 = z.width * n) (limb : ∀ l < z.limbs, Reduced.eq.V y 2 l = onLimb l)
    (word : ∀ h < high, ∀ e < z.width, Reduced.eq.V y 1 (z.width * h + e) = onWord e * onHigh h) :
    (y.owed (columnsAt x.b z.limbs x.onLimb first) fun _ => claimColumns z x) =
    ∑ card ∈ range c, ∑ line ∈ range x.a.shape[1]!, ∑ h ∈ range high, let t := a + high * line + h
      Reduced.coef.V y 0 * Reduced.eq.V y 0 card * x.a [card, line] * onHigh h *
        keptPlaces z onLimb onWord x.place.2.1 x.place.2.2.1 [card, ((x.place.2.2.2.take x.tensor.part).map (·.1)).sum + t / n, t % n] := by
  simp only [owed_columns, size, KL.sum_range_mul, claimColumns, keptPlaces, merged, mul_sum, sum_mul, List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine sum_congr rfl fun card _ => .trans (sum_congr rfl fun h u => ?_) sum_comm
  refine (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun line _ => sum_comm.trans ?_))
  refine sum_congr rfl fun l v => sum_congr rfl fun e m => ?_
  rw [word h (mem_range.1 u) e (mem_range.1 m), limb l (mem_range.1 v), Stack.V.read, columns, start,
    show z.width * a + high * z.width * line + (z.width * h + e) = z.width * (a + high * line + h) + e by ring,
    (cut_places (mem_range.1 m)).1, (cut_places (mem_range.1 m)).2]
  ring
omit [Decoding] in
/-- A part's weights T, laid on rows and places. -/
theorem sum_part {rows places R n F₀ : ℕ} (room : F₀ + R ≤ rows) (fit : n ≤ places) (T : ℕ → F) (M : ℕ → ℕ → F) :
    ∑ row ∈ range rows, ∑ place ∈ range places, (∑ r ∈ range R, ∑ j ∈ range n,
      ((if row = F₀ + r then 1 else 0) * if place = j then 1 else 0) * T (n * r + j)) * M row place =
    ∑ i ∈ range (R * n), T i * M (F₀ + i / n) (i % n) := by
  simp only [sum_mul]; rw [sum_four, KL.sum_range_mul]
  refine sum_congr rfl fun r u => sum_congr rfl fun j v => ?_
  have u := mem_range.1 u; have v := mem_range.1 v
  simp [(cut_up v).1, (cut_up v).2, show F₀ + r < rows by omega, show j < places by omega]
omit [Decoding] in
theorem sum_byPart {α} (l : List α) (part : α → ℕ) {n} (h : ∀ a ∈ l, part a < n) (f : α → F) :
    ∑ p ∈ range n, ((l.filter (part · = p)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun b m => h b (by simp [m]), ← sum_tied (h a (by simp)) fun _ => f a, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by by_cases e : part a = p <;> simp [e, eq_comm (a := p)]
/-- The first limb lies where the layout says. -/
theorem read_cellOf (place : ℕ × ℕ × ℕ × List (ℕ × ℕ)) (part card e) : let q := cellOf place.2.1 place.2.2.1 place.2.2.2 c (z.oracle.code.length / c) part card e
    z.read place part card 0 e = z.oracle.value [z.oracle.code.randomness + q[0]!, q[1]!] := by
  simp [Stack.V.read, Stack.V.entry, cellOf, add_assoc]
end Readable.Direct
