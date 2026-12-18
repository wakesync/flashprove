-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Row values, and the point at which u's masked weights are read (Protocol/Stage). -/
import Direct.StageBelow
import Direct.QueryPoint
import Direct.ReduceAll
import Direct.RegionAddress
import Direct.RegionLaws
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Stand Sumcheck
variable [Setting] {γ γ' : Ghost} {w w' : All} {r r' : F} {P P' : Prop}
local notation "c" => cardCount
def All.withD (w : All) (d : QueryState.V) : All := (w.1, w.2.b, d, w.2.i, w.2.o, w.2.s)
theorem Ghost.Step.cast {a a'} (h : γ.Step w r γ' w' r' P) (e : a = r) (e' : a' = r') (p : P → P') : γ.Step w a γ' w' a' P' :=
  e ▸ e' ▸ ⟨h.later, h.fine, fun k => (h.holds k).imp_right p⟩
theorem has_kept {S : Stages.V} {t id : ℕ} {y z} : Stages.V.Has { S with rowValues := S.rowValues.alter t fun l => some (l.getD [] ++ [z]) } id y ↔
    S.Has id y ∨ id = t ∧ y = z := by
  simp only [Stages.V.Has, Assoc.get?_alter]; split
  · subst id; cases S.rowValues[t]? <;> simp
  · simp [*]
/-- What the reduction of u's sheet leaves. -/
theorem Sumcheck.HandedFor.point {y u left} (h : HandedFor y (some u) left) (pos : 0 < y.maskedWeights) : let r := left.head!
    left ≠ [] ∧ r.weights[0]!.shape = [c] ∧ r.weights[1]!.shape = [y.oracle.rows] ∧ r.weights[2]!.shape = [y.columns] ∧
      r.points[2]!.length = log2 y.columns ∧ ∀ i < y.columns, Reduced.eq.V r 2 i = eqAtV r.points[2]! i := by
  obtain ⟨-, _ | ⟨a, ws⟩, k, ne, shape, -, moved⟩ := h; · exact absurd rfl ne
  obtain _ | @⟨_, r, _, _, ⟨is, -, rounds, -⟩, -⟩ := moved.left
  replace shape : a.shape = _ := shape
  have z : rowSummand.V y.maskedWeights a 1 = _ := if_pos pos
  simp only [Function.uncurry, z, Summand.dense.V, shape] at is rounds
  have p : r.points[2]! = k.take (log2 y.columns) := by rw [is.points]; simp [Summand.placed.V, stacked, Dim.point.V]
  have le : log2 y.columns ≤ k.length := by simp [Summand.rounds.V, stacked] at rounds; omega
  refine ⟨nofun, (is.byCard rfl rfl (a := 0) (by simp [stacked])).1, (is.byCard rfl rfl (a := 1) (by simp [stacked])).1,
    (is.byCard rfl rfl (a := 2) (by simp [stacked])).1, (congrArg _ p).trans (List.length_take_of_le le), fun i hi => ?_⟩
  refine ((is.byCard rfl rfl (a := 2) (by simp [stacked])).2 i hi).trans ?_
  rw [show (r :: _).head! = r from rfl, p]
  exact (eqAtV_take (first := 0) (n := log2 y.columns) (r := k) (by omega) i).symm
/-- Squares with masked weights end at the same point. -/
theorem Sumcheck.HandedFor.squares {y u left} (h : HandedFor y (some u) left) (cards : c ∣ 64) : let r := left.head!; let q := left[1]!; let eq := Reduced.eq.V
    ∑ card ∈ range c, eq r 0 card = 1 ∧ (q.coefs.length = 2 → log2 (Arr.size.V q.weights[1]!) = log2 y.oracle.rows → 1 < min y.maskedWeights left.length ∧
      Arr.size.V q.weights[2]! = y.columns ∧ (∀ i < c, eq q 0 i = eq r 0 i) ∧ (∀ i < y.columns, eq q 2 i = eq r 2 i) ∧
      ∀ i < Arr.size.V q.weights[1]!, i < y.oracle.rows → eq q 1 i = eq r 1 i) := by
  obtain ⟨-, _ | ⟨a, ws⟩, k, ne, shape, shapes, moved⟩ := h; · exact absurd rfl ne
  obtain _ | @⟨_, r, _, _, ⟨is, -⟩, rest⟩ := moved.left
  have row {w R p q} (shape : ArrV.shape w = [c, R, y.columns]) (is : IsLeft (Summand.placed.V (rowSummand.V y.maskedWeights w p) k.length) k q) :
      ∀ i < R, Reduced.eq.V q 1 i = eqOn (pointOf k) (log2 y.columns) (log2 R) i := by
    have dims : (rowSummand.V y.maskedWeights w p).dims = stacked [c, R, y.columns] := by unfold rowSummand.V; split <;> exact congrArg (stacked · 0) shape
    have := is.byCard (a := 1) (by unfold rowSummand.V; split <;> rfl) (by unfold rowSummand.V; split <;> rfl) (dims ▸ (by decide : 1 < 3))
    simpa [dims, stacked] using this.2
  obtain ⟨-, -, r₀, r₂⟩ := left_row shape is
  refine ⟨?_, fun two long => ?_⟩
  · obtain ⟨j, -, e⟩ := (Nat.dvd_prime_pow (m := 6) Nat.prime_two).1 cards
    refine (sum_congr rfl fun i m => r₀ i (mem_range.1 m)).trans ?_
    rw [e, log2_pow]; exact sum_eqF ..
  obtain _ | ⟨b, ws⟩ := ws; · cases rest; cases two
  obtain _ | @⟨_, q, _, _, ⟨is', -⟩, -⟩ := rest
  obtain ⟨R, shape'⟩ := shapes b (by simp)
  obtain ⟨q₁, q₃, q₀, q₂⟩ := left_row shape' is'
  refine ⟨lt_min (by_contra fun n => ?_) (by simp), q₃, fun i m => (q₀ i m).trans (r₀ i m).symm, fun i m => (q₂ i m).trans (r₂ i m).symm,
    fun i m n => (row shape' is' i (q₁ ▸ m)).trans ((row shape is i n).trans (by rw [← long, ← q₁]; rfl)).symm⟩
  rw [Function.uncurry, show rowSummand.V _ _ _ = _ from if_neg n] at is'
  cases (is'.masked rfl).symm.trans two
theorem one_sheet [Decoding] {μ o s} (h : Oracles.V.Fine μ o s) {y z} (m : y ∈ o.sheets) (n : z ∈ o.sheets) (e : y.all.key = z.all.key) : y = z := by
  by_contra ne
  have : Std.Symm (Function.onFun List.Disjoint fun y : SheetState.V => y.all.key :: y.dealt.map (·.2.key)) := ⟨fun _ _ => List.Disjoint.symm⟩
  exact (List.nodup_flatMap.1 h.apart).2.forall (Array.mem_toList_iff.2 m) (Array.mem_toList_iff.2 n) ne (.head _) (e ▸ .head _)
theorem exists_power [Decoding] {μ o s} (h : Oracles.V.Fine μ o s) (v : SecretV) :
    ∃ p, ∀ y ∈ o.sheets, ∀ u ∈ some v, SecretV.key u = y.all.key → y.maskedWeights = p := by
  by_cases e : ∃ y ∈ o.sheets, v.key = y.all.key; swap; · exact ⟨0, by rintro y m _ ⟨⟩ k; exact absurd ⟨y, m, k⟩ e⟩
  obtain ⟨z, n, e⟩ := e
  exact ⟨_, by rintro y m _ ⟨⟩ k; rw [one_sheet h m n (k ▸ e)]⟩
section
variable [Judge] {L : Layout} {f : Folded.V} {q : Queries.V} {p : PointOfU.V} {s : State} (lies : f.Lies L)
include lies
theorem dot_spots (ok : q.Ok) (of : q.toFolded = f) (g) : L.dot (q.layout.onSpots q.g q.digit q.weights) g = q.onU g := by
  rw [Layout.dot, lies.sides, lies.numbers, ← of]; exact Layout.sum_onSpots _ ok.lies.ok ok.g _ _
theorem row_queried (ok : q.Ok) (of : q.toFolded = f) (μ) : q.u μ = L.row (f.u.at μ) := by
  rw [Queries.V.u, of]; unfold Layout.row; rw [ok.lies.cards, lies.cards]
/-- The point, and what the reduction has left of masked weights T. -/
theorem wp_pointOfLeft (lies' : Lies L f) (start : ∀ y card side b i, f.u.entry y [card, side, b, i] = L.start y [card, side, b, i]) {y left}
    (h : HandedFor y (some f.u) left) (pos : 0 < y.maskedWeights) : let r := left.head!
    wp (Folded.pointOf.V f r) s fun p s' => s' = s ∧ r.weights[0]!.shape = [c] ∧ p.high.shape = [L.sides, L.numbers / 512] ∧
      (∀ card < c, ∀ i < 512 / c, p.low [512 / c * card + i] =
        Reduced.coef.V r 1 * Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take (log2 (512 / c))) i) ∧
      ∃ To : OnPages.V → Addressed.V → Prop, (∀ x s, x.Fits L f → wp (OnPages.toAddresses.V x f r left[1]!) s fun a s' => s' = s ∧ To x a) ∧
      ∀ xs l, List.Forall₂ To xs l → (∀ a ∈ l, a.Fits) ∧ ∀ T H (μ : Meanings), H 0 = L.onSheet (T + (xs.map (·.linear L f)).sum) →
        H 1 = L.onSheet (xs.map (·.squares)).sum → (∀ n < y.maskedWeights, 1 < n → H n = 0) → let u := L.row (f.u.at μ)
        hiddenNet H (μ f.u.key) y.maskedWeights left + (xs.map (·.worth L f u (u * u))).sum = L.dot T p.row - L.dot T u + (l.map (·.worth)).sum := by
  obtain ⟨total, squares⟩ := h.squares (lies.cards.symm.dvd.trans lies.ok.cards)
  obtain ⟨ne, w₀, w₁, w₂, long, eq⟩ := h.point pos
  obtain ⟨⟨_, ⟨⟩, -, room⟩, -⟩ := h
  have cards : L.cards = c := lies.cards
  replace room : L.sides * (L.numbers / 512) * (512 / L.cards) ≤ y.oracle.rows * y.columns := by simpa [lies'.shape, mul_assoc] using room
  refine wp_mono (wp_pointOf lies' w₁ w₂ room long eq) fun p _ ⟨e, high, _, low, read⟩ => ⟨e, w₀, high, cards ▸ low, _,
    fun x s fits => wp_toAddresses lies' fits cards w₁ w₂ room long eq total, fun xs l all => ⟨by induction all <;> simp_all,
    fun T H μ zero one more => ?_⟩⟩
  intro u
  obtain ⟨a, left, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp only [show (a :: left).head! = a from rfl] at *
  generalize hq : (a :: left)[1]! = q at *
  let P := a.onU L y.columns; let T' := T + (xs.map (·.linear L f)).sum; let S := (xs.map (·.squares)).sum
  have point w : L.dot w p.row = Reduced.coef.V a 1 * L.dot w P := by simp only [P, ← read, ← Layout.dot_point lies.ok room, mul_sum, mul_assoc]
  have power n : L.row (f.u.at μ n) = L.row (L.start (μ f.u.key · ^ n)) := funext₂ fun _ _ => start ..
  have worth : (l.map (·.worth)).sum = (xs.map (·.values)).sum + L.dot (xs.map (·.linear L f)).sum p.row + Reduced.coef.V q 1 * L.dot S P := by
    simp only [point, S, Layout.dot_sum, ← List.sum_map_mul_left, ← List.sum_map_add]; clear * - all
    induction all with | nil => rfl | cons a _ ih => simp only [List.map_cons, List.sum_cons, a.2.2, ih]; rfl
  suffices hiddenNet H (μ f.u.key) y.maskedWeights (a :: left) = L.dot T' p.row - L.dot T' u + (Reduced.coef.V q 1 * L.dot S P - L.dot S (u * u)) by
    rw [this, worth, Layout.dot_add, Layout.dot_add]
    simp only [OnPages.V.worth, List.sum_map_add, ← Layout.dot_sum, S]; ring
  rw [hiddenNet, ← add_sum_erase (a := 0) _ _ (by simp [pos])]
  refine congrArg₂ _ ?_ ?_
  · rw [← read, show u = _ from power 1, ← Layout.dot_sheet lies.ok _ _ room, cards]
    simp only [List.getElem!_cons_zero, Arr.size.V, w₁, w₂, List.prod_singleton, sum_pieces y.oracle.rows, sub_mul, sum_sub_distrib, zero,
      mul_comm (L.onSheet ..), zero_add, T']
  have off n (m : n ∈ (range (min y.maskedWeights (a :: left).length)).erase 0) (ne : n ≠ 1) : H n = 0 := by
    rw [mem_erase, mem_range] at m; exact more n (by omega) (by omega)
  have ahead : L.Ahead S (Arr.size.V q.weights[1]! * y.columns) :=
    .sum (List.forall_mem_map.2 (by clear * - all; induction all <;> simp_all only [List.forall_mem_cons, and_self, implies_true, List.not_mem_nil, false_imp_iff]))
  obtain _ | ⟨first, -⟩ := all
  · refine (sum_eq_zero fun n m => ?_).trans (by simp [S, Layout.dot])
    by_cases e : n = 1 <;> simp [e, off n m, one, Layout.onSheet]
  obtain ⟨lt, wide, q₀, q₂, q₁⟩ := squares first.2.1.1 first.2.1.2.1
  rw [sum_eq_single_of_mem 1 (by simpa using lt) fun n m ne => by simp [off n m ne], ← lies'.square, power, ← ahead.dot lies.ok, show L.dot S P = _ from (ahead.dot lies.ok _).symm]
  simp only [hq, wide, cards, sum_pieces (Arr.size.V _), mul_sum, ← sum_sub_distrib, one]
  refine sum_congr rfl fun card u => sum_congr rfl fun row v => sum_congr rfl fun i t => ?_
  rw [mem_range] at u v t
  by_cases lt : row < y.oracle.rows
  · simp only [q₀ _ u, q₁ _ v lt, q₂ _ t, List.getElem!_cons_zero, List.getElem!_cons_succ, two_digits t]; ring
  · rw [show L.onSheet S [card, y.columns * row + i] = 0 from if_neg (room.trans (by rw [mul_comm]; exact (Nat.mul_le_mul_left _ (not_lt.1 lt)).trans (Nat.le_add_right ..))).not_gt]; ring
theorem wp_deferAt {x : IndexState.V} {y : Owed.V} {o} (h : x.Fine s) (some : x.signs.isSome) (fits : y.A.Fits c) (room : L.numbers ≤ y.A.places)
    (shape : p.high.shape = [L.sides, L.numbers / 512]) : wp (deferOnIndex.V y p) (x, o, s) fun _ z => ∃ d, let x' := { x with deferred := d }
      z = (x', o, s) ∧ x'.Fine s ∧ ∀ μ, let K (side n : ℕ) := y.A.dot y.W (y.A.signed Setting.string c (x.σ μ) side n)
      x'.owed μ = x.owed μ + (L.dot K p.row - 2⁻¹ * y.weight [] * ∑ side ∈ range L.sides, ∑ n ∈ range y.A.places, K side n) := by
  have blocks := Layout.blocks_eq lies.ok; have run : c * (512 / c) = 512 := by have := Layout.run_eq lies.ok; rwa [lies.cards] at this
  refine wp_mono (wp_deferOnIndex h some fits (by have := lies.ok.sides; simp [shape]; omega) (by rw [shape]; exact blocks.le.trans room)) ?_
  rintro _ ⟨x', _⟩ ⟨rfl, fine, e, owed⟩
  refine ⟨_, congrArg (·, _) e, e ▸ fine, fun μ => (congrArg (·.owed μ) e).symm.trans ((owed μ).trans ?_)⟩
  have half : ((prime / 2 : ℕ) : F) = -2⁻¹ := neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by
    have : ((prime / 2 * 2 + 1 : ℕ) : F) = 0 := ZMod.natCast_self prime
    rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_ofNat] at this; linear_combination -this))
  rw [half, neg_mul, neg_mul, ← sub_eq_add_neg, shape]
  refine congrArg _ (congrArg (· - _) (sum_congr rfl fun side _ => ?_))
  conv_rhs => rw [← blocks, sum_pieces]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← congrArg range run, sum_pieces]
  refine sum_congr rfl fun card hc => sum_congr rfl fun l hl => ?_
  have lt : 512 / c * card + l < 512 := (digits_lt (mem_range.1 hc) (mem_range.1 hl)).trans_eq run
  rw [PointOfU.V.row, (two_digits lt).1, (two_digits lt).2, mul_comm, add_assoc]; rfl
end
variable (h : γ.Fine w)
include h
theorem Ghost.Fine.stepD {d a b} (fine : d.Fine w.2.s) (alike : SameQueries w.2.d d) (owed : d.owed γ.μ + b = w.2.d.owed γ.μ + a) :
    γ.Step w (r + a) γ (w.withD d) (r + b) := by
  refine h.stepLow { Low.Later.refl (u := w.2) with queries j q m := ?_, links := alike.2.2 ▸ List.Subset.refl _ } alike.1 { h.low with d := fine }
    fun ⟨x, y⟩ => ⟨⟨by convert x using 1; linear_combination -owed, y⟩, trivial⟩
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.1 m; obtain ⟨l, e⟩ := alike.2.1 j
  have lt' : j < d.queries.size := alike.1 ▸ lt
  exact ⟨l, (Array.getElem?_eq_getElem lt').trans (congrArg _ (by simpa [lt, lt'] using e))⟩
theorem wp_keep {t z} (table : z.table.id = t.id) (fine : z.Fine γ.μ γ.θ w.2.s) (new : ∀ id y, w.1.Has id y → y.z.key ≠ z.z.key) :
    wp (keep.V t z) w fun _ w' => (∀ r, γ.Step w r γ w' r) ∧ w' = ({ w.1 with rowValues := w'.1.rowValues }, w.2) ∧
      ∀ id y, w'.1.Has id y ↔ w.1.Has id y ∨ id = t.id ∧ y = z := by
  refine wp_modifyGet ⟨fun r => ⟨{ Ghost.Later.refl (γ := γ) (w := w) with }, { h with rows id a m := ?_ }, (⟨·, trivial⟩)⟩, rfl, fun _ _ => has_kept⟩
  rcases has_kept.1 m with m | ⟨rfl, rfl⟩
  · exact (h.rows id a m).imp_right (.imp_right fun b id' a' m' e => (has_kept.1 m').elim (b id' a' · e) fun p => (new id a m (p.2 ▸ e)).elim)
  · exact ⟨table, fine, fun id' a' m' e => (has_kept.1 m').elim (fun p => (new _ _ p e.symm).elim) (·.2.symm)⟩
theorem wp_rowValues {t onPlace onLane} : wp (rowValues.V t onPlace onLane) w fun z w' => ∃ γ', (∀ r, γ.Step w r γ' w' r) ∧
    z.entry = id ∧ z.shape = [c, t.J1, t.J2, Table.rows.V t] ∧ γ'.μ z.key = t.slab.read c (onPlace · * onLane ·) γ.θ ∧
    w'.1.onU = w.1.onU ∧ (∀ id y, w'.1.Has id y → id = t.id ∨ w.1.Has id y) ∧ w'.2.s.Fixed z.key := by
  refine wp_bind (wp_fromP (wp_bind (wp_pure (wp_then (wp_newSecret h.low.o.state.1) fun z s ⟨g, shape, entry, odd, low, high⟩ => wp_pure ?_))))
  let μ := Function.update γ.μ z.key (t.slab.read c (onPlace · * onLane ·) γ.θ)
  have new : ¬w.2.s.Fixed z.key := fun m => m.1.not_ge low
  have k : Keeps γ.μ w.2.s μ s := (g.toKeeps _).update new _
  have step r := h.stepP (r := r) (a := 0) (b := 0) (P := True) g k (fun k e => Function.update_of_ne (by rw [Nat.even_iff] at e; omega) ..)
    fun e => ⟨by rwa [g.worth, h.low.o.state.1.worth k, Pi.zero_apply, add_zero] at e, trivial⟩
  have fixed : s.Fixed z.key := ⟨high, fun m => (h.low.o.pending _ (g.pending ▸ m)).2.not_ge low⟩
  refine wp_then (wp_keep (step 0).fine rfl ⟨⟨entry, odd, fixed, shape⟩, Function.update_self ..⟩
    fun id y m e => new (e ▸ (h.rows id y m).2.1.z.2.2.1)) fun _ w' ⟨a, e, has⟩ => wp_pure ⟨_, fun r =>
      ((step r).trans (a _)).cast (add_zero r).symm (add_zero r).symm fun _ => trivial, entry, shape, Function.update_self .., by rw [e]; rfl,
      fun id y m => ((has id y).1 m).symm.imp_left And.left, by rw [e]; exact fixed⟩

/-- **The masked weights on u** are read at the point that the reduction of its sheet leaves. -/
theorem wp_reduceBeside {sheet beside} (Y) : wp (reduceAll.V sheet beside) w fun rode w' => (∃ k, Moved beside k rode) ∧
    ∃ γ', γ.Step w (r + valueAll beside Y) γ' w' (r + owedAll beside Y rode) ∧ w'.1.rowValues = w.1.rowValues := by
  obtain ⟨p, power⟩ := exists_power h.low.o w.1.before.u
  have use H := h.spec (spec_reduce (sheet := sheet) (wordsOnly := false) (beside := beside) Y H p power) r
  refine wp_bind (wp_fromD (wp_get (wp_bind (wp_get (wp_bind (wp_fromP (wp_ghost (wp_bind (wp_get ?_)))))))))
  simp only [List.splitAt_eq, add_comm _ (owedAll ..), ← add_assoc] at use ⊢
  simp only [add_comm (owedAll ..)] at use ⊢
  have waits := h.onU
  cases e : w.1.onU <;> rw [e] at waits
  · refine wp_then (use 0) ?_
    rintro all _ ⟨μ, o, s, rfl, ⟨-, -, moved, -⟩, step⟩
    revert step; cases all.take _ <;> intro step
    · exact wp_bind (wp_pure (wp_pure ⟨moved, _, step.cast rfl (add_zero _).symm id, rfl⟩))
    · rw [List.forIn_cons]; exact wp_bind (wp_bind (wp_bind (wp_modifyGet (wp_elim (fun _ => wp_bind (wp_fromP wp_fail)) fun _ a => by cases e.symm.trans a))))
  rename_i x
  obtain ⟨L, H, u⟩ := waits
  obtain ⟨q, hq⟩ : ∃ q, w.2.d.queries[x.stage]! = q := ⟨_, rfl⟩
  let K μ (side n : ℕ) := x.syndromes.A.dot x.syndromes.W (x.syndromes.A.signed Setting.string c (w.2.signs μ) side n)
  let T := H + K γ.μ + q.layout.onSpots q.g q.digit q.weights
  let W p := if 1 < p then 0 else L.onSheet (if p = 0 then T + (x.pages.map (·.linear L w.1.before)).sum else (x.pages.map (·.squares)).sum)
  refine wp_then (use W) ?_
  rintro all _ ⟨μ, o, s, rfl, ⟨-, -, moved, handed⟩, step⟩
  generalize r + valueAll beside Y = r₀ at step ⊢
  revert handed step; rcases all.take _ with _ | ⟨left, rest⟩ <;> intro handed step <;> generalize hr : r + owedAll .. = r at step
  · exact wp_bind (wp_pure (wp_pure ⟨moved, _, hr ▸ step.cast rfl (add_zero r).symm id, rfl⟩))
  obtain ⟨y, m, -, pos, handed⟩ := handed left (.head _)
  obtain rfl := let ⟨⟨_, e, key, _⟩, _⟩ := handed; power y m _ e key
  let v : All := ({ w.1 with onU := none }, (w.withO o s).2)
  have free r : Ghost.Step { γ with μ } (w.withO o s) r { γ with μ, onU := w.1.owed } v (r + γ.onU - w.1.owed) := ⟨⟨.refl, ⟨rfl, rfl, rfl, .rfl⟩, ⟨rfl, rfl⟩,
    rfl, rfl, rfl, rfl⟩, { step.fine with plain := { step.fine.plain with }, onU := rfl }, fun k => ⟨⟨sub_add_cancel (r + γ.onU) _ ▸ k.1, k.2⟩, trivial⟩⟩
  have f₀ := (free 0).fine
  rw [List.forIn_cons]
  refine wp_bind (wp_bind (wp_bind (wp_modifyGet (wp_elim (fun a => by cases e.symm.trans a) fun _ a => ?_))))
  cases e.symm.trans a
  refine wp_bind (wp_fromD (wp_get (wp_bind (wp_fromP (wp_require fun lt => wp_bind (wp_get (wp_bind (wp_fromP
    (wp_mono (wp_pointOfLeft u.lies' u.lies u.u.2.2 handed pos) ?_)))))))))
  rintro pt _ ⟨rfl, w₀, high, low, To, each, net⟩
  replace lt : x.stage < w.2.d.queries.size := of_decide_eq_true lt
  have ok := hq ▸ h.low.d.1.1 _ (get_mem lt)
  have of : q.toFolded = w.1.before := u.stage.2 q (by simp [← hq, lt])
  have row : q.u μ = L.row (w.1.before.u.at γ.μ) := by rw [row_queried u.lies' ok of, step.later.low.keeps.at u.u.2.1]
  refine wp_bind (wp_fromP (wp_mono (u.chain _ pt _ f₀.low.o.state.1 w₀ low) fun _ s₁ g => ?_))
  have s₁ r := f₀.gains g r
  refine wp_bind (wp_fromD (wp_lift (wp_mono (wp_deferAt (x := w.2.i) u.lies' (s₁ 0).fine.low.i.1 u.matrix.1 u.matrix.2.2.1 u.matrix.2.2.2 high) ?_)))
  rintro _ _ ⟨i, rfl, fine, owed⟩
  have s₂ r := (s₁ 0).fine.stepI (i := { w.2.i with deferred := i }) (r := r + (q.onU pt.row - q.onU (q.u μ))) (fun _ => rfl) rfl fine (owed μ)
  refine wp_bind (wp_fromD (wp_mono (wp_deferOnU (s₂ 0).fine.low.d lt hq pt) ?_))
  rintro _ _ ⟨d, rfl, fine, alike, -, owed⟩
  have s₃ r := (s₂ 0).fine.stepD (r := r) (a := q.onU pt.row - q.onU (q.u μ)) (b := 0) fine alike (by
    have : _ = _ + q.onU pt.row := owed μ
    linear_combination this)
  refine wp_then (wp_mapM_each (· = _) To rfl fun y m _ e => e ▸ wp_fromP (wp_mono (each y _ (u.pages y m)) fun _ _ k => ⟨k.2, k.1 ▸ rfl⟩)) ?_
  rintro l _ ⟨pages, rfl⟩
  obtain ⟨fits, net⟩ := net _ _ pages; replace net := eq_sub_of_add_eq (net T W γ.μ rfl rfl fun _ _ e => if_pos e)
  refine wp_bind (wp_modifyGet (wp_pure ?_))
  cases rest; swap
  · simp only [List.forIn_cons]; exact wp_bind (wp_bind (wp_modifyGet (wp_bind (wp_fromP wp_fail))))
  have all := step.trans (((free _).cast rfl ?_ id).trans ((s₁ _).trans ((s₂ _).trans (s₃ (r + (l.map (·.worth)).sum)))))
  · subst hr; exact wp_pure (wp_pure ⟨moved, { γ with μ, onU := w.1.owed + (l.map (·.worth)).sum }, ⟨{ all.later with }, { all.fine with
      plain := { all.fine.plain with 
        addressed := List.forall_mem_append.2 ⟨h.plain.addressed, fits⟩
        only := List.forall_mem_append.2 ⟨h.plain.only, fun _ m => let ⟨y, k, _⟩ := mate_of pages m; (u.pages y k).region.classed⟩ }, onU := by simp [Stages.V.owed, v, All.withD, All.withI, All.withO] },
      fun k => ⟨(all.holds ⟨by rw [add_zero, add_right_comm, add_assoc]; exact k.1, k.2⟩).1, trivial⟩⟩, rfl⟩)
  have signs : K μ = K γ.μ := by simp only [K, ← step.later.low.signs_eq h.low u.matrix.1]; rfl
  simp only [List.map_singleton, List.sum_singleton, Option.elim, net, T, Layout.dot_add, dot_spots u.lies' ok of, u.worth, ← row]
  change _ + (L.dot (K μ) _ - _ * ∑ side ∈ _, ∑ n ∈ _, K μ side n) + _ = _
  rw [signs]; ring
theorem wp_reduceAll {sheet} : wp (reduceAll.V sheet []) w fun _ w' => ∃ γ', γ.Step w r γ' w' r ∧ w'.1.rowValues = w.1.rowValues :=
  wp_mono (wp_reduceBeside h 0) fun _ _ ⟨_, γ', a, b⟩ => ⟨γ', a.cast (add_zero r).symm (add_zero r).symm id, b⟩
theorem wp_beginBeside {beside} (Y) : wp (beginRootC.V beside) w fun x w' => (∃ k, Moved beside k x.2) ∧
    ∃ γ', γ.Step w (r + valueAll beside Y) γ' w' (r + owedAll beside Y x.2) ∧ w'.1.rowValues = w.1.rowValues :=
  wp_then (h.spec spec_newSheet (r + valueAll beside Y)) fun _ _ ⟨_, _, _, e, _, a⟩ => wp_then (wp_reduceBeside a.fine Y) fun _ _ ⟨k, _, b, d⟩ =>
    wp_pure ⟨k, _, ((a.cast (add_zero _).symm (add_zero _).symm id).trans b).cast rfl rfl fun _ => trivial, by rw [d, e]; rfl⟩
theorem wp_beginRootC : wp (beginRootC.V []) w fun _ w' => ∃ γ', γ.Step w r γ' w' r ∧ w'.1.rowValues = w.1.rowValues :=
  wp_then (h.spec spec_newSheet r) fun _ _ ⟨_, _, _, e, _, a⟩ => wp_then (wp_reduceAll a.fine) fun _ _ ⟨_, b, d⟩ =>
    wp_pure ⟨_, (a.trans b).cast (add_zero r).symm (add_zero r).symm fun _ => trivial, by rw [d, e]; rfl⟩
end Readable.Direct
