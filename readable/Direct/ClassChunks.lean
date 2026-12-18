-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sets on rows of tiles. -/
import Direct.NeatWords
import Direct.SetsPoints
import Direct.Sheet
import Direct.TilesClaim
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Menu.Chunk
open Direct Finset Products
local notation "c" => cardCount
local notation "𝔽" => Direct.F
variable [Setting] (y : Chunk)
/-- The set of a tile's tensor. -/
def setAt (t : ℕ) : Option Values := (y.sets.zipIdx.find? (y.area.mark ·.2 t = 1)).bind (·.1)
abbrev tile (row : ℕ) : ℕ := y.first * y.along + row
structure Fine : Prop where
  (tree : y.tree.Fine) (area : y.area ∈ y.tree.areas) (sets : y.sets.length = y.area.tensors.length)
  rows : 0 < y.rows ∧ y.first + y.rows ≤ y.area.rows
def One : Prop := ∀ t < y.area.tiles, ∃ o : Option ℕ, ∀ i < y.area.tensors.length, y.area.mark i t = if o = some i then 1 else 0
def Marked (points : Values → SetPoints.V) (counts : ℕ → 𝔽) (x : ℕ → ℕ → 𝔽) : Prop := ∀ row < y.member.rows,
  counts row = ind (y.setAt (y.tile row)).isSome ∧ ∀ j < 2, ∀ own ∈ y.setAt (y.tile row), x j row = (points own).x j
variable {y} (h : y.Fine)
include h
theorem Fine.tiles : y.area.tiles = y.area.rows * y.along ∧ 0 < y.along := by
  obtain ⟨a, b⟩ := h.tree.fits.1 _ h.area
  exact ⟨Nat.mul_div_assoc _ a.tile, Nat.div_pos (Nat.le_of_dvd (a.places ▸ by positivity) a.tile) (by positivity)⟩
theorem Fine.lt {row} (lt : row < y.member.rows) : y.tile row < y.area.tiles := by
  have := Nat.mul_le_mul_right y.along h.rows.2; rw [h.tiles.1]; rw [add_mul] at this; exact (Nat.add_lt_add_left lt _).trans_le this
variable (one : y.One) {t : ℕ} (lt : t < y.area.tiles)
include one lt
theorem Fine.set_iff {own} : y.setAt t = some own ↔ ∃ i, y.sets[i]? = some (some own) ∧ y.area.mark i t = 1 := by
  refine ⟨fun e => ?_, fun ⟨i, a, b⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 e
    exact ⟨q.2, b ▸ List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some a), by simpa using List.find?_some a⟩
  obtain ⟨o, k⟩ := one t lt
  replace k i z (a : y.sets[i]? = some z) (b : y.area.mark i t = 1) : o = some i := by
    simpa [k i (h.sets ▸ (List.getElem?_eq_some_iff.1 a).1)] using b
  obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := (y.area.mark ·.2 t = 1)).2 ⟨_, List.mem_zipIdx_iff_getElem?.2 (show _ = some (_, i).1 from a), by simpa⟩)
  have m := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_find?_eq_some e)
  obtain rfl : q.2 = i := Option.some.inj ((k _ _ m (by simpa using List.find?_some e)).symm.trans (k _ _ a b))
  rw [setAt, e]; exact Option.some.inj (m.symm.trans a)
theorem Fine.marks {hot : ℕ → ℕ → 𝔽} (is : ∀ i < y.area.tensors.length, hot i t = y.area.mark i t) (own) :
    ((y.sets.zipIdx.filter (·.1 = some own)).map (hot ·.2 t)).sum = ind (y.setAt t = some own) := by
  obtain ⟨o, k⟩ := one t lt
  have f (l : List (Option Values × ℕ)) : ((l.filter (·.1 = some own)).map (hot ·.2 t)).sum = (l.map fun q => if q.1 = some own then hot q.2 t else 0).sum := by
    induction l <;> simp_all [List.filter_cons]; split <;> simp_all
  rw [h.set_iff one lt, f, sum_map_get, List.length_zipIdx,
    sum_congr rfl (g := fun i => if o = some i then ind (y.sets[i]? = some (some own)) else 0) fun i m => by
      have := mem_range.1 m; simp [this, is i (h.sets ▸ this), k i (h.sets ▸ this), ind, ← ite_and, and_comm]]
  rw [show (∃ i, _) = ∃ i ∈ o, y.sets[i]? = some (some own) from propext (exists_congr fun i => and_comm.trans (and_congr_left fun a => by
    simp [k i (h.sets ▸ (List.getElem?_eq_some_iff.1 a).1)]))]
  obtain _ | i := o <;> simp
  exact fun a => by simp [a]
theorem Fine.sum (g : Values → 𝔽) : (y.sets.reduceOption.eraseDups.map fun own => ind (y.setAt t = some own) * g own).sum = (y.setAt t).elim 0 g := by
  rw [← List.sum_toFinset _ (nodup_dedup _)]
  cases e : y.setAt t; · simp
  obtain ⟨i, a, -⟩ := (h.set_iff one lt).1 e
  simp [ind, List.reduceOption_mem_iff, List.mem_of_getElem? a]
omit lt
theorem Fine.marked [Judge] {points name factors k s} (fine : State.Fine s) : let u := Member.trees.V y.member name factors k
    wp (marked.V y points u) s fun p s' => ∃ δ : 𝔽, Gains s s' (fun _ => δ) ∧ p.1.Fine ∧ { u with counts := p.1.counts }.Like p.1 ∧
      y.Marked points p.1.counts p.2 ∧ ∀ leaf : Leafage, (∀ card j row i, y.setAt (y.tile row) = none → leaf card j row i = 1) →
        u.worth c leaf = δ + p.1.worth c leaf := by
  intro u
  refine wp_bind (once_marks.gives.wp fun hot is => wp_bind ((AtOnce.mapM fun _ _ => .vector).gives.wp fun ms a => wp_bind (wp_define_clip fun used _ b =>
    wp_bind (wp_define fun x _ d => wp_bind (wp_pure (wp_then (wp_addKnown fine) fun _ _ g => wp_pure ?_))))))
  replace a t (lt : t < y.area.tiles) : ms.map (· [t]) = y.sets.reduceOption.eraseDups.map fun own => ind (y.setAt t = some own) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact a.flip.imp fun _ _ q => (q.2 t lt).trans (h.marks one lt (is · · t lt) _)
  have pos := h.lt (Nat.mul_pos h.rows.1 h.tiles.2)
  replace b t : used [t] = ind (t < y.area.tiles ∧ (y.setAt t).isSome) := by
    by_cases lt : t < y.area.tiles; swap; · simp [b, KL.clip, tops, lt, show ¬t ≤ y.area.tiles - 1 by omega]
    have := h.sum one lt 1
    cases e : y.setAt t <;> simp_all
  refine ⟨_, g, ⟨y.member.dvd, fun _ => by simp [b], nofun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => nofun⟩, fun row lt => ⟨by simp [b, h.lt lt], fun j hj own m => ?_⟩, fun leaf k => ?_⟩
  · refine (d _ (.cons hj (.cons (h.lt lt) .nil))).trans (.trans ?_ ((h.sum one (h.lt lt) fun own => (points own).x j).trans (by rw [m]; rfl)))
    rw [← List.zipWith_self (f := fun a b => ind (_ = some a) * (points b).x j), ← List.zipWith_map_left (g := fun a b => a * (points b).x j),
      ← a _ (h.lt lt), List.zipWith_map_left]; rfl
  simp only [V.worth, show u.points = 2 from rfl, ← sum_add_distrib]
  refine sum_congr rfl fun card _ => sum_congr rfl fun j _ => sum_congr rfl fun row m => sum_congr rfl fun i _ => ?_
  cases e : y.setAt (y.tile row) <;> simp [V.weight, V.nodes, u, Member.trees.V, b, e, h.lt (mem_range.1 m), onPoint.V, node, k]
omit one
theorem Fine.claimLeaves {x o s} {t : Products.V} (size : t.rows = y.member.rows ∧ t.leaves = y.member.columns) :
    ∃ taken : [Decoding] → Meanings → 𝔽, (∀ [Judge], Exact (claimLeaves.V y x t) o s @taken 0
      fun _ o' s' => o' = { o with tileClaims := o'.tileClaims } ∧ s'.pending = s.pending) ∧
    (t.Ended → (∀ row, t.counts row * t.counts row = t.counts row) → ∀ [Decoding] μ,
      taken μ = t.worth c fun card j row i => x j row - y.area.inTile y.tree (stackRows o.stack[0]!) card (y.tile row) i) := by
  unfold claimLeaves.V
  by_cases k : t.last.coefs.length = 2 ∧ t.last.points[3]!.length = 8 + y.area.tile; swap
  · exact ⟨_, fun _ _ => wp_bind (wp_lift (wp_require fun a => absurd (of_decide_eq_true a) k)), fun _ _ _ _ => rfl⟩
  obtain ⟨low, high, e, n⟩ : ∃ low high, t.last.points[3]! = low ++ high ∧ low.length = 8 := ⟨_, _, (List.take_append_drop 8 _).symm, List.length_take_of_le (by omega)⟩
  obtain ⟨known, a, is, shape, worth⟩ := onEntries_is (t := t) x
  let onWord e := eqAtV low (e / 2) * Reduced.coef.V t.last (e % 2)
  refine ⟨fun _ => known + ∑ card ∈ range c, ∑ row ∈ range y.rows, ∑ k ∈ range y.along, ∑ j ∈ range (2 ^ y.area.tile), ∑ e ∈ range 512,
    a [card, y.along * row + k] * eqAtV high j * onWord e * y.tree.tiles.cell (stackRows o.stack[0]!) card (y.area.first + y.first + row)
      (2 ^ y.area.tile * k + j) e, fun μ₀ f₀ => ?_, fun ended same _ _ => ?_⟩
  · rw [is, e, List.splitAt_eq, List.take_left' n, List.drop_left' n]
    refine wp_bind (wp_lift (wp_require fun _ => wp_bind (wp_lift (wp_then (wp_addKnown f₀.state.1) fun _ s' g => wp_pure (wp_bind (wp_lift
      (wp_define fun onTile p q => wp_bind (wp_lift (wp_eqArray nofun fun pair _ u => wp_bind (wp_lift (wp_define fun w p' v => wp_bind (wp_lift
      (wp_eqArray (fun z => List.length_eq_zero_iff.1 (by simp_all)) fun l p'' z => wp_mono (exact_claimRows h.tree h.area h.rows.2
        (by rw [p, shape]; rfl) p'' p' μ₀ (fine_gains f₀ g).1) fun _ _ b _ μ f => ?_)))))))))))))
    obtain ⟨b₁, b₂, ⟨b₃, b₄⟩, b⟩ := b μ (fine_gains f g).1
    refine ⟨later_trans (fine_gains f g).2 b₁, b₂, ⟨b₄, b₃ ▸ g.pending⟩, fun r => (b r).trans ((holds_gains f g).trans ?_)⟩
    rw [add_assoc, add_comm _ known]
    refine iff_of_eq (congrArg (fun z => o.Holds μ s (r + (known + z))) (sum_congr rfl fun card hc => sum_congr rfl fun row hr => sum_congr rfl fun k hk =>
      sum_congr rfl fun j hj => sum_congr rfl fun i hi => congrArg (· * _) (congrArg₂ _ ?_ ?_)))
    · rw [z j (mem_range.1 hj)]; refine congrArg (· * _) (q _ ?_)
      rw [shape, size.1]; exact .cons (mem_range.1 hc) (.cons (digit_pair (mem_range.1 hr) (mem_range.1 hk)).1 .nil)
    · have hi := mem_range.1 hi
      refine (v _ (.cons hi .nil)).trans ((sum_eq_single_of_mem (i / 2) (mem_range.2 (by omega)) fun j _ ne => by
        simp [show i ≠ 2 * j by omega, show i ≠ 2 * j + 1 by omega]).trans ?_)
      rw [u _ (by omega)]; obtain m | m := Nat.mod_two_eq_zero_or_one i <;> simp only [onWord, m]
      · rw [if_pos (by omega), if_neg (by omega)]; ring
      · rw [if_neg (by omega), if_pos (by omega)]; ring
  obtain ⟨rows, leaf⟩ := ended.2 k.1
  rw [worth ended fun row => by rw [rows, mul_assoc, same], size.1, size.2, member]
  simp only [mul_comm y.rows, sum_lots]
  congr! 7 with card _ row hr k hk j hj i hi
  · have hi := mem_range.1 hi; have hj := mem_range.1 hj
    rw [show 512 * j + i = 2 * (2 ^ low.length * j + i / 2) + i % 2 by rw [n]; omega, leaf _ (by rw [ended.1.1, size.2, member, n]; dsimp only; omega) _ (by omega),
      e, eqAtV_append _ (by rw [n]; omega)]; ring
  · have := digit_pair (mem_range.1 hj) (mem_range.1 hi); have := digit_pair (y.first + row).lt_succ_self (mem_range.1 hk)
    simp only [Area.inTile, show y.tile (y.along * row + k) = y.along * (y.first + row) + k by ring, show _ / _ = y.along from rfl, add_assoc, *]
omit h
variable {T : Readable.Tree} {oracle : ℕ} {sets : List (String × Values)} {x : Area} (fine : T.Fine) (m : x ∈ T.areas)
include fine m
theorem mem_chunks : let l := (T.on x).map fun q => sets.lookup (q.1.name ++ if q.1.scale > 1 then "^" else "")
    (∀ y ∈ chunks T oracle sets x, y.Fine ∧ y = { y with tree := T, oracle, area := x, sets := l }) ∧
    ∀ own, some own ∈ l → ∀ t < x.tiles, ∃ y ∈ chunks T oracle sets x, ∃ row < y.member.rows, t = y.tile row := by
  intro l
  have step : 0 < atOnce / (1024 * x.places) := by
    have := (fine.fits.1 x m).2; have : 512 * x.places ≤ 2 ^ 28 := Nat.le_of_dvd (by positivity) (Dvd.intro_left _ this)
    exact Nat.div_pos (by rw [atOnce]; omega) (by rw [(fine.fits.1 x m).1.places]; positivity)
  unfold chunks; generalize atOnce / _ = n at step
  have mem first : first ∈ List.range' 0 (ceilDiv x.rows n) n ↔ n ∣ first ∧ first < x.rows := by
    rw [List.mem_range', ceilDiv]
    simp only [Nat.lt_div_iff_mul_lt step, mul_comm _ n]
    exact ⟨fun ⟨i, a, b⟩ => ⟨⟨i, by omega⟩, by omega⟩, fun ⟨⟨i, a⟩, b⟩ => ⟨i, by omega, by omega⟩⟩
  have ok first (a : first < x.rows) : Fine ⟨T, oracle, x, l, first, min n (x.rows - first)⟩ := ⟨fine, m, by simp [l, fine.on x m], by simp; omega⟩
  refine ⟨fun y a => ?_, fun own a t lt => ?_⟩
  · obtain ⟨first, b, rfl⟩ := List.mem_map.1 (List.mem_ite_nil_left.1 a).2; exact ⟨ok _ ((mem _).1 b).2, rfl⟩
  obtain ⟨e, pos⟩ := (ok 0 (Nat.pos_of_mul_pos_right (Nat.pos_of_div_pos (Nat.zero_lt_of_lt lt)))).tiles
  simp only [along] at e pos; generalize k : x.places / _ = w at e pos
  have b := Nat.div_lt_of_lt_mul (mul_comm _ w ▸ e ▸ lt); have d := Nat.div_add_mod (t / w) n; have := Nat.mod_lt (t / w) step
  refine ⟨_, List.mem_ite_nil_left.2 ⟨fun z => by simpa using List.all_eq_true.1 z _ a, List.mem_map_of_mem ((mem (n * (t / w / n))).2 ⟨⟨_, rfl⟩, by omega⟩)⟩,
    w * (t / w % n) + t % w, ?_, ?_⟩ <;> simp only [member, tile, along, k]
  · exact (digit_pair (by omega) (Nat.mod_lt _ pos)).1
  · rw [← add_assoc, mul_comm _ w, ← mul_add, d, Nat.div_add_mod]
end Readable.Menu.Chunk
