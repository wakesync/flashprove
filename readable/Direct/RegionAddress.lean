-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Terms on pages become terms on addresses. -/
import Direct.RegionTerms
import Direct.StageLayout
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {L : Layout} {f : Folded.V} {r q : Reduced.V} {rows n p : ℕ} {R : Region.V} {s : State}
local notation "c" => cardCount
/-- The weights on u at the point that the reduction of its sheet left. A row has n columns. -/
def _root_.Readable.Reduced.V.onU (r : Reduced.V) (L : Layout) (n : ℕ) : Row F :=
  L.row (L.start fun l => Reduced.eq.V r 0 l[0]! * Reduced.eq.V r 1 (l[1]! / n) * Reduced.eq.V r 2 (l[1]! % n))
theorem Layout.dot_point (ok : L.Ok) (room : L.sides * (L.numbers / 512) * (512 / L.cards) ≤ rows * n) (w : Row F) : ∑ card ∈ range L.cards, ∑ row ∈ range rows,
    ∑ i ∈ range n, Reduced.eq.V r 0 card * Reduced.eq.V r 1 row * Reduced.eq.V r 2 i * L.onSheet w [card, n * row + i] = L.dot w (r.onU L n) := by
  refine Eq.trans (sum_congr rfl fun card _ => ?_) (Layout.dot_sheet ok w _ room)
  rw [sum_pieces rows]
  exact sum_congr rfl fun row _ => sum_congr rfl fun i hi => by rw [mul_comm]; simp [two_digits (mem_range.1 hi)]
theorem three_digits {a b m C i j : ℕ} (hi : i < b) (hj : j < a) (pos : 0 < m) : (a * (b * C + i) + j) / (a * b * m) = C / m ∧
    (a * (b * C + i) + j) % (a * b * m) = a * (b * (C % m) + i) + j ∧ a * (b * (C % m) + i) + j < a * b * m := by
  have lt : _ < a * b * m := (digits_lt (digits_lt (Nat.mod_lt C pos) hi) hj).trans_eq (by ring)
  rw [show a * (b * C + i) + j = a * b * m * (C / m) + (a * (b * (C % m) + i) + j) by conv_lhs => rw [← Nat.div_add_mod C m]
                                                                                      ring]
  exact ⟨(two_digits lt).1, (two_digits lt).2, lt⟩
namespace Fine
variable (h : R.Fine) (lt : p < R.labels.pages)
include h lt
theorem chunk {y} (e : R.labels.deal p = some y) : y.1 < R.members.length ∧ y.2 < R.members[y.1]!.J1 * R.members[y.1]!.J2 ∧ Table.rows.V R.members[y.1]! ≤ 256 := by
  obtain ⟨a, b⟩ := h.dealt.inside p lt y e; have a' := h.members.length_eq ▸ a
  have := h.members.get a' a; simp only [List.get_eq_getElem, ← getElem!_pos] at this
  exact ⟨a', this.2.2.2.2.2 ▸ b, this.2.2.2.1⟩
theorem kind_lt : R.kind p < R.members.length + 1 := by
  unfold Region.V.kind; cases e : R.labels.deal p; exacts [Nat.lt_succ_self _, (chunk h lt e).1.trans (Nat.lt_succ_self _)]
/-- At a page's label only its chunk counts. -/
theorem at_label {i} (hi : i < R.members.length) (e : ℕ → F) : Region.overChunks.V R i (fun a n => (if R.labels.label p = a then 1 else 0) * e n) =
    (R.labels.deal p).elim 0 fun y => if y.1 = i then e y.2 else 0 := by
  rw [Region.overChunks.V, h.dealt.sums i (h.members.length_eq ▸ hi), sum_eq_single_of_mem p (mem_range.2 lt) fun u m ne => ?_]; · simp
  cases k : R.labels.deal u; · rfl
  simp [mt (fun e => h.dealt.once u (mem_range.1 m) p lt (by simp [k]) (.inr (Eq.symm e))) ne]
theorem kind_at {k} : let n := R.members.length; ((if k = n then 1 else 0) * if R.labels.label p = R.labels.blank then 1 else 0) + ((List.range n).map fun i =>
    (if k = i then 1 else 0) * Region.overChunks.V R i fun a _ => if R.labels.label p = a then 1 else 0).sum = if k = R.kind p then 1 else 0 := by
  intro n
  rw [List.map_congr_left fun i m => congrArg _ (by simpa using at_label h lt (List.mem_range.1 m) 1), ← if_congr (h.dealt.blank p lt) rfl rfl, Region.V.kind]
  cases e : R.labels.deal p; · simp [n]; rfl
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; simp [n, (chunk h lt e).1]; rfl
omit lt
theorem worth {x : Addressed.V} {a b} (e : x.region = R) (w : x.weights.shape = [a, b, 2 ^ R.labels.bits]) : x.worth =
    ∑ p ∈ range R.labels.pages, ∑ j ∈ range b, ∑ i ∈ range a, x.onPage [i, j, p] * x.weights [i, j, R.labels.label p] := by
  simp only [Addressed.V.worth, w, overAll, Addressed.V.operand, e, mul_sum, sum_comm (t := range R.labels.pages)]
  refine sum_congr rfl fun p m => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
  obtain ⟨u, v⟩ := h.dealt.is p (mem_range.1 m)
  simp +contextual [sum_congr rfl, v, u, mul_comm]
end Fine
/-- The weights lie ahead of entry size of a card's share. -/
def Layout.Ahead (L : Layout) (w : Row F) (size : ℕ) : Prop := ∀ card < L.cards, ∀ i, size ≤ i → L.onSheet w [card, i] = 0
theorem Layout.Ahead.dot (ok : L.Ok) {w} (h : L.Ahead w n) (y : Values) :
    ∑ card ∈ range L.cards, ∑ i ∈ range n, L.onSheet w [card, i] * y [card, i] = L.dot w (L.row (L.start y)) :=
  .trans (sum_congr rfl fun _ m => sum_subset (range_mono (le_max_left ..)) fun i _ u => by rw [h _ (mem_range.1 m) i (by simpa using u), zero_mul])
    (Layout.dot_sheet ok w y (le_max_right ..))
theorem Layout.Ahead.sum {l : List (Row F)} (h : ∀ w ∈ l, L.Ahead w n) : L.Ahead l.sum n :=
  List.sum_induction (L.Ahead · n) (fun _ _ a b card m i u => by
    have := congrArg₂ (· + ·) (a card m i u) (b card m i u); simpa only [onSheet, ite_add_ite, add_zero] using! this) (fun _ _ _ _ => ite_self _) h
theorem Layout.ahead (ok : L.Ok) {t} (m : t ∈ L.tables) (g) (le : ((L.sides - 1) * (L.numbers / 512) + t.first / 512 + t.J1 * t.J2 * t.blocks) * (512 / L.cards) ≤ n) :
    L.Ahead (t.spread g) n := fun card _ i u => ite_eq_right_iff.2 fun lt => sum_eq_zero fun _ a => sum_eq_zero fun _ b => sum_eq_zero fun _ d => if_neg fun e => by
  have := t.number_under (mem_range.1 a) (mem_range.1 b) (mem_range.1 d); have := Nat.div_mul_cancel (ok.each t m).1
  simp only [List.getD_cons_succ, List.getD_cons_zero, Slab.span] at *
  have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)
  have := (Nat.le_div_iff_mul_le pos).2 (le.trans u); have lt := (Nat.div_lt_iff_lt_mul pos).2 lt
  have := Nat.div_add_mod (i / (512 / L.cards)) (L.numbers / 512)
  have := Nat.mul_le_mul_left (L.numbers / 512) (Nat.le_sub_one_of_lt (Nat.div_lt_of_lt_mul (mul_comm L.sides _ ▸ lt)))
  rw [mul_comm _ (_ - 1)] at this; omega
/-- The point on a table's pages, by runs of blocks. -/
theorem Layout.dot_runs (ok : L.Ok) {t} (m : t ∈ L.tables) (one : t.J2 = 1) {u k wide runs} (two : 512 / L.cards = 2 ^ k) (blocks : t.blocks = runs * 2 ^ u)
    (first : 2 ^ u ∣ t.first / 512) (all : 2 ^ u ∣ L.numbers / 512) (room : L.sides * (L.numbers / 512) * 2 ^ k ≤ rows * (2 ^ k * 2 ^ u * wide)) {z}
    (eq : ∀ i < 2 ^ k * 2 ^ u * wide, Reduced.eq.V r 2 i = eqAtV z i) (g) : L.dot (t.spread g) (r.onU L (2 ^ k * 2 ^ u * wide)) =
    ∑ p ∈ range t.J1, ∑ i ∈ range runs, ∑ side ∈ range L.sides, (∑ row ∈ range rows, ∑ j ∈ range wide,
      (if wide * row + j = t.first / 512 / 2 ^ u + L.numbers / 512 / 2 ^ u * side + runs * p + i then 1 else 0) * Reduced.eq.V r 1 row * eqAtV ((z.drop k).drop u) j) *
      ∑ b ∈ range (2 ^ u), ∑ card ∈ range L.cards, ∑ j ∈ range (2 ^ k), Reduced.eq.V r 0 card * eqAtV (z.take k) j * eqAtV ((z.drop k).take u) b *
        g side p 0 (512 * (2 ^ u * i + b) + 2 ^ k * card + j) := by
  obtain ⟨F, hF⟩ := first; obtain ⟨N, hN⟩ := all
  rw [Layout.dot_spread ok m, one, sum_comm]
  refine sum_congr rfl fun p hp => .trans (sum_congr rfl fun side hs => ?_) sum_comm
  rw [sum_range_one, Reduced.V.onU, ← Layout.sum_chunk ok m side p 0 (g side p 0 · * ·), blocks, sum_pieces, two]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hp hs hi
  have fit : F + runs * p + i < N := by
    have := (ok.each t m).2.1.trans ok.room; have e := Nat.div_mul_cancel (ok.each t m).1
    rw [← Layout.blocks_eq ok, ← e, hF, hN, Slab.span, blocks, one] at this
    have := digits_lt hp hi
    exact lt_of_lt_of_le (b := F + t.J1 * runs) (by omega) (@Nat.le_of_mul_le_mul_left _ _ (2 ^ u * 512) (by linarith) (by positivity))
  have lt : F + N * side + runs * p + i < rows * wide := by
    have := digits_lt hs fit; rw [hN] at room
    exact lt_of_lt_of_le (b := L.sides * N) (by omega) (@Nat.le_of_mul_le_mul_left _ _ (2 ^ u * 2 ^ k) (by linarith) (by positivity))
  simp only [hF, hN, Nat.mul_div_cancel_left _ (Nat.two_pow_pos u), eq_comm (b := F + N * side + runs * p + i), mul_assoc (ite ..), sum_split lt, mul_sum]
  refine sum_congr rfl fun b hb => sum_congr rfl fun card _ => sum_congr rfl fun j hj => ?_
  obtain ⟨a, d, e⟩ := three_digits (C := F + N * side + runs * p + i) (mem_range.1 hb) (mem_range.1 hj) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt))
  have : L.numbers / 512 * side + t.blockAt p 0 (2 ^ u * i + b) = 2 ^ u * (F + N * side + runs * p + i) + b := by rw [Slab.blockAt, hF, hN, blocks, one]; ring
  simp only [Layout.start, two, List.getD_cons_zero, List.getD_cons_succ, this, List.getElem!_cons_zero, List.getElem!_cons_succ, a, d, eq _ e, eqAtV_eq,
    eqBy_split _ _ _ (mem_range.1 hj), eqBy_split _ _ _ (mem_range.1 hb)]
  ring
variable {x : OnPages.V} (lies : Lies L f) (fits : x.Fits L f)
include lies fits
theorem values_eq : let R := x.region; let eq := Reduced.eq.V x.left; x.values = ∑ p ∈ range R.labels.pages, eq 2 p * (x.claims.map fun z =>
    Region.overChunks.V R z.member fun a number => let t := R.members[z.member]!; ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2,
      ∑ row ∈ range (Table.rows.V t), ((if R.labels.label p = a then 1 else 0) * if number = t.J2 * j1 + j2 then 1 else 0) * Reduced.coef.V x.left 0 *
        eq 0 card * eq 1 z.number * eq 3 row * z.weights [card, j1, j2, row]).sum := by
  obtain ⟨n, shape, claims⟩ := fits.left; have h := fits.region; have t := h.table.1
  have wide := (lies.ok.each _ fits.mem).2.2.1
  simp only [List.cons.injEq] at t
  replace shape := congrArg (List.map List.prod) shape
  rw [List.map_map] at shape
  simp only [Table.V.slab, Table.rows.V, t] at wide shape
  rw [OnPages.V.values, show List.map Arr.size.V _ = _ from shape]
  simp only [overAll, List.map, List.prod_singleton, mul_sum, sum_comm (t := range x.region.labels.pages), Region.V.onValues, List.getElem!_cons_zero, List.getElem!_cons_succ]
  refine sum_congr rfl fun p m => ?_
  simp only [mul_assoc, ← mul_sum, sum_comm (s := range c) (t := range (Table.V.J1 _)), sum_comm (s := range c) (t := range (Table.V.J2 _))]
  rw [List.map_congr_left fun z k => Fine.at_label h (mem_range.1 m) (claims z k).1 _]
  cases e : x.region.labels.deal p; · simp
  obtain ⟨-, a, b⟩ := Fine.chunk h (mem_range.1 m) e
  simp only [Option.elim, ← List.sum_map_mul_left, sum_list]
  refine congrArg _ (List.map_congr_left fun z k => ?_)
  split; swap; · simp [*, eq_comm]
  rename_i e; replace b := b.trans wide
  simp only [← e, sum_split a]
  simp only [true_and, ite_and, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, (claims z k).2, if_true, ← sum_filter, mul_sum]
  rw [show filter _ _ = range _ from ext fun _ => mem_filter.trans ((and_iff_right_of_imp fun u => mem_range.2 (u.trans_le b)).trans mem_range.symm)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem lanes_eq (y : F) (on a) : (x.claims.map fun z => (if x.region.kind p = z.member then 1 else 0) * y * on z.number * RowValues.overLanes.V z.toRowValues x.lanes a).sum =
    y * Layout.lanes (f.onLane [·]) (x.region.onPlaces x.claims on p) a := by
  simp only [Layout.lanes, Region.V.onPlaces, ← List.sum_map_mul_left, sum_list, eq_comm (a := x.region.kind p)]
  refine congrArg _ (List.map_congr_left fun z _ => ?_)
  split; swap; · simp
  rw [sum_pieces 4 8, RowValues.overLanes.V, one_mul, mul_assoc]; simp only [mul_sum]
  exact sum_congr rfl fun a u => sum_congr rfl fun b v => by rw [fits.lanes a (mem_range.1 u) b (mem_range.1 v), mul_left_comm (on _)]
/-- **Step 2.** -/
theorem wp_toAddresses [Judge] (cards : L.cards = c) (hr : r.weights[1]!.shape = [rows]) (hn : r.weights[2]!.shape = [n])
    (room : L.sides * (L.numbers / 512) * (512 / L.cards) ≤ rows * n) (long : r.points[2]!.length = log2 n)
    (eq : ∀ i < n, Reduced.eq.V r 2 i = eqAtV r.points[2]! i) (total : ∑ card ∈ range c, Reduced.eq.V r 0 card = 1) :
    wp (OnPages.toAddresses.V x f r q) s fun a s' => s' = s ∧ a.Fits ∧ (q.coefs.length = 2 ∧ log2 (Arr.size.V q.weights[1]!) = log2 rows ∧
      L.Ahead x.squares (Arr.size.V q.weights[1]! * n)) ∧
      a.worth = x.values + Reduced.coef.V r 1 * L.dot (x.linear L f) (r.onU L n) + Reduced.coef.V q 1 * L.dot x.squares (r.onU L n) := by
  have h := fits.region; have t := h.table.1; have ok := lies.ok; have e := Layout.run_eq ok
  simp only [List.cons.injEq] at t
  obtain ⟨k, -, two⟩ := (Nat.dvd_prime_pow (m := 9) Nat.prime_two).1 (Dvd.intro_left _ e)
  refine wp_ite (fun _ => ?_) fun _ => wp_fail
  simp only [lies.shape, lies.sides, Arr.size.V, hr, hn, lies.onCard, List.prod_singleton, List.splitAt_eq, two, log2_pow, t]
  generalize hu : Nat.gcd _ _ = run
  have d : run ∣ 2 * L.cards := by
    rw [show 2 * L.cards = 2 * block / 2 ^ k by rw [block, ← e, two, ← mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos k)], ← hu]; exact Nat.gcd_dvd_right ..
  obtain ⟨u, -, rfl⟩ := (Nat.dvd_prime_pow (m := 7) Nat.prime_two).1 (d.trans (Nat.mul_dvd_mul_left 2 ok.cards))
  obtain ⟨⟨runs, blocks⟩, first⟩ := Nat.dvd_gcd_iff.1 (hu ▸ Nat.gcd_dvd_left ..)
  refine wp_bind (wp_require fun ask => ?_)
  obtain ⟨⟨wide, rfl⟩, ask⟩ := of_decide_eq_true ask
  have pos : 0 < runs := Nat.pos_of_ne_zero fun z => by
    have := x.slab.blocks_near.1; have := (ok.each _ fits.mem).2.2.2.2.1; rw [show x.slab.blocks = _ from blocks, z] at *; omega
  have some : 0 < wide := Nat.pos_of_ne_zero fun z => by
    have := ok.has_lt ⟨fits.mem, (ok.each _ fits.mem).2.2.2.1, t.2.1.ge, (ok.each _ fits.mem).2.2.2.2.1⟩; have := Layout.blocks_eq ok; have := ok.sides
    simp [z, two] at room; omega
  rw [mul_assoc, log2_mul _ (by positivity), log2_mul _ some] at long
  have one {a} : 2 ^ a = 1 → ∀ {l : List CoinV}, l.take a = [] := by simp +contextual
  rw [blocks, Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_div_cancel_left _ (by positivity), log2_pow]
  refine wp_bind (wp_eqArray (one ·) fun low _ hl => wp_bind (wp_eqArray (one ·) fun mid _ hm => wp_bind (wp_eqArray (fun a =>
    List.drop_of_length_le (by rw [List.length_drop, long, a]; simp [log2])) fun high sh hh => wp_bind (wp_define fun coarse _ h₁ => wp_bind (wp_define fun onPage s₂ h₂ =>
    wp_bind (wp_define fun onA _ h₃ => wp_bind (wp_define fun byClaims _ h₄ => wp_bind (wp_define fun _ _ h₅ => wp_bind (wp_define fun _ _ h₆ =>
    wp_bind (wp_define fun byGrams _ h₇ => wp_bind (wp_define fun kindOf _ h₈ => wp_bind (wp_define fun W s₉ h₉ => wp_pure ⟨rfl, ⟨_, _, s₂, s₉, t.1⟩, 
      ask.imp_right (.imp_right fun a => Layout.ahead ok fits.mem _ (by simpa only [two, Table.V.slab, t, mul_one] using! a)), ?_⟩))))))))))))
  have dot := Layout.dot_runs ok fits.mem t.2.1 two (blocks.trans (mul_comm ..)) first (d.trans (Nat.dvd_div_of_mul_dvd (by
    rw [← mul_assoc, mul_comm]; exact ok.numbers))) (two ▸ room) eq
  rw [Fine.worth h rfl s₉, values_eq lies fits, OnPages.V.linear, OnPages.V.squares, dot, dot, show x.slab.J1 = _ from t.1]
  simp only [mul_sum (s := range x.region.labels.pages), mul_sum (s := range runs), ← sum_add_distrib, add_assoc (G := F)]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp; have kind := Fine.kind_lt h hp; have label := (h.dealt.is p hp).1
  rw [← (sum_ite_eq' (range runs) 0 fun _ => Reduced.eq.V x.left 2 p * _).trans (if_pos (mem_range.2 pos)), ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hk k (m : k ∈ range _) : kindOf [_, k] = _ := (h₈ _ (.cons label (.cons (mem_range.1 m) .nil))).trans (Fine.kind_at h hp)
  have hW a (m : a ∈ range 3) := congrArg₂ (· * ·) (h₂ [a, i, p] (.cons (mem_range.1 m) (.cons hi (.cons hp .nil)))) (h₉ _ (.cons (mem_range.1 m) (.cons hi (.cons label .nil))))
  let S (g : ℕ → F) := ∑ b ∈ range (2 ^ u), ∑ card ∈ range L.cards, ∑ j ∈ range (2 ^ k), Reduced.eq.V r 0 card * eqAtV (r.points[2]!.take k) j *
    eqAtV ((r.points[2]!.drop k).take u) b * g (512 * (2 ^ u * i + b) + 2 ^ k * card + j)
  have unit a : S (fun _ => a) = a := by
    have {l : List CoinV} {a} (e : a ≤ l.length) : ∑ i ∈ range (2 ^ a), eqAtV (l.take a) i = 1 := by
      simpa only [List.length_take_of_le e] using! eqBy_total (·.val 0) (l.take a)
    simp only [S, ← sum_mul, ← mul_sum, cards, total]; rw [this (by omega), this (by rw [List.length_drop]; omega)]; ring
  let z a := if a < x.slab.A then Reduced.coef.V x.left 1 * Layout.lanes (f.onLane [·]) (x.region.onPlaces x.claims (Reduced.eq.V x.left 1) p) a else 0
  have claims : byClaims [x.region.kind p, i] = Reduced.coef.V r 1 * S z := by
    rw [h₄ _ (.cons kind (.cons hi .nil))]
    simp only [onFirst, onNone, S, mul_sum, sum_comm (s := range x.region.toTable.A), ite_mul, zero_mul, sum_ite_eq', mem_range, z, mul_ite, mul_zero]
    refine sum_congr rfl fun b hb => sum_congr rfl fun _ _ => sum_congr rfl fun j hj => if_ctx_congr .rfl (fun lt => ?_) fun _ => rfl
    rw [block, h₃ _ (.cons kind (.cons lt .nil)), hl j (mem_range.1 hj), hm b (mem_range.1 hb), one_mul]
    simp only [onFirst, onNone, lanes_eq lies fits]; ring
  have lin a b d e y : S (fun n => a * (b + if n < x.slab.A then d * e * Reduced.coef.V x.left 1 * y * Layout.lanes (f.onLane [·])
      (x.region.onPlaces x.claims (Reduced.eq.V x.left 1) p) n else 0)) = a * b + a * d * e * y * S z := by
    rw [← unit (a * b)]; simp only [S, z, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> ring
  generalize S z = Z at lin claims
  simp only [S] at lin unit
  simp only [lin, unit]
  have hc (g : ℕ → F) := sum_congr rfl fun side m => congrArg (· * g side) (h₁ _ (.cons (mem_range.1 m) (.cons hp (.cons hi .nil)))).symm
  simp +contextual only [onFirst, onNone, sh, List.prod_singleton, fun j m => hh j (mem_range.1 m)] at hc
  erw [sum_congr rfl hW, hc, hc]
  have pick (g : ℕ → F) : _ = g (x.region.kind p) := (sum_congr rfl fun k m => congrArg (· * g k) (hk k m)).trans (by simp [kind])
  simp only [onFirst, onNone, pick]
  rw [claims, h₇ _ (.cons kind .nil)]
  simp only [onFirst, onNone, h₅ _ (.cons kind .nil), h₆ _ (.cons kind .nil), cards]
  generalize (List.sum _ : F) = V
  simp only [sum_range_succ, range_zero, sum_empty, reduceIte, Nat.reduceEqDiff,
    zero_mul, one_mul, zero_add, add_zero, sum_const_zero, mul_right_comm _ _ x.ofL, mul_assoc (Reduced.coef.V x.lanes 0), mul_assoc x.ofL, ← mul_sum, ← sum_mul]
  simp only [add_assoc (G := F), mul_sum (s := range L.sides), sum_mul (s := range L.sides), ← sum_add_distrib]
  exact congrArg₂ _ (by split <;> simp) (sum_congr rfl fun _ _ => by ring)
end Readable.Direct
