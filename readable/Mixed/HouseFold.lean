-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a tenant leaves in step 6. -/
import Mixed.Guests
import Mixed.Twins.Fold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] [Unclassed] {x : Stage.V} {l : Lodging.V} {n : ℕ} {σ : Sides} {D : Wide F} {L : Layout} {f : Folded.V} {two : TwoRows.V}
local notation "c" => cardCount
namespace Guest
variable (g : Guest) (L : Layout) (f : Folded.V) (ofL onSquares onTotals : F)
def number (j1 j2 a : ℕ) : ℕ := g.t.slab.number (House.V.page g.y j1 j2) 0 (g.X.place g.y a)
def onPage (p : ℕ) : F := Reduced.coef.V g.r 0 * Reduced.eq.V g.r 2 p
/-- The masked term, but for s. -/
def form (squares u : Row F) : F := let y := g.y.toTable
  ∑ side ∈ range L.sides, ∑ j1 ∈ range y.J1, ∑ j2 ∈ range y.J2, ∑ a ∈ range y.A, (onSquares * squares side (g.number j1 j2 a) +
    (onTotals + (∑ card ∈ range L.half, f.onCard [card] * ofL * Reduced.eq.V g.r 0 (L.half * side + card)) * g.onPage (House.V.page g.y j1 j2) *
      Layout.lanes (f.onLane [·]) (g.claims.under (Reduced.eq.V g.r 1)) a) * u side (g.number j1 j2 a))
/-- The idle part. -/
def idle : F := let y := g.y.toTable; let z := ∑ i ∈ range L.rows, f.lambda [i] * g.y.toTenancy.at y i
  z * ((32 * c * (y.J1 * y.A * y.J2) : ℕ) * (onSquares * z + onTotals) + y.slab.total c fun card j1 a j2 lane =>
    ofL * Reduced.eq.V g.r 0 card * g.onPage (House.V.page g.y j1 j2) * g.claims.under (Reduced.eq.V g.r 1) a lane)
end Guest
theorem Layout.Has'.same {X X' : Wide F} {y : Layout.Left F} {v} (h : L.Has' X y.t v) (h' : L.Has' X' y.t v) (a b) :
    L.Q [y] X a b = L.Q [y] X' a b ∧ L.l [y] X a = L.l [y] X' a := by
  simp only [Q_eq, l_eq, List.map_singleton, h.gram, h'.gram, h.totals, h'.totals, true_and]
  exact congrArg (List.sum [_ + ·]) (sum_congr rfl fun _ _ => sum_congr rfl fun _ u => sum_congr rfl fun _ w => by
    simp only [h.values _ _ (mem_range.1 u) (mem_range.1 w), h'.values _ _ (mem_range.1 u) (mem_range.1 w)])
theorem val_sides {y : Tenant.V} (two : y.toTenancy.side < 2) : σ.val y.toTenancy.bit y.toTenancy.side = (if y.here σ then 1 else 0) ∧
    σ.val y.toTenancy.bit y.toTenancy.other = if y.here σ then 0 else 1 := by
  unfold Sides.val Tenant.V.here Tenancy.other Sides.at; generalize y.toTenancy.side = s at *
  interval_cases s <;> cases σ y.toTenancy.bit <;> simp
section
variable (h : Lodges l x n) (ok : x.layout.Ok) (cards : x.layout.cards = c) {g : Guest} (G : g.Ok x l) (ofQ ofL : F)
include h ok cards G
/-- The idle part leaves ahead of the lanes. -/
theorem Guest.Ok.parts : let L := x.layout; let e := [g.left (x.room l) two]; let a := (f.lambda [·])
    ofQ * L.Q e (x.wide l σ D true) a a + ofL * L.l e (x.wide l σ D true) a = ofQ * L.Q e (x.wide l σ D false) a a + ofL * L.l e (x.wide l σ D false) a +
      σ.val g.y.toTenancy.bit g.y.toTenancy.other * g.idle L f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k) := by
  intro L e a
  have u := h.has (σ := σ) (D := D) (idle := true) ok G.guest; have w := h.has (σ := σ) (D := D) (idle := false) ok G.guest
  rw [(val_sides ((h.table ok G.guest.1 G.guest.2.1).1.each _ G.guest.2.2).2.1).2]
  unfold House.V.seen at u w
  split <;> rename_i here <;> simp only [here, if_true, if_false, Bool.false_eq_true] at u w
  · have := Layout.Has'.same (y := g.left (x.room l) two) u w a a; rw [this.1, this.2, zero_mul, add_zero]
  have p := Layout.Has'.idle (y := g.left (x.room l) two) u a; have q := Layout.Has'.idle (y := g.left (x.room l) two) w a
  rw [p.1, p.2, q.1, q.2, cards]
  simp only [Guest.idle, Guest.left, Guest.onPage, Slab.total, Tenant.V.behind, Table.V.slab, mul_zero, sum_const_zero, mul_assoc, ← mul_sum, a]
  ring
/-- What the lanes leave of a tenant. -/
theorem Guest.Ok.folded {U : Row F} (total : ∑ i ∈ range x.layout.half, f.onCard [i] = 1 ∧ ∑ i ∈ range 32, f.onLane [i] = 1)
    (is : ∀ s < x.layout.sides, ∀ i < x.layout.numbers, U s i = f.of x.layout D s i) : let L := x.layout
    L.folded [g.left (x.room l) two] ofQ ofL (f.onCard [·]) (f.onLane [·]) (f.of L (x.wide l σ D false)) =
      σ.val g.y.toTenancy.bit g.y.toTenancy.side * g.form L f ofL (ofQ * two.onSquares g.k) (ofL * two.onTotals g.k) (U * U) U := by
  intro L
  obtain ⟨B, e⟩ := h.table ok G.guest.1 G.guest.2.1; have m := G.guest.2.2
  have w := h.has (σ := σ) (D := D) (idle := false) ok G.guest
  have at' s (hs : s ∈ range L.sides) j1 (h1 : j1 ∈ range g.y.toTable.J1) j2 (h2 : j2 ∈ range g.y.toTable.J2) a (ha : a ∈ range g.y.toTable.A) :
      f.of L (x.wide l σ D false) s ((g.y.behind (x.room l)).number j1 j2 a) = σ.val g.y.toTenancy.bit g.y.toTenancy.side * U s (g.number j1 j2 a) := by
    rw [mem_range] at *
    rw [Guest.number, is s hs _ (ok.has_lt ⟨List.mem_map_of_mem G.guest.1, (B.page_lt m h1 h2).trans_eq (congrArg (·.J1) e.symm),
      one_pos.trans_eq (B.sizes.1.symm.trans (congrArg (·.J2) e.symm)), (B.place_lt m ha).trans_eq (congrArg (·.A) e.symm)⟩), (val_sides (B.each _ m).2.1).1]
    simp only [Folded.V.of, Layout.fold, Layout.onRows, Finset.sum_apply, Pi.smul_apply, w _ _ _ _ _ h1 _ h2 _ ha, House.V.seen]
    split; swap; · simp
    rw [one_mul]; exact sum_congr rfl fun _ u => by simp only [Layout.part_at (mem_range.1 u)]; rfl
  have sq : σ.val g.y.toTenancy.bit g.y.toTenancy.side * σ.val g.y.toTenancy.bit g.y.toTenancy.side = σ.val g.y.toTenancy.bit g.y.toTenancy.side := by
    unfold Sides.val; split <;> simp
  generalize σ.val _ _ = s at *
  have one (t : F) : ∑ i ∈ range L.half, ∑ j ∈ range 32, f.onCard [i] * f.onLane [j] * t = t := by
    simp only [← sum_mul, ← mul_sum, total.2, mul_one]; rw [total.1, one_mul]
  simp only [Layout.folded, Layout.squares, Layout.linear, List.map_singleton, List.sum_singleton, mul_add, sum_add_distrib, one]
  simp only [Layout.adds, Layout.places, Guest.form, mul_sum, ← sum_add_distrib, sum_comm (s := range 32) (t := range L.sides),
    sum_comm (s := range L.half) (t := range L.sides)]
  refine sum_congr rfl fun side hs => ?_
  simp only [Guest.left, show ∀ M, (g.y.behind M).J1 = g.y.toTable.J1 ∧ (g.y.behind M).J2 = g.y.toTable.J2 ∧ (g.y.behind M).A = g.y.toTable.A from fun _ => ⟨rfl, rfl, rfl⟩,
    sum_comm (s := range 32) (t := range g.y.toTable.J1), sum_comm (s := range L.half) (t := range g.y.toTable.J1), ← sum_add_distrib]
  refine sum_congr rfl fun j1 h1 => ?_
  simp only [sum_comm (s := range 32) (t := range g.y.toTable.J2), sum_comm (s := range L.half) (t := range g.y.toTable.J2), ← sum_add_distrib]
  refine sum_congr rfl fun j2 h2 => ?_
  simp only [sum_comm (s := range 32) (t := range g.y.toTable.A), sum_comm (s := range L.half) (t := range g.y.toTable.A), ← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  simp only [Pi.mul_apply, at' _ hs _ h1 _ h2 _ ha, Layout.lanes, Guest.onPage]
  generalize U side _ = u
  rw [show ∀ p q : ℕ → F, ∀ w : ℕ → F, ∀ e : ℕ → F, ∀ k : F, ∑ i ∈ range L.half, ∑ j ∈ range 32, ofL * (p i * q j * (e i * k * w j * (s * u))) =
      (∑ i ∈ range L.half, p i * ofL * e i) * k * (∑ j ∈ range 32, q j * w j) * (s * u) from fun p q w e k => by
    simp only [sum_mul, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring]
  linear_combination ofQ * two.onSquares g.k * u * u * sq
end
theorem sum_chosen {n m} (φ : ℕ → ℕ) (lt : ∀ j < m, φ j < n) (w g : ℕ → F) :
    ∑ p ∈ range n, (∑ j ∈ range m, (if p = φ j then 1 else 0) * w j) * g p = ∑ j ∈ range m, w j * g (φ j) := by
  simp only [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun j u => by simp [lt j (mem_range.1 u)]
/-- **Step 6 for a tenant.** -/
theorem wp_houseFold [Judge] {s : State} (fine : s.Fine) (lies : Lies L f) (cards : L.cards = c) {g : Guest} (m : g.t ∈ f.tables) (B : g.X.Built)
    (its : g.y ∈ g.X.tenants) (e : g.t.toTable = g.X.toTable) (count : ∀ q ∈ g.claims, q.2 < Arr.size.V g.r.weights[1]!)
    (rows : f.lambda.shape = [L.rows]) {lanes} (onLane : ∀ high < 4, ∀ low < 8, f.onLane [8 * high + low] = Reduced.eq.V lanes 0 high * Reduced.eq.V lanes 1 low)
    {z : SecretV} (whole : z.entry = id) (ofL a b : F) : wp (House.fold.V g.X z g.t g.y g.claims g.r f lanes ofL a b) s fun form s' =>
      (∀ p u, form p u = Reduced.coef.V lanes 0 * g.form L f ofL a b (L.row p) (L.row u)) ∧
      Gains s s' fun μ => μ z.key [g.y.toTenancy.bit, g.y.toTenancy.other] * g.idle L f ofL a b := by
  obtain ⟨t, X, y, claims, r, k⟩ := g
  dsimp only at *
  obtain ⟨-, -, dvd, -, len, -⟩ := B.each y its
  unfold House.fold.V
  refine wp_bind (wp_pure (wp_bind (wp_define fun planes _ h₁ => wp_bind (wp_define fun idle _ h₂ => wp_bind (wp_define fun z' _ h₃ =>
    wp_bind (wp_define fun V _ h₄ => wp_bind (wp_define fun v _ h₅ => wp_then (wp_claim fine (by rw [whole]; exact ⟨fun _ _ => by simp [add_mul], fun _ _ => by simp [mul_assoc]⟩))
    fun _ s' ⟨gain, _⟩ => wp_bind (wp_define fun onA _ h₆ => ?_))))))))
  simp only [List.mapM_cons, List.mapM_nil]
  refine wp_bind (wp_bind (wp_define fun pages _ h₇ => wp_bind (wp_bind (wp_define fun onPages _ h₈ => wp_bind (wp_pure (wp_pure (wp_pure
    (wp_bind (wp_bind (wp_define fun places _ h₉ => wp_bind (wp_bind (wp_define fun onPlaces _ h₀ => wp_bind (wp_pure (wp_pure (wp_pure (wp_pure
      ⟨fun p u => congrArg _ ?_, gain.congr fun μ => ?_⟩))))))))))))))))
  · obtain ⟨n, hn⟩ := dvd
    have div : y.toTable.A / X.outer = n := by rw [hn, Nat.mul_div_cancel_left _ B.outer]
    have wide : X.toTable.A ≤ t.slab.blocks * 512 := e ▸ t.slab.le_blocks
    have pick (P Q : LeafV) (v w : ℕ → F) (hP : ∀ i < X.toTable.J1, P [i] = ∑ j ∈ range (Table.chunks.V y.toTable), (if i = y.page + j then 1 else 0) * v (y.page + j))
        (hQ : ∀ i < t.slab.blocks * 512, Q [i] = ∑ part ∈ range X.outer, ∑ j ∈ range (y.toTable.A / X.outer),
          (if i = X.toTable.A / X.outer * part + j then 1 else 0) * w (y.toTable.A / X.outer * part + j)) (g : ℕ → ℕ → F) :
        ∑ i ∈ range X.toTable.J1, ∑ j ∈ range (t.slab.blocks * 512), P [i] * Q [j] * g i j = ∑ j1 ∈ range y.toTable.J1, ∑ j2 ∈ range y.toTable.J2,
          ∑ j ∈ range y.toTable.A, v (House.V.page y j1 j2) * w j * g (House.V.page y j1 j2) (X.place y j) := by
      have onA (g : ℕ → F) : ∑ j ∈ range (t.slab.blocks * 512), Q [j] * g j = ∑ j ∈ range y.toTable.A, w j * g (X.place y j) := by
        rw [← sum_chosen (X.place y) fun _ u => (B.place_lt its u).trans_le wide]
        refine sum_congr rfl fun j u => congrArg (· * _) ((hQ j (mem_range.1 u)).trans ?_)
        conv_rhs => rw [hn, sum_pieces]
        exact div ▸ sum_congr rfl fun _ _ => sum_congr rfl fun _ u => by simp only [House.V.place, two_digits (mem_range.1 u)]
      simp only [mul_assoc, ← mul_sum, onA]
      rw [sum_congr rfl fun i u => by rw [hP i (mem_range.1 u)], sum_chosen (y.page + ·) fun _ u => (Nat.add_lt_add_left u _).trans_le (B.pages_le its),
        Table.chunks.V, sum_pieces]
      simp only [House.V.page, add_assoc]
    have split (g g' : ℕ → ℕ → ℕ → ℕ → F) : (Folded.overWords.V f t fun side j1 j2 a i => g side j1 j2 a * p i + g' side j1 j2 a * u i) =
        (Folded.overWords.V f t fun side j1 j2 a i => g side j1 j2 a * p i) + Folded.overWords.V f t fun side j1 j2 a i => g' side j1 j2 a * u i := by
      simp only [Folded.overWords.V, sum_add_distrib]
    have lane j (lt : j < y.toTable.A) : onA [j] = Layout.lanes (f.onLane [·]) (Claims.under claims (Reduced.eq.V r 1)) j := by
      rw [h₆ _ (.cons lt .nil)]
      simp only [onFirst_cons, onNone_nil, RowValues.overLanes.V, Layout.lanes, Claims.under, ← List.sum_map_mul_left, sum_list]
      refine congrArg _ (List.map_congr_left fun q _ => ?_)
      rw [show 32 = 4 * 8 from rfl, sum_pieces, mul_sum]
      refine sum_congr rfl fun i u => ?_
      rw [mul_sum]; exact sum_congr rfl fun j v => by rw [onLane i (mem_range.1 u) j (mem_range.1 v)]; ring
    simp only [mul_add, ← mul_assoc, add_assoc, ← add_mul _ _ (u _), split, lies.overWords m, show t.slab.J2 = 1 from (congrArg (·.J2) e).trans B.sizes.1, sum_range_one,
      show t.slab.J1 = X.toTable.J1 from congrArg (·.J1) e, ← sum_add_distrib, Guest.form]
    refine sum_congr rfl fun side _ => ?_
    simp only [add_mul, sum_add_distrib, mul_assoc _ (onPages _), mul_assoc _ a, mul_assoc _ b, mul_assoc (∑ _ ∈ _, _), ← mul_sum]
    rw [pick _ _ _ _ (fun i u => h₇ [i] (.cons u .nil)) (fun i u => h₉ [i] (.cons u .nil)), pick _ _ _ _ (fun i u => h₇ [i] (.cons u .nil)) (fun i u => h₉ [i] (.cons u .nil))]
    rw [pick _ _ (fun p => Reduced.coef.V r 0 * Reduced.eq.V r 2 p) (onA [·]) (fun i u => h₈ [i] (.cons u .nil)) (fun i u => h₀ [i] (.cons u .nil))]
    simp only [Pi.one_apply, one_mul, Arr.size.V, lies.onCard, List.prod_singleton, Guest.number, Guest.onPage, mul_sum]
    exact congrArg₂ _ rfl (congrArg₂ _ rfl (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ u => by rw [lane _ (mem_range.1 u), mul_assoc]))
  · have z₀ : z' [] = ∑ i ∈ range L.rows, f.lambda [i] * y.toTenancy.at y.toTable i := by
      rw [h₃ _ .nil]; simp only [Arr.size.V, rows, List.prod_singleton] at h₂ ⊢
      refine sum_congr rfl fun i u => congrArg _ ((h₂ _ (.cons (mem_range.1 u) .nil)).trans ?_)
      simp only [onFirst_cons, onNone_nil, Tenancy.at]
      split
      · have lt := Nat.mod_lt i (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ‹_›))
        rw [sum_split ‹_› fun _ j => planes [j], h₁ _ (.cons (len ▸ lt) .nil)]; simp [sum_mapIdx_at, len, lt]
      · exact sum_eq_zero fun _ u => sum_eq_zero fun _ v => by rw [if_neg (by have := digits_lt (mem_range.1 u) (mem_range.1 v); omega), zero_mul]
    have v₀ j (lt : j ∈ range y.toTable.A) i (hi : i ∈ range 32) : v [j, i] = Claims.under claims (Reduced.eq.V r 1) j i := by
      rw [h₅ _ (.cons (mem_range.1 lt) (.cons (mem_range.1 hi) .nil)), ← Claims.sum_named count]
      exact sum_congr rfl fun _ u => congrArg _ (h₄ _ (.cons (mem_range.1 u) (.cons (mem_range.1 lt) (.cons (mem_range.1 hi) .nil))))
    simp only [SecretV.at, whole, pow_one, id, z₀, Guest.idle, mul_assoc (μ _ _), Tenant.entries.V, Table.places.V, Table.chunks.V, sum_pieces, Slab.total]
    refine congrArg _ (congrArg _ (congrArg₂ _ (by push_cast; rfl) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans
      (sum_congr rfl fun _ u => sum_congr rfl fun _ _ => sum_congr rfl fun _ w => by rw [v₀ _ u _ w, ← add_assoc]; rfl))))
end Readable.Direct
