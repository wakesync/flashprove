-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps 5 and 6 for regions: the claims on members, and what moves to u. -/
import Direct.RegionLaws
import Direct.FirstStep
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {L : Layout} {q : Lodger} {X : Wide F} {θ θ' : Tabs F} {n i : ℕ} {y : (Placed.V × ℕ) × Region.V} {H : Type}
local notation "c" => cardCount
structure Rents (L : Layout) (y : (Placed.V × ℕ) × Region.V) : Prop where
  (fine : y.2.Fine) (table : y.1.1.toTable = y.2.toTable) (mem : y.1.1.slab ∈ L.tables)
theorem Rents.sizes (h : Rents L y) : y.1.1.slab.J1 = y.2.labels.pages ∧ y.1.1.slab.J2 = 1 ∧ y.1.1.slab.rows = 256 := by
  have := h.fine.table.1; simp only [List.cons.injEq] at this
  simp only [Placed.V.slab, Table.V.slab, h.table, this, (Fine.plain h.fine).2, and_self]
theorem Rents.slab (h : Rents L q.1) {k lanes two a b} : (q.onPages k lanes two a b).slab = q.slab := congrArg (Table.V.slab · q.1.1.1.first) h.table.symm
def pageProduct (n J rows : ℕ) : Summand.V := ⟨stacked [c, n, J, rows], [], .replicate 2 ([0, 1, 2, 3], 1), false, none, true⟩
theorem kind_le {R : Region.V} (h : R.Fine) {p} (lt : p < R.labels.pages) : R.kind p < R.members.length + 1 := by
  unfold Region.V.kind; cases e : R.labels.deal p; exacts [Nat.lt_succ_self _, (Fine.inside h lt e).1.trans (Nat.lt_succ_self _)]
variable (ok : L.Ok) (cards : L.cards = c)
include ok cards
/-- A claim on a member, page by page. -/
theorem Rents.claim (h : Rents L y) (lt : i < y.2.members.length) (view : y.2.Viewed θ) (e : θ y.2.id = L.switch X θ' y.2.id) (w : ArrV) (v) :
    let t := y.2.members[i]!; w.shape = [c, t.J1, t.J2, Table.rows.V t] → inner w (t.slab.read c v θ) = ∑ card ∈ range c, ∑ p ∈ range y.1.1.slab.J1,
      ∑ row ∈ range L.rows, (y.2.labels.deal p).elim 0 (fun k => if i = k.1 ∧ row < Table.rows.V t then w [card, k.2 / t.J2, k.2 % t.J2, row] else 0) *
        L.values X y.1.1.slab v card p 0 row := by
  intro t shape
  obtain ⟨a, b, d⟩ := h.sizes; obtain ⟨-, -, A, le, -, many⟩ := Fine.member h.fine lt
  have wide := (ok.each _ h.mem).2.2.1; change Table.rows.V t ≤ _ at le
  simp only [inner, shape, overAll, a]
  refine sum_congr rfl fun card hc => Eq.trans (b := ∑ k ∈ range (t.J1 * t.J2), ∑ row ∈ range (Table.rows.V t), ∑ p ∈ range y.2.labels.pages,
    if y.2.labels.deal p = some (i, k) then w [card, k / t.J2, k % t.J2, row] * L.values X y.1.1.slab v card p 0 row else 0) ?_ ?_
  · rw [sum_pieces]
    refine sum_congr rfl fun j1 h1 => sum_congr rfl fun j2 h2 => sum_congr rfl fun row hr => ?_
    rw [mem_range] at hc h1 h2 hr
    have long := digits_lt h2 hr
    simp only [two_digits h2, ← mul_ite_zero, ← mul_sum, Layout.values]
    rw [Slab.read, clip, if_pos (by simp [Table.V.slab]; omega)]
    simp only [ite_sum_zero, sum_comm (s := range y.2.labels.pages)]
    refine congrArg _ (sum_congr (by rw [Placed.V.slab, h.table]; exact congrArg _ A) fun x hx => sum_congr rfl fun lane hl => ?_)
    rw [mem_range] at hx hl
    have hx' : x < t.A := A ▸ h.table ▸ hx
    refine (congrArg _ ((congrFun (view i lt) _).trans (Fine.view_at h.fine ⟨hc, h1, hx', h2, hr, hl⟩))).trans ((mul_sum ..).trans (sum_congr rfl fun p hp => ?_))
    have := ok.long_switch (X := X) (θ := θ') (r := row) h.mem (cards ▸ hc) (a ▸ mem_range.1 hp) hx (by rw [b, d]; omega) hl
    rw [d, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    rw [← this, e, mul_ite_zero, Region.V.id, ← h.table]; rfl
  · simp only [sum_comm (t := range y.2.labels.pages)]
    refine sum_congr rfl fun p hp => ?_
    rcases k : y.2.labels.deal p with _ | ⟨j, m⟩; · simp
    by_cases u : i = j; swap; · simp [u, Ne.symm u]
    subst u
    have := many ▸ (h.fine.dealt.inside p (mem_range.1 hp) _ k).2
    simp only [Option.some.injEq, Prod.mk.injEq, true_and, ← ite_sum_zero, sum_ite_eq, mem_range, show m < t.J1 * t.J2 from this, if_true, Option.elim,
      ite_mul, zero_mul, ← sum_filter]
    exact sum_congr (by ext; simp; omega) fun _ _ => rfl
/-- Numbers of members and claims. -/
def Counts (q : Lodger) (n : ℕ) : Prop := ∀ z ∈ q.2, z.member < q.1.2.members.length ∧ z.number < n
/-- **Step 1**, in both directions. -/
theorem Rents.takes [Judge] (h : Rents L y) {X : H → Wide F} {μ : H → Meanings} {θ θ' : H → Tabs F} {zs} {s s₀ : State} (fine : s.Fine)
    (view : ∀ k, y.2.Viewed (θ k) ∧ θ k y.2.id = L.switch (X k) (θ' k) y.2.id)
    (reads : List.Forall₂ (fun t l => ∀ z ∈ l, Over z t.slab ∧ ∀ k, z.Fine (μ k) (θ k) s₀) y.2.members zs) [Nonempty H] :
    wp (Region.takeClaims.V y.2 zs L.rows) s fun b s' => (∃ n, b.2 = pageProduct n y.1.1.slab.J1 L.rows ∧ Counts (y, b.1) n) ∧
      TookRows μ s s' fun k => b.2.value (Lodger.operand (y, b.1) L (X k)) := by
  unfold Region.takeClaims.V V.classOnly; split; swap; · exact wp_fail
  set all := List.flatMap _ zs.zipIdx
  have of x (m : x ∈ all) : x.2 < y.2.members.length ∧ x.1.2 < largest (1 :: zs.map (·.length)) ∧ Over x.1.1 y.2.members[x.2]!.slab ∧
      ∀ k, x.1.1.Fine (μ k) (θ k) s₀ := by
    obtain ⟨l, a, u⟩ := List.mem_flatMap.1 m; obtain ⟨z, b, rfl⟩ := List.mem_map.1 u
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 a)
    have lt' := reads.length_eq ▸ lt
    refine ⟨lt', (by simpa using List.snd_lt_of_mem_zipIdx b : _ < l.1.length).trans_le
      (Ring.le_largest (.tail _ (List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx a)))), ?_⟩
    simpa [lt'] using reads.get lt' lt z.1 (by simpa [e] using List.fst_mem_of_mem_zipIdx b)
  let d (z : MemberClaim.V) k := let t := y.2.members[z.member]!; ∑ card ∈ range c, ∑ p ∈ range y.1.1.slab.J1, ∑ row ∈ range L.rows,
    (y.2.labels.deal p).elim 0 (fun j => if z.member = j.1 ∧ row < Table.rows.V t then z.weights [card, j.2 / t.J2, j.2 % t.J2, row] else 0) *
      L.values (X k) y.1.1.slab z.toRowValues.weight card p 0 row
  refine wp_then (wp_takeAll (μ := μ) (fun x z => (x.2, x.1.2) = (z.member, z.number)) (fun _ => d) fine fun x m s fine => wp_bind (wp_require fun cut => ?_)) ?_
  · obtain ⟨lt, -, ⟨a, b, e, f⟩, g⟩ := of x m
    have same : x.1.1.table.slab = y.2.members[x.2]!.slab := by
      replace cut := of_decide_eq_true cut
      simp only [Table.V.slab, Slab.mk.injEq] at a b e f ⊢
      exact ⟨a, b, e, cut, f.elim (·.2) fun f => by rw [f.2, ← cut, f.1, one_mul], trivial⟩
    have shape : x.1.1.z.shape = [c, _, _, _] := (g (Classical.arbitrary _)).z.2.2.2
    obtain ⟨⟨-, -, -, pos⟩, paged, -⟩ := Fine.member h.fine lt; have := h.fine.wide _ (member_mem lt)
    replace pos := (pos (by rw [paged]; rfl)).2.1
    have sizes := same; simp only [Table.V.slab, Slab.mk.injEq] at sizes
    rw [sizes.2.1, sizes.2.2.2.1, sizes.2.2.2.2.1] at shape
    refine wp_take (f := fun k => y.2.members[x.2]!.slab.read c x.1.1.weight (θ k)) fine (fun k l => ?_) fun w s' e t =>
      wp_pure ⟨rfl, t.congr fun k => h.claim ok cards lt (view k).1 (view k).2 _ _ (e.trans shape)⟩
    rw [(g k).means, RowValues.V.read, same, shape]
    refine (ite_eq_left_iff.2 fun out => (if_neg fun u => out ?_).symm).symm
    simp only [CanonicallyOrderedAdd.mul_pos] at pos; have := ok.cards_pos
    obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ := u
    dsimp only [Table.V.slab] at *
    exact .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil)))
  rintro claims s' ⟨keys, took⟩
  have len := keys.length_eq
  rw [← List.forall₂_map_left_iff (f := fun x : (_ × ℕ) × ℕ => (x.2, x.1.2)) (R := fun a (z : MemberClaim.V) => a = (z.member, z.number)),
    ← List.forall₂_map_right_iff (R := Eq), List.forall₂_eq_eq_eq] at keys
  have once : (claims.map fun z => (z.member, z.number)).Nodup := by
    rw [← keys, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun l _ => .of_map (·.2) (by simp [Function.comp_def, List.nodup_range']), (List.pairwise_map.1 (List.nodup_zipIdx_map_snd zs)).imp ?_⟩
    simp +contextual [Function.onFun, List.disjoint_left, eq_comm]
  have counts : Counts (y, claims) (largest (1 :: zs.map (·.length))) := fun z m => by
    obtain ⟨x, a, e⟩ := List.mem_map.1 (keys ▸ List.mem_map_of_mem m); obtain ⟨e, e'⟩ := Prod.mk.inj e
    exact e ▸ e' ▸ ⟨(of x a).1, (of x a).2.1⟩
  refine wp_bind (wp_pure (wp_pure ⟨⟨_, h.table ▸ rfl, counts⟩, took.congr fun k => ?_⟩))
  rw [show List.zipWith _ all claims = claims.map (d · k) from List.ext_getElem (by simp [len]) (by simp)]
  simp [Summand.V.value, stacked, overAll, prod_range_succ, Lodger.operand, Region.V.onValues, d, ← sum_list, ← h.table, -List.getElem!_eq_getElem?_getD]
  refine sum_congr rfl fun card _ => ?_
  iterate 2 rw [sum_comm (s := range (largest _))]; refine sum_congr rfl fun _ _ => ?_
  rename_i p _ row _
  cases e : y.2.labels.deal p; · simp
  simp only [Option.elim, ← List.sum_map_mul_right, sum_list]
  refine congrArg _ (List.map_congr_left fun z m => ?_)
  rw [sum_eq_single_of_mem z.number (mem_range.2 (counts z m).2) fun _ _ ne => by simp [ne.symm]]
  by_cases u : z.member = ‹ℕ × ℕ›.1; swap; · simp [u]
  simp only [u, true_and]
  refine congrArg (_ * L.values _ _ · _ _ _ _) (funext₂ fun a lane => ?_)
  rw [Region.V.onPlaces, ← List.sum_toFinset _ (once.of_map _), sum_eq_single_of_mem z (by simpa) fun z' m' ne => ?_]
  · simp [Region.V.kind, e, u]
  · have := mt (List.inj_on_of_nodup_map once (List.mem_toFinset.1 m') m) ne
    simp only [Region.V.kind, e, Option.elim, ← u]; split_ifs <;> simp_all
/-- What the move leaves of the product. -/
theorem product_owed {point r} {a : ℕ → F} (left : IsLeft (Summand.placed.V (pageProduct n q.slab.J1 L.rows) point.length) point r)
    (on : ∀ i < L.rows, a i = eqOn (pointOf point) 0 (log2 L.rows) i) (counts : Counts q n) (lanes two ofQ ofL) :
    r.weights.map (·.shape) = [[c], [n], [q.slab.J1], [L.rows]] ∧
    r.owed (pageProduct n q.slab.J1 L.rows) (q.operand L X) = (q.onPages r lanes two ofQ ofL).values + L.l (q.parts r) X a := by
  have w k (lt : k < 4) := left.byCard rfl rfl (a := k) (by simpa [pageProduct, stacked])
  have shapes : r.weights.map (·.shape) = [[c], [n], [q.slab.J1], [L.rows]] := by
    have len : r.weights.length = 4 := by simpa [pageProduct, stacked, Summand.placed.V] using left.length
    have := And.intro (w 0 (by omega)).1 (And.intro (w 1 (by omega)).1 (And.intro (w 2 (by omega)).1 (w 3 (by omega)).1))
    obtain ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩, _⟩ := r <;> simp_all [pageProduct, stacked]
  have three i (lt : i < L.rows) : Reduced.eq.V r 3 i = a i := by simpa [pageProduct, stacked, on i lt] using (w 3 (by omega)).2 i (by simpa [pageProduct, stacked])
  refine ⟨shapes, ?_⟩
  rw [OnPages.V.values, show List.map Arr.size.V _ = [c, n, q.slab.J1, L.rows] by simpa [Function.comp_def] using! congrArg (List.map List.prod) shapes, l_eq]
  simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, pageProduct, stacked, overAll, Lodger.operand, Lodger.parts, Lodger.onPages, sum_range_succ,
    Function.comp_def, ← List.sum_toFinset _ List.nodup_range, Slab.page, cards, -List.getElem!_eq_getElem?_getD]
  refine congrArg₂ _ (by simp only [mul_comm, mul_assoc]) ?_
  rw [List.toFinset_range, sum_comm (t := range c), mul_sum]
  refine sum_congr rfl fun card _ => ?_
  iterate 2 rw [sum_comm (s := range n), mul_sum]; refine sum_congr rfl fun _ m => ?_
  simp only [three _ (mem_range.1 m), Layout.values, Layout.part, Slab.number, Slab.blocks, mul_sum, sum_mul, zero_mul, add_zero]
  iterate 2 rw [sum_comm (s := range n)]; refine sum_congr rfl fun _ _ => ?_
  simp only [Region.V.onPlaces, ← List.sum_map_mul_right, ← List.sum_map_mul_left, sum_list]
  refine congrArg _ (List.map_congr_left fun z m => ?_)
  rw [sum_eq_single_of_mem z.number (mem_range.2 (counts z m).2) fun _ _ ne => by simp [ne.symm]]
  split <;> simp; ring
omit ok cards
/-- The places of s are places of t. -/
def Slab.In (s t : Slab) : Prop := s.A = t.A ∧ ∀ j1 < s.J1, ∀ j2 < s.J2, ∃ i1 < t.J1, ∃ i2 < t.J2, ∀ a, s.number j1 j2 a = t.number i1 i2 a
theorem Slab.In.refl {t : Slab} : t.In t := ⟨rfl, fun _ a _ b => ⟨_, a, _, b, fun _ => rfl⟩⟩
theorem page_number (t : Slab) (p a) : (t.page p).number 0 0 a = t.number p 0 a := by simp [Slab.page, Slab.number]
theorem Rents.page (h : Rents L y) {p} (lt : p ∈ List.range y.1.1.slab.J1) : (y.1.1.slab.page p).In y.1.1.slab := ⟨rfl, fun _ a _ b =>
  ⟨p, List.mem_range.1 lt, 0, h.sizes.2.1.ge, by rw [Nat.lt_one_iff.1 a, Nat.lt_one_iff.1 b]; exact page_number _ p⟩⟩
theorem places_page (t : Slab) (p) (g : ℕ → ℕ → ℕ → ℕ → F) : L.places (t.page p) g = ∑ s ∈ range L.sides, ∑ a ∈ range t.A, g s 0 0 a := by
  simp [Layout.places, Slab.page]
theorem Rents.kinds (h : Rents L y) (f : ℕ → Slab → F) : let gs := y.2.groups y.1.1.slab
    ∑ k ∈ range gs.length, ((gs.getD k []).map (f k)).sum = ∑ p ∈ range y.1.1.slab.J1, f (y.2.kind p) (y.1.1.slab.page p) := by
  rw [← sum_fiberwise_of_maps_to (g := y.2.kind) fun p m => mem_range.2 (kind_le h.fine (h.sizes.1 ▸ mem_range.1 m))]
  refine sum_congr (by simp [Region.V.groups]) fun k m => ?_
  rw [Region.V.groups, List.getD_eq_getElem _ _ (by simpa using m), List.getElem_map, List.getElem_range, List.map_map,
    ← List.sum_toFinset _ (List.nodup_range.filter _)]
  exact sum_congr (by ext; simp) fun p m => by rw [(mem_filter.1 m).2]; rfl
theorem Rents.diagonal (h : Rents L y) (d : Diagonal (y.2.groups y.1.1.slab) L X) (lt : i < L.rows) : L.totals X y.1.1.slab i = L.gram X y.1.1.slab i i := by
  have e (g : Row F) : L.adds y.1.1.slab g = ∑ p ∈ range y.1.1.slab.J1, L.adds (y.1.1.slab.page p) g := by
    simp only [Layout.adds, places_page, page_number]; rw [sum_comm]; simp [Layout.places, h.sizes]
  have := (h.kinds fun _ => (L.totals X · i)).symm.trans ((sum_congr rfl fun k m => d _ (by simp [mem_range.1 m]) i lt).trans (h.kinds fun _ => (L.gram X · i i)))
  simpa only [Layout.totals, Layout.gram, e, sum_comm (t := range y.1.1.slab.J1)] using this
section
variable {ofQ ofL : F} {u v : ℕ → F} {r : Row F}
variable (L ofQ ofL u v r) in
def Layout.piece (y : Layout.Left F) : F := ofQ * y.onSquares * L.adds y.t (r * r) + ofL * y.onTotals * L.adds y.t r + L.places y.t fun s j1 j2 a =>
  (∑ card ∈ range L.half, u card * y.onChunk (L.half * s + card) j1 j2) * ofL * Layout.lanes v y.w a * r s (y.t.number j1 j2 a)
theorem folded_eq (total : ∑ i ∈ range L.half, u i = 1 ∧ ∑ i ∈ range 32, v i = 1) (all) : L.folded all ofQ ofL u v r = (all.map (L.piece ofQ ofL u v r)).sum := by
  simp only [Layout.folded, Layout.squares, Layout.linear, ← List.sum_map_mul_left, sum_list, ← List.sum_map_add]
  refine congrArg _ (List.map_congr_left fun y _ => ?_)
  simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, total, one_mul, Layout.piece, mul_assoc, add_assoc]
  simp only [Layout.places, mul_sum, Layout.lanes, sum_mul]
  refine congrArg _ (congrArg _ ?_)
  iterate 4 rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]; refine sum_congr rfl fun _ _ => ?_
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
include ok
theorem spread_cut (absent : L.Absent r) {t} (m : t ∈ L.tables) (g : ℕ → ℕ → ℕ → ℕ → F → F) (zero : ∀ s j1 j2 a, g s j1 j2 a 0 = 0) :
    ∑ s ∈ range L.sides, ∑ j1 ∈ range t.J1, ∑ j2 ∈ range t.J2, ∑ a ∈ range (t.blocks * 512), g s j1 j2 a (r s (t.number j1 j2 a)) =
      L.places t fun s j1 j2 a => g s j1 j2 a (r s (t.number j1 j2 a)) :=
  sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => absent.chunk ok m (mem_range.1 a) (mem_range.1 b) (mem_range.1 d) _ (zero _ _ _)
/-- **A region's masked weights** make up its terms on the fold. -/
theorem Rents.moved (h : Rents L q.1) (absent : L.Absent r) (f : Folded.V) (k lanes two) : let z := q.onPages k lanes two ofQ ofL
    let piece := L.piece ofQ ofL (f.onCard [·]) (f.onLane [·]) r; L.dot (z.linear L f) r + L.dot z.squares (r * r) =
      Reduced.coef.V lanes 0 * ((onGrams two (q.1.2.groups q.slab) q.1.1.2).map piece).sum + Reduced.coef.V lanes 0 * ((q.parts k).map piece).sum := by
  intro z piece
  rw [sum_onGrams, h.kinds fun j s => piece ⟨s, two.onSquares (_ + j), two.onTotals (_ + j), 0, 0⟩, OnPages.V.linear, OnPages.V.squares, h.slab,
    Layout.dot_spread ok h.mem, Layout.dot_spread ok h.mem, spread_cut ok absent h.mem (fun _ _ _ _ x => _ * x) (by simp),
    Lodger.parts, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [Pi.mul_apply]
  rw [spread_cut ok absent h.mem (fun _ _ _ _ x => _ * (x * x)) (by simp)]
  simp only [piece, Layout.piece, Function.comp, Layout.adds, places_page, page_number]
  simp only [Layout.places, h.sizes.2.1, sum_range_one, mul_sum, ← sum_add_distrib, sum_comm (t := range L.sides)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun a m => ?_
  simp only [mem_range.1 m, if_true, z, Lodger.onPages, Pi.mul_apply, Pi.zero_apply, mul_zero, sum_const_zero, mul_comm _ (Reduced.eq.V k 0 _), mul_left_comm _ (Reduced.eq.V k 0 _),
    ← mul_assoc, ← sum_mul]
  ring
end
end Readable.Direct
