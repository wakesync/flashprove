-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A prescribed table's copy, in the words of the stage. -/
import Direct.CopiesRuled
import Direct.CopiesClean
noncomputable section
namespace Readable
open Direct List
local notation "𝔽" => Direct.F
variable [Setting] {q : Queries.V} {link : Atom.V} {d : Queried.V} {t source : Grid.V} {σ : List ℕ → List ℕ} {θ ρ : Tabs 𝔽} {η : Place}
  {y z : Ruled.V} {c : Copy.V} {A : Axes} {honest : Bool}
/-- The source's chunk and a at the copy's place of number x. -/
def Queries.V.behind (q : Queries.V) (c : Copy.V) (d : Queried.V) (card x : ℕ) : List ℕ := let G := ceilDiv d.table.toTable.A q.g
  [x / G, q.picked d.table (card / (Setting.parameters.cards / q.sides)) 0 (c.pageOf (x / G)) (x % G)]
namespace Links
variable (L : Links q link c d t source)
include L
theorem sizes : source.table.J2 = volume source.j2 ∧ c.whole.J1 = volume t.j1 ∧ c.whole.A = volume t.along :=
  ⟨Nat.eq_of_mul_eq_mul_right (slots_pos L.fair.1) (by rw [L.fair.1.sizes.2.2, volume_append, L.slots]),
    L.kind.2 ▸ L.fair.2.sizes.1, L.kind.2 ▸ L.fair.2.sizes.2.1⟩
theorem place (r : InRange η) : index (Grid.place.V t) η = c.whole.A * index t.j1 η + index t.along η ∧
    index t.j1 η < c.whole.J1 ∧ index t.along η < c.whole.A := by
  have lt {A} (m) := index_lt r (group_pos (A := A) L.fair.2 m)
  rw [Grid.place.V, L.same.2.2.2.1, append_nil, index_append, L.sizes.2.1, L.sizes.2.2]
  exact ⟨rfl, lt (.tail _ (.head _)), lt (.tail _ (.tail _ (.head _)))⟩
/-- Both tables are plain, or the copy's chunks are the source's. -/
theorem cases : (source.table.paged = none ∧ t.table.paged = none) ∨ (source.table.paged.isSome ∧ t.table.paged = source.table.paged) ∧
    t.j1 = source.j1 ++ source.j2 ∧ c.whole.A = ceilDiv source.table.A q.g := by
  have p := L.own.pages; have e : t.table.paged = _ := L.kind.2 ▸ L.own.like.2.2; have := L.paged
  cases k : c.page <;> rw [k] at p this; · exact .inl ⟨p.1, e.trans p.1⟩
  exact .inr ⟨⟨p.1 ▸ rfl, e⟩, this rfl, Nat.eq_of_mul_eq_mul_left L.own.places.2.1 (L.own.places.1.trans (p.2.1 ▸ rfl))⟩
theorem awake (r : InRange η) : t.Awake (t.seat.map η) ↔ source.table.liveAt (index (Grid.place.V t) η / ceilDiv source.table.A q.g) = 1 := by
  rw [Grid.V.Awake, Table.V.liveAt, Table.V.liveAt]
  obtain ⟨a, b⟩ | ⟨⟨-, a⟩, -, b⟩ := L.cases; · rw [a, b]; rfl
  rw [(L.place r).1, ← b, (two_digits (L.place r).2.2).1, a, Grid.V.seat, Grid.place.V, map_cons, tail_cons, append_assoc, map_append, flat_map]
theorem moves (g0 : 0 < q.g) : ∃ σ, Moves link t source σ ∧ ∀ η, InRange η → (Grid.drawn.V source).map η = σ (t.seat.map η) →
    [source.j1 ++ source.j2, source.along].map (index · η) = q.behind c d (η t.card) (index (Grid.place.V t) η) := by
  have G := L.fair.1; have Z := L.fair.2; have A := L.own.count.2
  have n : (t.seat ++ Grid.drawn.V source).Nodup := L.axes ▸ L.good.fine.nodup
  have once : (Grid.place.V source).Nodup := G.axes.1.of_cons.of_append_left.of_append_left
  have perm : [source.j1 ++ source.j2, source.along].flatten.Perm (Grid.place.V source) := by
    simpa [Grid.place.V] using perm_append_comm.append_left _
  have pos v (m : v ∈ Grid.place.V source) := G.axes.2.2 v (by simp [Grid.axes.V, m])
  have sub : Grid.drawn.V source ⊆ Grid.place.V source := diff_subset ..
  have whole : ceilDiv source.table.A q.g = volume source.along / q.g := by
    obtain ⟨k, e⟩ := L.whole; rw [G.sizes.2.1, e, ceilDiv, Nat.add_sub_assoc g0, Nat.mul_add_div g0, Nat.div_eq_of_lt (by omega), Nat.mul_div_cancel_left _ g0]; rfl
  have low η (r : InRange η) : index (Grid.place.V t) η < ceilDiv source.table.A q.g * volume (source.j1 ++ source.j2) := by
    rw [(L.place r).1, volume_append, ← G.sizes.1, ← L.sizes.1, mul_comm (ceilDiv ..), ← L.own.places.1]
    exact digits_lt (L.place r).2.1 (L.place r).2.2
  have G0 := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt (low 0 .zero))
  have pick (x : List ℕ) : ∃ ξ, InRange ξ ∧ ∀ η, InRange η → x = t.seat.map η → [source.j1 ++ source.j2, source.along].map (index · ξ) =
      q.behind c d (η t.card) (index (Grid.place.V t) η) := by
    by_cases h : ∃ η, InRange η ∧ x = t.seat.map η; swap; · exact ⟨0, .zero, fun η r e => (h ⟨η, r, e⟩).elim⟩
    obtain ⟨η, r, rfl⟩ := h
    refine (exists_indices (perm.nodup_iff.2 once) (is := q.behind c d (η t.card) (index (Grid.place.V t) η)) (.cons ?_ (.cons ?_ .nil))).imp
      fun ξ => .imp_right fun e ζ _ u => by rw [e, (cons.inj u).1, index_congr (map_inj_left.1 (cons.inj u).2)]
    · exact A ▸ Nat.div_lt_of_lt_mul (low η r)
    · exact (pickIn_lt g0 (Nat.mod_lt _ (A ▸ G0)) _).1.trans_eq (A.trans G.sizes.2.1)
  choose ξ r e using pick
  have iff η (s : InRange η) : (Grid.drawn.V source).map η = (Grid.drawn.V source).map (ξ (t.seat.map η)) ↔
      [source.j1 ++ source.j2, source.along].map (index · η) = q.behind c d (η t.card) (index (Grid.place.V t) η) := by
    have e := e _ η s rfl; rw [map_inj_left]
    refine ⟨fun u => ?_, fun u v m => indices_inj (fun v m => pos v (perm.subset m)) s (r _) (u.trans e.symm) v (perm.symm.subset (sub m))⟩
    obtain ⟨a, -⟩ | ⟨⟨a, -⟩, b, k⟩ := L.cases <;> simp only [Grid.drawn.V, Grid.shared.V, a] at u
    · exact e ▸ map_congr_left fun B a => index_congr fun v m => u v (perm.subset (mem_flatten.2 ⟨B, a, m⟩))
    refine congrArg₂ _ (by rw [(L.place s).1, A, ← k, (two_digits (L.place s).2.2).1, b]) (.trans ?_ (cons.inj e).2)
    exact congrArg (· :: []) (index_congr fun v m => u v (mem_diff_of_mem (by simp [Grid.place.V, m]) fun j =>
      (nodup_append.1 (perm.nodup_iff.2 once)).2.2 v j v (by simpa) rfl))
  refine ⟨fun x => (Grid.drawn.V source).map (ξ x), ⟨L.good, L.axes, fun x _ => onAxes_map (r x) fun v m => pos v (sub m), fun θ x w h k l => ?_,
    ⟨L.same.1, L.same.2.1, L.same.2.2.1⟩, Z.axes.1, fun v m => ⟨Z.axes.2.2 v m, (Z.axes.2.1 v m).2⟩, ⟨Z.masks, fun v m u => ?_⟩, fun η s => ?_, ?_,
    L.kind.2 ▸ L.own.like.2.1, fun u η s k => ?_⟩, fun η s => (iff η s).1⟩
  · obtain ⟨η, s, u⟩ := exists_place n (is := x ++ w) (by rw [Readable.sizes, map_append]; exact rel_append h k)
    rw [map_append] at u; obtain ⟨rfl, rfl⟩ := append_inj u (by simpa [Readable.sizes] using h.length_eq)
    rw [← map_append, Grid.V.seat, ← L.axes, L.val θ η s, ← whole]
    refine if_congr ((and_iff_right ((L.awake s).1 l)).trans (.trans ?_ (iff η s).symm)) rfl rfl
    have := Nat.mul_le_mul_left q.g (Nat.succ_le_of_lt (Nat.mod_lt (index (Grid.place.V t) η) G0))
    conv_rhs at this => rw [whole, Nat.mul_div_cancel' L.whole, ← G.sizes.2.1]
    rw [Nat.mul_succ] at this
    simp only [Queries.V.behind, map_cons, map_nil, cons.injEq, and_true, L.cards, L.sides, offset_eq, Queries.V.picked, Layout.picked, pickIn,
      show d.table.slab.A = _ from A, A, mul_zero, zero_add, min_eq_left (Nat.le_sub_of_add_le' this), Nat.mod_mod]
  · obtain ⟨μ, i⟩ := exists_mem_of_ne_nil _ u; obtain ⟨big, j⟩ := Z.placed v m μ i
    refine ⟨big, (mem_append.1 ((take_append_drop t.seat.length (Grid.sized.V t)).symm ▸ m :)).resolve_right fun k => ?_⟩
    have k := mem_bare k; have once : (Grid.axes.V t).Nodup := Z.axes.1; have u : bare (Grid.axes.V t) = Grid.axes.V t := Z.axes.2.1.unmasked.bare
    rw [Grid.axes.V, append_assoc] at once u
    rw [bare, map_drop, ← bare, Grid.sized.V, bare_masked, Grid.axes.V, append_assoc, u, Grid.V.seat, drop_left] at k
    exact disjoint_of_nodup_append once (by simp only [Grid.place.V, mem_cons, mem_append] at j ⊢; tauto) k
  · have a : ind (Alive (Grid.sized.V t) η) = t.table.liveAt (index (t.j1 ++ t.j2) η) := Z.paged.1 η s
    rw [L.same.2.2.2.1, append_nil] at a
    rw [Grid.V.Awake, Grid.V.seat, Grid.place.V, map_cons, tail_cons, append_assoc, map_append, flat_map, ← ind_eq_one (p := Alive _ _),
      ← ind_eq_one (p := Alive (Grid.sized.V source) _),      G.paged.1 η s]
    refine ⟨a ▸ .rfl, ?_⟩
    obtain ⟨a, b⟩ | ⟨⟨-, b⟩, k, -⟩ := L.cases <;> simp only [Table.V.liveAt, *, Option.elim]
  · obtain ⟨a, b⟩ | ⟨⟨a, b⟩, k, -⟩ := L.cases <;> simp [Grid.shared.V, *, L.same]
  · have lt := index_lt s (A := source.j2) (volume_pos fun v m => pos v (by simp [Grid.place.V, m]))
    have : c.whole.A = ceilDiv source.table.A q.g * volume source.j2 := Nat.eq_of_mul_eq_mul_left L.own.places.2.1 (by
      rw [L.own.places.1, ← L.kind.2, u, L.sizes.1]; ring)
    rw [← (two_digits (a := index source.j1 η) lt).1, ← index_append, show index (_ ++ _) η = _ from (cons.inj ((iff η s).1 k)).1,
      Nat.div_div_eq_div_mul, A, ← this, (L.place s).1, (two_digits (L.place s).2.2).1]
end Links

/-- All that is known of the copy z of y. -/
structure CopyOf (q : Queries.V) (c : Copy.V) (y z : Ruled.V) : Prop where
  (table : z.toGrid.table = c.whole) (cards : z.toGrid.card.size = Setting.parameters.cards) (exact : z.exact = [])
  grid : ({ z.toGrid with table := { c.whole with zeros := 0 } } : Grid.V).Fair
  rules : ∀ a ∈ z.rules, (∀ s ∈ a.terms, s.Good) ∧ a.axes.Nodup ∧ a.axes ⊆ Grid.axes.V z.toGrid ∧ z.toGrid.seat ⊆ a.axes
  wholes : ∀ a ∈ z.wholes, a.1.Good ∧ a.1.axes ⊆ Grid.axes.V z.toGrid ∧ ∀ θ η, InRange η → ¬z.toGrid.live η → a.1.val θ (a.1.axes.map η) = 0
  sound : ∀ θ ρ, y.Forced θ ρ → c.Narrow y.toGrid.table θ → (∀ η, InRange η → z.toGrid.live η → z.Met θ false η) → c.Mirrors q y.toGrid.table θ ρ
  honest : ∀ θ honest, (∀ η, InRange η → y.toGrid.live η → y.At θ honest η) → c.Mirrors q y.toGrid.table θ θ →
    c.Narrow y.toGrid.table θ ∧ ∀ η, InRange η → z.toGrid.live η → z.Met θ honest η
theorem IsCopy.copyOf (C : IsCopy link σ y z) (G : y.Good) (L : Links q link c d z.toGrid y.toGrid)
    (number : ∀ η, InRange η → (Grid.drawn.V y.toGrid).map η = σ (z.toGrid.seat.map η) →
      [y.toGrid.j1 ++ y.toGrid.j2, y.toGrid.along].map (index · η) = q.behind c d (η z.toGrid.card) (index (Grid.place.V z.toGrid) η)) :
    CopyOf q c y z := by
  have M := C.moves; have Z := L.fair.2; have Y := L.fair.1; have O := L.own; have table := L.kind.2
  have low {η A} (r : InRange η) (m) := index_lt r (group_pos (A := A) Z m)
  have slot {η} (r : InRange η) : index z.toGrid.slots η < y.toGrid.table.slots := by
    rw [L.slots, ← L.same.2.1]; exact index_lt r (volume_pos fun v m => (M.bare v (by simp [Grid.axes.V, m])).1)
  have at0 θ η (r : InRange η) : z.toGrid.at θ η = fun k => c.whole.slab.entry θ (η z.toGrid.card) (index z.toGrid.j1 η) (index z.toGrid.along η) 0
      (c.whole.width * index z.toGrid.slots η + k) (index z.toGrid.lanes η) := funext fun k => (at_spot Z).trans <| by
    have := (slot r).trans_eq O.like.1.symm
    simp only [Grid.V.spot, table, L.same.2.2.2.1, nil_append, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; rfl
  have all {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} : (∀ η, InRange η → P (η z.toGrid.card) (index z.toGrid.j1 η) (index z.toGrid.along η)
      (index z.toGrid.slots η) (index z.toGrid.lanes η)) ↔ ∀ j1 < c.whole.J1, ∀ a < c.whole.A, ∀ card < Setting.parameters.cards, ∀ lane < 32,
      ∀ slot < y.toGrid.table.slots, P card j1 a slot lane := by
    refine ⟨fun h j1 b i f card a lane l slot s => ?_, fun h η r => h _ (L.place r).2.1 _ (L.place r).2.2 _ (L.cards ▸ r _ (M.bare _ (.head _)).1) _
      ((low r (by simp [Grid.V.groups])).trans_eq Z.lanes) _ (slot r)⟩
    obtain ⟨η, r, v⟩ := exists_indices (gs := z.toGrid.groups) (groups_flatten ▸ M.nodup) (.cons (by simpa [L.cards] using a) <|
      .cons (L.sizes.2.1 ▸ b) <| .cons (L.sizes.2.2 ▸ f) <| .cons (by simpa [L.same, ← L.slots] using s) <| .cons (l.trans_eq Z.lanes.symm) .nil)
    simp only [Grid.V.groups, map_cons, index_one, cons.injEq, L.same.2.2.2.1, nil_append] at v
    simpa only [v] using h η r
  have iff θ ρ : c.Mirrors q y.toGrid.table θ ρ ↔ ∀ η, InRange η → z.toGrid.live η → ∀ k < y.toGrid.table.width,
      z.toGrid.at θ η k = y.toGrid.at ρ (moved σ y.toGrid z.toGrid η) k := by
    let s := y.toGrid.table; let N := ceilDiv s.A q.g
    refine .trans ?_ ((all (P := fun card j1 a slot lane => let x := c.whole.A * j1 + a; s.liveAt (x / N) = 1 → ∀ k < s.width,
      c.whole.slab.entry θ card j1 a 0 (c.whole.width * slot + k) lane = s.slab.entry ρ card (x / N / s.J2) (q.picked d.table
        (card / (Setting.parameters.cards / q.sides)) 0 (c.pageOf (x / N)) (x % N)) (x / N % s.J2) (s.width * slot + k) lane)).symm.trans
      (forall₂_congr fun η r => imp_congr ((L.place r).1 ▸ ((M.alive η r).1.trans (L.awake r)).symm) (forall₂_congr fun k _ => ?_)))
    · simp only [Copy.V.Mirrors, O.queried, head!_cons]
      refine ⟨fun h j1 b a f card e lane l slot u live => ?_, fun h n b live i f card e lane l slot u => ?_⟩
      · have lt := (digits_lt b f).trans_eq O.places.1
        simpa only [Nat.div_add_mod, two_digits f] using h _ (Nat.div_lt_of_lt_mul (lt.trans_eq (mul_comm ..))) live _
          (Nat.mod_lt (c.whole.A * j1 + a) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt))) card e lane l slot u
      · have lt := (digits_lt b f).trans_eq O.places.1.symm
        have := h _ (Nat.div_lt_of_lt_mul (lt.trans_eq (mul_comm ..))) _ (Nat.mod_lt (N * n + i) (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt lt)))
          card e lane l slot u
        simp only [N, s, Nat.div_add_mod, two_digits f] at this; exact this live
    obtain ⟨r', -, at'⟩ := M.moved r
    have off {A} (h : A ⊆ Grid.axes.V z.toGrid) : index A (moved σ y.toGrid z.toGrid η) = index A η := index_congr fun v m => C.off G v (h m)
    have := number _ r' at'
    have lt := index_lt r' (A := y.toGrid.j2) (volume_pos fun v m => Y.axes.2.2 v (by simp [Grid.axes.V, Grid.place.V, m]))
    rw [off (A := Grid.place.V _) (by simp [Grid.axes.V]), C.off G _ (.head _), (L.place r).1, Queries.V.behind, O.count.2] at this
    simp only [map_cons, cons.injEq, index_append, ← L.sizes.1] at this lt
    rw [at0 θ η r, ← this.2.1, ← this.1, (two_digits lt).1, (two_digits lt).2, at_spot Y, Grid.V.spot, index_append, ← L.slots, ← L.same.1,
      ← L.same.2.1, ← L.same.2.2.1, off (A := z.toGrid.slots) fun v m => by simp [Grid.axes.V, m],
      off (A := z.toGrid.lanes) fun v m => by simp [Grid.axes.V, m], C.off G _ (.head _), (two_digits (slot r)).1, (two_digits (slot r)).2]; rfl
  have right {α} {R : α → α → Prop} {l m} (h : Forall₂ R l m) : ∀ b ∈ m, ∃ a, R a b := by
    induction h with | nil => nofun | cons p _ ih => exact forall_mem_cons.2 ⟨⟨_, p⟩, ih⟩
  have narrow θ : (∀ η, InRange η → z.toGrid.live η → z.narrowAt y θ η) ↔ c.Narrow y.toGrid.table θ := by
    refine .trans (forall₂_congr fun η r => ?_) ((all (P := fun card j1 a slot lane => c.whole.liveAt j1 = 1 →
      let x k := c.whole.slab.entry θ card j1 a 0 (c.whole.width * slot + k) lane; (∀ k < y.toGrid.table.width, Bit (x k)) ∧
        ∀ rule ∈ y.toGrid.table.rules, ruleAt rule y.toGrid.table.width x = 0)).trans ?_)
    · rw [Ruled.V.narrowAt, at0 θ η r, Grid.V.live, (M.alive η r).1, Grid.V.Awake, table, Grid.V.seat, Grid.place.V, map_cons, tail_cons,
        append_assoc, map_append, flat_map]
    · rw [Copy.V.Narrow, O.like.1]; exact ⟨fun h j a l i b k e n f s g => h j a i b k e n f s g l, fun h j a i b k e n f s g l => h j a l i b k e n f s g⟩
  exact ⟨table, L.cards, C.exact, table ▸ Z, fun a m => (right C.rules a m).choose_spec.1,
    fun a m => let ⟨_, h⟩ := right C.wholes a m; ⟨h.2.2.good, h.2.1, fun θ η r n => h.2.2.dark θ η r (mt (M.alive η r).1.2 n)⟩,
    fun θ ρ f k h => (iff θ ρ).2 fun η r l => C.forced G r l f fun ξ r l => ⟨(narrow θ).2 k ξ r l, h ξ r l⟩,
    fun θ _ h k => have u η r l := C.kept (η := η) G r l h ((iff θ θ).1 k); ⟨(narrow θ).1 fun η r l => (u η r l).1, fun η r l => (u η r l).2⟩⟩
end Readable
