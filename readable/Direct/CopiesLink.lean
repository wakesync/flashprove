-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The link between a copy and its source. -/
import Direct.Twins.CopyLink
import Direct.QueryPoint
import Direct.ChunkDigits
import Direct.TensorAlgebra
import Direct.BatchDraw
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset KL QueryState.V
variable [Setting] {A B : Axes} {η : Place} {q : Queries.V} {c : Copy.V} {source : Grid.V} {d : Queried.V}
theorem ceilDiv_whole {g n : ℕ} (g0 : 0 < g) (h : g ∣ n) : ceilDiv n g = n / g := by
  obtain ⟨k, rfl⟩ := h; rw [ceilDiv, Nat.add_sub_assoc g0, Nat.mul_add_div g0, Nat.div_eq_of_lt (by omega), Nat.mul_div_cancel_left _ g0, add_zero]
theorem _root_.Readable.Copy.V.Of.own' {stage s} (O : c.Of q.toFolded.tables q.g stage) (ok : q.Ok) (its : c.source = some s) :
    ∃ d, d.stage = stage ∧ c.Own q s d := by
  obtain ⟨one, -, slots, width, -⟩ := O.own _ its; obtain ⟨d, e, rfl⟩ := List.map_eq_singleton_iff.1 one
  obtain ⟨m, a, b, -⟩ := Of.mem O (d := d) (by simp [e]); have p := (ok.lies.plain _ m).1
  exact ⟨d, a, e, its, m, ⟨b, rfl⟩, ⟨by simp [O.places, e, b], O.pos.1, O.runs.2 _ its⟩, ⟨O.whole.1, O.whole.2.2.2.1, O.whole.2.2.2.2.1, O.pos.2.2.2.2⟩,
    ⟨slots, width, O.whole.2.2.1.trans p.symm⟩, by rw [O.runs.1]; exact ⟨p, rfl, rfl⟩⟩
theorem picks_at (ok : q.Ok) {x} (m : x ∈ q.toFolded.tables) (whole : q.g ∣ x.toTable.A) : ∃ M, q.picks.lookup x.toTable.id = some M ∧
    let t := x.toTable; ∀ side < q.sides, ∀ n < t.J1 * t.J2, ∀ i < t.A / q.g, ∀ j1, ∀ a < t.A, ∀ j2 < t.J2,
    M [t.J1 * t.J2 * (t.A / q.g) * side + (t.A / q.g * n + i), t.J2 * (t.A * (t.J1 * side + j1) + a) + j2] =
      if t.J2 * j1 + j2 = n ∧ a = q.g * i + q.digit (Queries.offset.V q x side n i) % q.g then 1 else 0 := by
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  obtain ⟨M, look, -, picks⟩ := ok.picks _ m
  refine ⟨M, look, fun side hs n hn i hi j1 a ha j2 h2 => ?_⟩
  have p2 := Nat.zero_lt_of_lt h2
  rw [ceilDiv_whole g0 whole] at picks
  have := picks side hs _ (Nat.div_lt_of_lt_mul (hn.trans_eq (mul_comm ..))) _ (Nat.mod_lt n p2) i hi
  have room : q.g * i + q.g ≤ x.toTable.A := by rw [← mul_add_one, ← Nat.mul_div_cancel' whole]; exact Nat.mul_le_mul_left _ hi
  simp only [Nat.div_add_mod, Queries.V.picked, Layout.picked, ← offset_eq, pickIn, show x.slab.J2 = x.toTable.J2 from rfl,
    show x.slab.A = x.toTable.A from rfl, min_eq_left (Nat.le_sub_of_add_le' room), Nat.mod_mod] at this
  refine (this _).trans (if_congr ?_ rfl rfl)
  rw [digit_eq h2 (Nat.mod_lt _ p2), digit_eq ha ((Nat.add_lt_add_left (Nat.mod_lt _ g0) _).trans_le room), Nat.add_left_cancel_iff, and_right_comm,
    ← digit_eq h2 (Nat.mod_lt _ p2), Nat.div_add_mod]
theorem exists_masking (G : source.Fair) : ∃ μ : Axis → Axis, Grid.sized.V source = (Grid.axes.V source).map μ ∧ ∀ A ⊆ Grid.axes.V source,
    Readable.bare (A.map μ) = A ∧ A.filterMap (List.lookup · ((Grid.axes.V source).zip (Grid.sized.V source))) = A.map μ := by
  have b : Readable.bare (Grid.sized.V source) = Grid.axes.V source := bare_masked.trans G.axes.2.1.unmasked.bare
  obtain ⟨μ, e⟩ : ∃ μ, (Grid.axes.V source).map μ = Grid.sized.V source := ⟨_, map_lookup_zip G.axes.1 (by rw [← b, length_bare]) id⟩
  refine ⟨μ, e.symm, fun A s => ⟨?_, ?_⟩⟩
  · rw [← e, Readable.bare, List.map_map] at b; rw [Readable.bare, List.map_map]
    exact (List.map_congr_left fun v m => List.map_inj_left.1 (b.trans (List.map_id _).symm) v (s m)).trans (List.map_id _)
  rw [← e, ← List.filterMap_eq_map]; refine List.filterMap_congr fun v m => ?_
  replace m := s m; clear * - m; generalize Grid.axes.V source = l at m
  induction l with
  | nil => cases m
  | cons w l ih => by_cases e : v = w <;> simp_all [List.lookup_cons, beq_false_of_ne]
/-- All masks have switches. -/
def AllSwitched (A : Axes) : Prop := ∀ v ∈ A, ∀ m ∈ v.masks, 0 < v.size ∧ m.Fits v.size ∧ m.switch.isSome
theorem AllSwitched.alive (h : AllSwitched A) (r : InRange η) : Alive A η ↔ ∀ m ∈ A.flatMap (·.masks), maskValue m.switch.get!.2 0 = 1 := by
  rw [List.forall_mem_flatMap]; refine forall₄_congr fun v k m u => ?_
  obtain ⟨p, f, s⟩ := h v k m u; obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 s
  rw [Mask.On, f.2 w e _ (r { v with masks := [] } p), e]; rfl
theorem AllSwitched.groups (h : AllSwitched A) {m n name} (k : m ∈ A.flatMap (·.masks)) :
    Mask.Fits ⟨name, n, { m.switch.get!.2 with step := 0 }, m.switch.get!⟩ n := by
  obtain ⟨v, k, u⟩ := List.mem_flatMap.1 k; obtain ⟨p, f, s⟩ := h v k m u; obtain ⟨w, e⟩ := Option.isSome_iff_exists.1 s
  have := (f.2 w e 0 p).symm.trans (f.value p)
  simp only [e, Option.get!_some, Mask.Fits, maskValue, zero_mul, mul_zero, Option.mem_def, Option.some.injEq, forall_eq'] at this ⊢
  exact ⟨⟨if m.On 0 then n else 0, fun i l => by rw [this]; split <;> simp [*]⟩, fun _ _ => trivial⟩
variable [Judge] {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State}
theorem wp_linkOf (ok : x.Ok) (lt : d.stage < x.queries.size) (O : c.Own x.queries[d.stage]! source.table d) (G : source.Fair)
    (plain : source.table.slots = Readable.volume source.slots) : wp (linkOf.V source c) (x, i, o, s) fun y r => ∃ n, s.count ≤ n ∧
      r = ({ x with links := y.2 :: x.links }, i, o, { s with count := n }) ∧ Ok { x with links := y.2 :: x.links } ∧
      Links x.queries[d.stage]! y.2 c d y.1 source := by
  have Q := ok.1 _ (get_mem lt)
  have g0 := Nat.pos_of_dvd_of_pos Q.g (by decide)
  obtain ⟨μ, sized, own⟩ := exists_masking G
  have N := G.axes.1; have P := G.axes.2
  have back {v} (m : v ∈ Grid.axes.V source) : { μ v with masks := [] } = v := (List.cons.inj (own [v] (by simpa)).1).1
  have placed v (k : v ∈ Grid.axes.V source) m (u : m ∈ (μ v).masks) := back k ▸ G.placed _ (sized ▸ List.mem_map_of_mem k) m u
  have fits {A} (h : A ⊆ Grid.axes.V source) : Fitted (A.map μ) ∧ ∀ v ∈ A.map μ, v.copy = 0 :=
    ⟨G.masks.sub (sized ▸ List.map_subset _ h), List.forall_mem_map.2 fun v m => (congrArg (·.copy) (back (h m))).trans (P.1 v (h m)).1⟩
  have pos {A} (h : A ⊆ Grid.axes.V source) : 0 < Readable.volume A := List.prod_pos (List.forall_mem_map.2 fun v m => P.2 v (h m))
  obtain ⟨along, chunk, rest, drawn⟩ : source.along ⊆ Grid.axes.V source ∧ source.j1 ++ source.j2 ⊆ Grid.axes.V source ∧
      source.slots ++ source.lanes ⊆ Grid.axes.V source ∧ Grid.place.V source ⊆ Grid.axes.V source := by
    simp +contextual [Grid.axes.V, Grid.place.V, List.subset_def, or_imp]
  have switched : AllSwitched (source.along.map μ) := List.forall_mem_map.2 fun v k m u => have := placed v (along k) m u
    ⟨by omega, (fits along).1 _ (List.mem_map_of_mem k) m u, by simp only [Grid.axes.V, Grid.place.V] at N; clear * - N this k; grind⟩
  have free : Unmasked ((source.slots ++ source.lanes).map μ) := List.forall_mem_map.2 fun v k => List.eq_nil_iff_forall_not_mem.2 fun m u => by
    have := (placed v (rest k) m u).2; simp only [Grid.axes.V, Grid.place.V] at N; clear * - N this k; grind
  have parts η : Alive (Grid.sized.V source) η ↔ Alive ((source.j1 ++ source.j2).map μ) η ∧ Alive (source.along.map μ) η := by
    rw [sized]; refine ⟨fun a => ⟨a.sub (List.map_subset _ chunk), a.sub (List.map_subset _ along)⟩, fun a => List.forall_mem_map.2 fun v k m u => ?_⟩
    exact (placed v k m u).2.elim (fun z => a.1 _ (List.mem_map_of_mem z) m u) fun z => a.2 _ (List.mem_map_of_mem z.1) m u
  have J2 : source.table.J2 = Readable.volume source.j2 := Nat.eq_of_mul_eq_mul_right (pos (List.append_subset.1 rest).1)
    (by rw [← volume_append, ← G.sizes.2.2, plain])
  replace drawn : Grid.drawn.V source ⊆ _ := List.Subset.trans (List.diff_subset ..) drawn
  unfold linkOf.V queriesOf.V Grid.parted.V; rw [O.queried]; dsimp only
  wp_step; refine wp_require fun h => ?_
  generalize hq : x.queries[d.stage]! = q at *
  generalize hk : Option.getD (List.getLast? _) 0 = k
  obtain ⟨two, whole⟩ := of_decide_eq_true h
  replace whole := G.sizes.2.1 ▸ Nat.dvd_of_mod_eq_zero whole
  obtain ⟨groups, lower⟩ : q.g ∣ Readable.volume (source.along.drop k) := by
    subst hk; cases z : List.getLast? _ with
    | none => exact whole
    | some k => simpa using Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.mem_filter.1 (List.mem_of_getLast? z)).2)
  have up := List.Subset.trans (List.take_subset k _) along
  simp only [List.splitAt_eq, plain, List.partition_eq_filter_filter, Function.comp_def, ne_eq, not_true, decide_false, List.filter_false, Bool.not_false,
    List.filter_true, if_true, List.append_nil, beq_self_eq_true, Bool.toNat_true, List.drop_one, List.tail_cons, one_mul, List.take_zero, List.drop_zero,
    flat_nil, add_zero, (own _ up).2, (own _ (List.Subset.trans (List.drop_subset k _) along)).2, (own _ rest).2, (own _ drawn).2, lower, Nat.mul_div_cancel_left _ g0]
  wp_use wp_mapM_each (· = (x, i, o, s)) (fun m m' : Mask => m' = ⟨m'.name, groups, { m.switch.get!.2 with step := 0 }, m.switch.get!⟩) rfl ?_
  · rintro m - _ rfl; unfold V.classOnly; split <;> wp_steps; exact wp_pure ⟨rfl, rfl⟩
  rintro switches _ ⟨made, rfl⟩
  wp_step
  generalize hB : List.map _ (live _ ++ [_]) = B
  generalize hJ : ite (source.table.paged.isSome = true) _ _ = J
  refine wp_require fun h => ?_
  obtain ⟨nodup, cards, big⟩ := of_decide_eq_true h; clear h
  obtain ⟨places, J0, n, chunks⟩ := O.places; obtain ⟨count, dA⟩ := O.count; have pages := O.pages
  rw [G.sizes.1, J2] at chunks pages; rw [G.sizes.1, J2, G.sizes.2.1, ceilDiv_whole g0 whole] at places; rw [G.sizes.2.1] at dA count
  rw [ceilDiv_whole g0 whole] at count
  rw [Table.chunks.V, G.sizes.1, J2, chunks, Nat.mul_div_cancel_left _ J0] at hB
  have p12 := volume_append ▸ pos chunk
  have A : Readable.volume source.along = q.g * (Readable.volume (source.along.take k) * groups) := by
    rw [mul_left_comm, ← lower, ← volume_append, List.take_append_drop]
  have G0 : 0 < Readable.volume source.along / q.g := Nat.div_pos (Nat.le_of_dvd (pos along) whole) g0
  have onB : (∀ v ∈ B, v.copy = 0) ∧ AllSwitched B ∧ ∀ η, InRange η → (Alive B η ↔ Alive (source.along.map μ) η) := by
    have low : AllSwitched ((source.along.drop k).map μ) := fun v m => switched v (List.map_subset _ (List.drop_subset ..) m)
    refine ⟨?_, (fun S : AllSwitched B => ⟨S, fun η r => ?_⟩) ?_⟩; rotate_right
    · rw [S.alive r, switched.alive r, ← List.take_append_drop k source.along, ← hB]
      simp only [List.flatMap_map, List.map_append, List.flatMap_append, List.forall_mem_append, List.flatMap_singleton] at made ⊢
      refine and_congr ?_ (by
        clear * - made; generalize List.flatMap _ _ = l at made; induction made with | nil => simp | cons p _ ih => rw [List.forall_mem_cons, List.forall_mem_cons, ih, p]; rfl)
      simp only [List.forall_mem_flatMap, live, List.mem_filter, List.mem_cons, List.mem_map]
      refine ⟨fun a v k m u => a _ ⟨.inr ⟨v, k, rfl⟩, by simp [placed v (up k) m u]⟩ m u, ?_⟩
      rintro a _ ⟨rfl | ⟨v, k, rfl⟩, -⟩; exacts [nofun, a v k]
    · simp only [← hB, List.forall_mem_map, List.forall_mem_append, List.forall_mem_singleton, and_true]
      exact fun v m => (List.mem_cons.1 (List.mem_of_mem_filter m)).elim (· ▸ rfl) ((fits up).2 v)
    simp only [← hB, AllSwitched, List.forall_mem_map, List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨fun v m => (List.mem_cons.1 (List.mem_of_mem_filter m)).elim (· ▸ nofun) fun m => switched v (List.map_subset _ (List.take_subset ..) m), fun m u => ?_⟩
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem u; have e : switches[j] = _ := made.get (made.length_eq ▸ lt) lt; have a := List.get_mem _ ⟨j, made.length_eq ▸ lt⟩
    exact ⟨Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (A ▸ pos along)), e ▸ low.groups a, e ▸ rfl⟩
  obtain ⟨runs, upper, group, cut, v1, v2, v3, v0⟩ : ∃ runs upper group, Readable.bare B = runs ++ upper ++ [group] ∧ Readable.volume runs = n ∧
      sizes upper = sizes (live (source.along.take k)) ∧ group.size = groups ∧ (n = 1 → runs = []) := by
    refine ⟨_, _, _, by rw [← hB, List.map_append, live, ← List.singleton_append, List.filter_append, List.map_append, bare_append, bare_append]; rfl,
      ?_, ?_, by rfl, by rintro rfl; rfl⟩
    · refine (volume_bare.trans ((congrArg List.prod List.map_map).trans rfl)).trans ((volume_live (A := [⟨"chunk", n, false, 0, []⟩]) ?_).trans (mul_one n))
      simpa using Nat.pos_of_mul_pos_left (chunks ▸ p12)
    · conv_rhs => rw [← (own _ up).1, Readable.bare, live, List.filter_map]
      simp only [sizes, Readable.bare, List.map_map]; rfl
  have v4 : Readable.volume upper = Readable.volume (source.along.take k) := (congrArg List.prod v2).trans (volume_live fun v m => P.2 v (up m))
  have v5 : Readable.volume (Readable.bare B) = c.whole.A := Nat.eq_of_mul_eq_mul_left J0 (by
    simp only [cut, places, chunks, A, Nat.mul_div_cancel_left _ g0, volume_append, v1, v3, v4, volume_cons, volume_nil]; ring)
  have paged (y) (e : c.page = some y) : J = (source.j1 ++ source.j2).map μ ∧ Grid.drawn.V source = source.along := by
    rw [e] at pages; simp only [← hJ, Grid.drawn.V, Grid.shared.V, pages.1, Option.isSome_some, if_true, (own _ chunk).2, true_and]
    simp only [Grid.axes.V, Grid.place.V] at N ⊢; clear * - N
    rw [List.Nodup.sdiff_eq_filter (by grind), List.filter_append, List.filter_append, List.filter_eq_nil_iff.2 (by simp +contextual),
      List.filter_eq_self.2 (by grind), List.filter_eq_nil_iff.2 (by simp +contextual)]; simp
  have onJ : Readable.volume (Readable.bare J) = c.whole.J1 ∧ (Fitted J ∧ ∀ v ∈ J, v.copy = 0) ∧ ∀ η, InRange η →
      (Alive J η ∧ Alive B η ↔ Alive (Grid.sized.V source) η) ∧ ind (Alive (Grid.sized.V source) η) = source.table.liveAt (index (Readable.bare J) η) := by
    cases e : c.page with
    | some y =>
      rw [(paged y e).1, (own _ chunk).1]; rw [e] at pages
      exact ⟨volume_append.trans pages.2.1.symm, fits chunk, fun η r => ⟨by rw [parts, onB.2.2 η r], G.paged.1 η r⟩⟩
    | none =>
      have := G.paged.1; rw [e] at pages; simp only [Table.V.liveAt, pages.1, Option.elim, ind_eq_one] at this ⊢
      rw [pages.1, if_neg nofun] at hJ; subst hJ
      exact ⟨mul_one _, by simp [Fitted], fun η r => ⟨iff_of_true ⟨by simp [Alive], (onB.2.2 η r).2 ((parts η).1 (this η r)).2⟩ (this η r), this η r⟩⟩
  clear hB hJ
  generalize ht : Grid.V.mk .. = t at nodup ⊢
  have place : Grid.place.V t = Readable.bare J ++ Readable.bare B := by simp [← ht, Grid.place.V]
  have room := places; rw [← onJ.1, ← v5, ← volume_append, ← place] at room
  have each v (m : v ∈ Grid.place.V t) : 0 < v.size := Nat.pos_of_ne_zero fun z => by
    rw [show Readable.volume _ = 0 from List.prod_eq_zero (z ▸ List.mem_map_of_mem m)] at room; exact (Nat.mul_pos p12 G0).ne room
  obtain ⟨M, look, picks⟩ := picks_at Q O.table (dA ▸ whole)
  simp only [look, Option.get!_some, dA, Table.places.V] at picks ⊢
  generalize hE : (fun i : List ℕ => (_ : F)) = E
  have card := P.1 _ (.head _)
  have val η (r : InRange η) : let N := Readable.volume source.along / q.g; let y := index (Grid.place.V t) η
      c.through t.j1 E ((source.card :: Grid.place.V t ++ Grid.drawn.V source).map η) = if source.table.liveAt (y / N) = 1 ∧
        index (source.j1 ++ source.j2) η = y / N ∧ index source.along η = q.g * (y % N) +
          q.digit (Queries.offset.V q d.table (η source.card / (source.card.size / 2)) (c.pageOf (y / N)) (y % N)) % q.g then 1 else 0 := by
    intro N y
    have half : source.card.size = 2 * (source.card.size / 2) := by rw [cards, ← Q.lies.cards, Layout.cards, Q.lies.sides, two]; omega
    have hc := (r _ (P.2 _ (.head _))).trans_eq half
    replace picks := picks _ ((Nat.div_lt_of_lt_mul (hc.trans_eq (mul_comm ..))).trans_eq two.symm)
    have la := index_lt r (pos along)
    have lN := Nat.mod_lt y G0
    cases e : c.page with
    | none =>
      rw [e] at pages
      have l2 := index_lt r (pos (List.append_subset.1 chunk).2)
      have := picks _ (Nat.div_lt_of_lt_mul ((index_lt r (room ▸ Nat.mul_pos p12 G0)).trans_eq (by rw [room, pages.2.1, pages.2.2, mul_comm]))) _ lN
        (index source.j1 η) _ la _ (pages.2.2 ▸ l2)
      have k : (source.j1 ++ source.along).length = ((source.j1 ++ source.along).map η).length := (List.length_map _).symm
      simp only [Copy.V.through, Copy.V.pageOf, Table.V.liveAt, e, pages.1, pages.2.1, pages.2.2, Option.elim, ← hE, Option.isNone_none, if_true, true_and, add_comm 1,
        Grid.drawn.V, Grid.shared.V, Option.isSome_none, Bool.false_eq_true, if_false, List.diff_nil, List.cons_append, List.map_cons, List.map_append (l₁ := Grid.place.V t),
        List.drop_succ_cons, List.drop_left' (List.length_map _), List.tail_cons, List.head!_cons, flat_map, count] at this ⊢
      rw [Nat.div_add_mod] at this
      rw [Grid.place.V.eq_1 source, List.map_append, k, List.drop_left, flat_map, flat_map', index_append, index_append, ← this, ← sum_split hc fun side _ => M [_ * side + _, _ * (_ * (_ * side + _) + _) + _]]
      simp only [mul_assoc, ← mul_sum, sum_tied l2]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg₂ _ (by congr) (by congr 3; ring)
    | some z =>
      obtain ⟨hJ, dr⟩ := paged z e; rw [e] at pages; obtain ⟨p1, p2, -, p3, p4, seats⟩ := pages
      have wide : c.whole.A = N := Nat.eq_of_mul_eq_mul_left J0 (by rw [places, p2])
      have lB := index_lt r (A := Readable.bare B) (by rw [v5, wide]; exact G0); rw [v5, wide] at lB
      have hy : y = N * index (Readable.bare J) η + index (Readable.bare B) η := by rw [← wide, ← v5, ← index_append, ← place]
      have fl : flat.V B = flat.V (Readable.bare B) := by funext; simp only [flat.V, sizes_bare]
      rw [Copy.V.through, e, Option.elim, seats.sum, hy, (two_digits lB).1, (two_digits lB).2, dr, ← (own _ chunk).1, ← hJ]
      simp only [Copy.V.pageOf, Table.V.liveAt, e, p1, Option.elim, true_and, show t.j1 = Readable.bare J from ht ▸ rfl, place, List.cons_append, List.map_cons,
        List.tail_cons, List.map_append, List.append_assoc, flat_map, ite_and]
      refine if_ctx_congr .rfl (fun live => ?_) fun _ => rfl
      have := picks _ (by rw [p3, p4, mul_one]; exact (seats.page live).1) _ lB (z.1.page z.2 (index (Readable.bare J) η)) _ la 0 (p4 ▸ one_pos)
      simp only [p4, one_mul, mul_one, add_zero, true_and] at this
      rw [← this, ← sum_split hc fun side _ => M [_ * side + _, _ * (_ * side + _) + _]]
      simp only [← hE, e, Option.isNone_some, Bool.false_eq_true, if_false, add_comm 2, List.drop_succ_cons, List.getElem!_cons_zero, List.getElem!_cons_succ, fl]
      rw [List.drop_left' (by simp), ← List.append_assoc, List.drop_left' (by simp [place]), flat_map, flat_map', count, p4, wide]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg₂ _ (by congr) (by congr 2; exacts [by ring, by congr 1; ring])
  have laid : Readable.bare (source.card :: J ++ B ++ (Grid.drawn.V source).map μ) = source.card :: Grid.place.V t ++ Grid.drawn.V source := by
    rw [bare_append, (own _ drawn).1, place, ← bare_append]; exact congrArg (· :: _) (unmask card.2)
  have big v m := (of_decide_eq_true (List.all_eq_true.1 big v m)).symm
  have awake η (r : InRange η) : Opened True (source.card :: J ++ B ++ (Grid.drawn.V source).map μ)
      ((source.card :: Grid.place.V t ++ Grid.drawn.V source).map η) ↔ Alive (Grid.sized.V source) η := by
    rw [← laid, opened_true trivial, alive_append, List.cons_append, ← List.singleton_append, alive_append, alive_append, (onJ.2.2 η r).1]
    exact ⟨(·.1.2), fun a => ⟨⟨Unmasked.alive (by simpa [Unmasked] using card.2), a⟩, a.sub (sized ▸ List.map_subset _ drawn)⟩⟩
  rw [Atom.laid.V]
  wp_step
  refine Gives.wp (makes_numbered (fun id tag named meant nodup pos' => Atom.V.good_iff.2 ⟨⟨nodup, fun v m => ⟨pos' v m, unmasked_bare v m⟩, ?_,
    rfl, le_rfl, (absurd rfl ·), fun _ _ _ => funext fun _ => by simp only [atom_val_eq, Kind.V.val], ?_,
    fun _ => meant.trans (by funext; simp only [Atom.V.core, atom_val_eq, Kind.V.val]), (absurd · named)⟩, by simp⟩) _) ?_
  · rw [Atom.sized.V, masked_bare]
    exact fitted_append.2 ⟨List.forall_mem_cons.2 ⟨by simp [card.2], fitted_append.2 ⟨onJ.2.1.1, fun v k m u => (onB.2.1 v k m u).2.1⟩⟩, (fits drawn).1⟩
  · intro _ _ u w same
    obtain ⟨η, r, rfl⟩ := exists_place nodup u; obtain ⟨ξ, r', rfl⟩ := exists_place nodup w
    simp only [laid] at same ⊢
    rw [List.map_append, List.map_append, List.take_left' (by simp [add_comm]), List.take_left' (by simp [add_comm]), List.map_inj_left] at same
    have u := val η r; have w := val ξ r'
    rw [← same _ (.head _), ← index_congr fun v m => same v (.tail _ m)] at w
    split_ifs with z; · rw [← z, u]; simp
    rw [u, w]; split_ifs with u w <;> simp
    refine z (List.map_congr_left (List.forall_mem_append.2 ⟨same, fun v m => ?_⟩))
    have := index_inj r r' (pos chunk) (u.2.1.trans w.2.1.symm) v; have := index_inj r r' (pos along) (u.2.2.trans w.2.2.symm) v
    replace m := List.diff_subset _ _ m; simp only [Grid.place.V, List.mem_append] at *; tauto
  rintro _ m le ⟨good, id, tag, rfl⟩
  wp_steps
  refine (fun L => ⟨m, le, rfl, ⟨ok.1, ok.2, List.forall_mem_cons.2 ⟨⟨d, t, source, lt, .inl ⟨c, hq ▸ L⟩⟩, ok.3⟩⟩, L⟩) ?_
  have chunked (e : c.page.isSome) : n = 1 ∧ Readable.bare J = source.j1 ++ source.j2 := by
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 e; rw [(paged y e).1, (own _ chunk).1]; rw [e] at pages
    exact ⟨Nat.eq_of_mul_eq_mul_left J0 (by rw [← chunks, mul_one, pages.2.1]), rfl⟩
  refine ⟨⟨⟨E, rfl⟩, ht ▸ rfl⟩, O, ⟨G, ?_⟩, good, good.fine.untagged, ⟨rfl, rfl, rfl⟩, laid.trans (ht ▸ rfl), two, ht ▸ cards, plain, whole,
    ht ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨k, Readable.bare J ++ runs, _, _, hk.symm, by simp only [place, cut, List.append_assoc],
    by rw [volume_append, onJ.1, v1, chunks], v2, v3 ▸ lower.symm, fun e => by simp [v0 (chunked e).1, ← ht]⟩, fun e => ht ▸ (chunked e).2, fun θ η r => ?_⟩; swap
  · simp only [atom_val_eq, Kind.V.val, Kind.V.Whole, masked_bare, show t.card = source.card from ht ▸ rfl]
    simp only [laid, awake η r, val η r]
    exact ind_mul fun dead => if_neg fun ⟨a, b, _⟩ => dead (ind_eq_one.1 ((G.paged.1 η r).trans (b ▸ a)))
  have axes : Grid.axes.V t = Readable.bare (source.card :: J ++ B ++ (source.slots ++ source.lanes).map μ) := by
    rw [bare_append, (own _ rest).1, Grid.axes.V, place, ← bare_append, List.append_assoc, ← ht]; exact congrArg (· :: _) (unmask card.2).symm
  have sized' : Grid.sized.V t = _ := (congrArg₂ masked axes (ht ▸ rfl)).trans masked_bare
  have mem v (k : v ∈ Grid.sized.V t) m (u : m ∈ v.masks) : v ∈ J ∨ v ∈ B := by
    simp only [sized', List.cons_append, List.mem_cons, List.mem_append (t := List.map _ _), List.mem_append (t := B)] at k
    obtain rfl | k | k := k; exacts [by simp [card.2] at u, k, by simp [free v k] at u]
  have like := O.like
  refine ⟨⟨nodup, fun v m => ⟨?_, unmasked_bare v (axes ▸ m)⟩, fun v m => ?_⟩, fun v k m u => (mem v k m u).elim (onJ.2.1.1 v · m u) (onB.2.1 v · m u |>.2.1),
    ht ▸ G.lanes, ht ▸ ⟨onJ.1.symm, v5.symm, by simp [O.whole.1, like.1, plain]⟩, ht ▸ ⟨rfl, O.whole.2.1, O.whole.2.2.1⟩, ht ▸ O.whole.2.2.2,
    ⟨fun η r => ?_, fun y e => ?_⟩, fun v k m u => ?_⟩
  · obtain ⟨w, a, rfl⟩ := List.mem_map.1 (axes ▸ m :)
    exact (List.forall_mem_append (p := fun v : Axis => v.copy = 0)).2 ⟨List.forall_mem_cons.2 ⟨card.1, List.forall_mem_append.2 ⟨onJ.2.1.2, onB.1⟩⟩, (fits rest).2⟩ w a
  · subst ht; rw [Grid.axes.V, List.append_assoc] at m
    exact (List.forall_mem_append (p := fun v : Axis => 0 < v.size)).2 ⟨List.forall_mem_cons.2 ⟨P.2 _ (.head _), each⟩, fun v m => P.2 v (rest m)⟩ v m
  · refine (congrArg ind (propext (.trans ⟨fun a => ?_, fun a v k m u => (mem v k m u).elim (a.1 v · m u) (a.2 v · m u)⟩ (onJ.2.2 η r).1))).trans
      ((onJ.2.2 η r).2.trans (by simp only [← ht, List.append_nil, Table.V.liveAt, like.2.2]))
    exact alive_append.1 (Alive.sub (A := Grid.sized.V t) a (by simp +contextual [sized', List.subset_def, or_imp]))
  · subst ht; replace e : source.table.paged = some y := like.2.2.symm.trans e
    rw [List.append_nil, (chunked (by cases z : c.page; exacts [by simp [z, e] at pages, rfl])).2]; exact ⟨(G.paged.2 y e).1, like.1.trans plain⟩
  replace k := mem v k m u
  refine ⟨(big v (by simp only [List.mem_append, List.mem_cons]; tauto)).resolve_right (List.ne_nil_of_mem u), ?_⟩
  subst ht; exact k.imp (List.mem_append_left _ <| mem_bare ·) fun k => ⟨mem_bare k, (onB.2.1 v k m u).2.2⟩
end Readable.Direct
