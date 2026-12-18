-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A deferred term has the value of the term. -/
import Direct.CutDefer
import Direct.QueriesCloseMath
noncomputable section
namespace Readable.Direct
open List TermOf Defer
variable [Setting] {x : TermV}
theorem own_paged {c : Copy.V} {q s d} (own : c.Own q s d) : c.page.isSome = s.paged.isSome := by
  have := own.pages; cases e : c.page <;> rw [e] at this <;> rw [this.1] <;> rfl
/-- A term on the offsets of a copy, by side, chunk and group. -/
theorem own_term {c : Copy.V} {q s d} (own : c.Own q s d) (ok : q.Ok) {y : QueryTerm.V} {side ch group : List ℕ → ℕ}
    (paged : y.paged = if s.paged.isSome then some (c, ch) else none) (apart : y.apart = none) (offset : y.offset = fun i => Queries.offset.V q
      { d.table with first := if s.paged.isSome then 0 else d.table.first } (side i) (if s.paged.isSome then 0 else ch i) (group i))
    (h : ∀ i, InBox i y.shape → side i < q.sides ∧ ch i < s.J1 * s.J2 ∧ group i < s.A / q.g ∧ y.row i < y.table.shape.head!) :
    y.Fits q ∧ y.val q = overAll y.shape fun i => ind (s.liveAt (ch i) = 1) *
      (y.weight i * y.table [y.row i, q.digit (Queries.offset.V q d.table (side i) (c.pageOf (ch i)) (group i)) % q.g]) := by
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide); have m : d.table.slab ∈ q.layout.tables := mem_map_of_mem own.table
  have room i (hi : InBox i y.shape) n (hn : n < d.table.toTable.J1 * d.table.toTable.J2) : Queries.offset.V q d.table (side i) n (group i) < q.n := by
    have := Layout.group_lt ok.lies.ok ok.g m (Nat.div_lt_of_lt_mul (hn.trans_eq (mul_comm ..))) (Nat.mod_lt n (Nat.pos_of_mul_pos_left
      (Nat.zero_lt_of_lt hn))) ((lt_ceilDiv g0).2 (((Nat.mul_lt_mul_left g0).2 (h i hi).2.2.1).trans_le (own.count.2 ▸ Nat.mul_div_le ..)))
    erw [Nat.div_add_mod] at this
    exact (mul_comm q.sides _ ▸ KL.Lot.pair_lt this (h i hi).1).trans_le ok.room
  have pages := own.pages
  cases e : c.page <;> simp only [e, Option.elim] at pages <;> simp only [pages.1, Option.isSome, Bool.false_eq_true, if_false, if_true] at paged offset
  · refine ⟨⟨by simp [paged], fun i hi => ⟨offset ▸ room i hi _ (by rw [pages.2.1, pages.2.2]; exact (h i hi).2.1), (h i hi).2.2.2⟩⟩, ?_⟩
    simp [QueryTerm.V.val, QueryTerm.V.unpaged, Copy.V.pageOf, Table.V.liveAt, *]
  have small i : y.offset i = q.sides * group i + side i := by simp [offset, Queries.offset.V]
  have both i n : Queries.offset.V q d.table 0 n 0 + y.offset i = Queries.offset.V q d.table (side i) n (group i) := by
    simp only [small, Queries.offset.V]; ring
  obtain ⟨-, -, -, a, -, b, -⟩ := ok.lies.ok.each _ m
  refine ⟨⟨?_, fun i hi => ⟨(Nat.le_add_left ..).trans_lt (both i 0 ▸ room i hi 0 (Nat.mul_pos a b)), (h i hi).2.2.2⟩⟩, ?_⟩
  · rw [paged]; rintro _ ⟨⟩
    exact ⟨apart, by rw [e]; rfl, s, d, own, fun i hi => ⟨by have := h i hi; rw [small]; nlinarith, pages.2.1 ▸ (h i hi).2.1⟩⟩
  simp only [QueryTerm.V.val, QueryTerm.V.unpaged, paged, Option.elim, e, Option.get!_some, overAll_cons, Deferred.over_sum, own.queried, head!_cons,
    tail_cons, both, apart, mul_one, mul_assoc, pages.2.2.2.2.2.sum, Copy.V.pageOf, Table.V.liveAt, pages.1, ind, ite_mul, one_mul, zero_mul]
theorem makes_throughLink {qs : Array Queries.V} {n a c d t source card vs} (L : Links qs[d.stage]! a c d t source) (ok : qs[d.stage]!.Ok)
    (h : x.Good) (size : sizes (card :: vs) = sizes a.axes) (u : Unmasked (card :: vs)) : Makes (throughLink.V qs n a card vs x) fun y =>
      y.stage = d.stage ∧ y.Fits qs[d.stage]! ∧ ∀ θ, y.val qs[d.stage]! = val θ [] ⟨x.coef, (a, card :: vs) :: x.factors⟩ 0 := by
  obtain ⟨⟨e, kind⟩, -⟩ := L.kind
  obtain ⟨σ, names, same⟩ := exists_names L.good.fine.nodup size
  have p : ∀ v ∈ card :: vs, 0 < v.size := names ▸ forall_mem_map.2 fun v m => same v ▸ (L.good.fine.axes v m).1
  have sz A : sizes (A.map σ) = sizes A := by simp [sizes, same]
  have vol A := volume_of_sizes (sz A)
  have link θ ξ (r : InRange ξ) := L.val θ (ξ ∘ σ) fun v p => same v ▸ r _ (same v ▸ p)
  simp only [← map_map, ← names, ← (index_map σ fun v _ => same v).1] at link
  rw [L.axes, cons_append, map_cons, cons.injEq] at names
  obtain ⟨k, R, U, group, hk, hP, hR, hU, hG, hr⟩ := L.cut
  have along := (take_append_drop k source.along).symm
  have parted : Grid.parted.V source qs[d.stage]!.g = (source.along.take k, source.along.drop k) := hk ▸ splitAt_eq ..
  clear hk; generalize source.along.take k = up, source.along.drop k = low at along parted hU hG
  have F := L.fair.1; have two : qs[d.stage]!.toFolded.sides = 2 := L.sides
  have chunks : source.table.J1 * source.table.J2 = volume (source.j1.map σ ++ source.j2.map σ) := by
    have := F.sizes.2.2; rw [volume_append, L.slots] at this
    rw [volume_append, vol, vol, F.sizes.1, Nat.eq_of_mul_eq_mul_right (volume_pos fun v m => F.axes.2.2 v (by simp [Grid.axes.V, m])) this]
  generalize hw : value.V (under.V ⟨1, []⟩ (among (Grid.sized.V source) source.along)) (source.along.map (·, 0)) true = w
  have switch : ∀ n < volume (source.j1.map σ ++ source.j2.map σ), source.table.liveAt n = 1 → w = 1 := fun n lt live => by
    have once := F.axes.1; simp only [Grid.axes.V, Grid.place.V] at once
    obtain ⟨η, r, zero, rfl⟩ := exists_index (A := source.j1 ++ source.j2) (by once_by once) .zero (by rwa [← map_append, vol] at lt)
    have s : among (Grid.sized.V source) source.along ⊆ _ := filter_subset_self _
    have b : Readable.bare (among (Grid.sized.V source) source.along) ⊆ source.along := forall_mem_map.2 fun v m => of_decide_eq_true (mem_filter.1 m).2
    have g := under_good (t := ⟨1, []⟩) (goods_iff.2 nofun) (F.masks.sub s) fun v m => F.axes.2.2 { v with masks := [] } (by
      simp [Grid.axes.V, Grid.place.V, b (mem_bare m)])
    rw [← hw, value_eq (θ := 0) (η := 0) g (under_shown nofun) _ _ (forall_mem_map.2 fun v _ m => (g.pos v m).1), under_val (by simpa [Function.comp_def] using b),
      ind_pos ((alive_congr fun v m => ?_).1 ((ind_eq_one.1 ((F.paged.1 η r).trans live)).sub s))]
    · simp [val_eq, vars.V, variablesOf.V, sumOn, prodVal]
    rw [zero v fun k => (nodup_append.1 (by once_by once)).2.2 v k v (b m) rfl, assign]
    erw [lookup_graph]; split <;> rfl
  obtain ⟨R₀, perm, free, tie⟩ : ∃ R₀, (Grid.place.V t ++ Grid.drawn.V source).Perm (R₀ ++ (source.j1 ++ source.j2) ++ (U ++ [group]) ++ (up ++ low)) ∧
      (vs.Nodup → (R.map σ).diff (source.j1.map σ ++ source.j2.map σ) = R₀.map σ) ∧ let num n := if source.table.paged.isSome then 0 else n
      (∀ n < volume (source.j1.map σ ++ source.j2.map σ), num n < volume (R₀.map σ)) ∧ ∀ ξ, index (source.j1.map σ ++ source.j2.map σ) ξ =
        index (R.map σ) ξ ↔ index (R₀.map σ) ξ = num (index (source.j1.map σ ++ source.j2.map σ) ξ) := by
    rw [names.2, hP, Grid.drawn.V, Grid.shared.V, Grid.place.V, along]
    cases z : source.table.paged.isSome
    · refine ⟨R, perm_iff_count.2 fun v => by simp only [count_append, count_diff, Bool.false_eq_true, if_false, count_nil]; omega, fun nd => ?_, fun _ lt => by simpa [vol, hR] using lt, fun _ => eq_comm⟩
      simp only [Bool.false_eq_true, if_false, diff_nil, map_append] at nd
      rw [(show (R.map σ).Nodup by once_by nd).sdiff_eq_filter, filter_eq_self]
      exact fun v m => decide_eq_true fun k => (nodup_append.1 (by once_by nd)).2.2 v m v k rfl
    rw [← own_paged L.own] at z; rw [hr z, L.paged z, map_append]
    exact ⟨[], perm_iff_count.2 fun v => by simp only [count_append, count_diff, if_true, count_nil]; omega,
      fun _ => perm_nil.1 (perm_iff_count.2 fun v => by simp [count_diff, -diff_append]), by simp⟩
  have named A (s : A ⊆ R₀ ++ (source.j1 ++ source.j2) ++ (U ++ [group]) ++ (up ++ low)) : A.filterMap (lookup · (a.axes.tail.zip vs)) = A.map σ := by
    rw [L.axes, names.2]; exact named_eq (Subset.trans s perm.symm.subset)
  have term := @own_term _ _ _ _ _ L.own ok
  unfold throughLink.V
  simp only [kind, L.own.queried, hw, parted, L.slots, two, bne_self_eq_false, Bool.false_eq_true, if_false, Bool.toNat_false, drop_zero, append_nil,
    Bool.false_and, pure_bind, partition_eq_filter_filter, decide_eq_true_eq, named _ (fun _ m => perm.subset (mem_append_left _ m)),
    named source.j1 (by amongst), named source.j2 (by amongst), named low (by amongst), named source.along (along ▸ by amongst),
    named (live up) (Subset.trans filter_sublist.subset (by amongst))]
  replace perm := (perm.map σ).cons card
  simp only [Function.comp, ← names.1] at link; rw [← same t.card, ← names.1] at link; have cs := L.cards; have A := F.sizes.2.1; rw [← same, ← names.1] at cs
  rw [← names.2] at perm; rw [along] at link A ⊢; clear along parted kind named names hw size hr
  have split : (Grid.place.V t).map σ = R.map σ ++ (U ++ [group]).map σ := by rw [hP, append_assoc, map_append]
  generalize qs[d.stage]! = q at *
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  rw [← vol low] at hG; rw [← vol (up ++ low)] at link A
  have hlow : volume (low.map σ) = q.g * (volume (low.map σ) / q.g) := by rw [← hG, Nat.mul_div_cancel_left _ g0]
  have cut : sizes ((U ++ [group]).map σ) = sizes ((live up).map σ) ++ [volume (low.map σ) / q.g] := by
    rw [sz, sz, ← hU, ← hG, Nat.mul_div_cancel_left _ g0]; exact map_append
  rw [splitAt_eq, show (Grid.place.V t).length - ((live up).map σ).length - 1 = (R.map σ).length by
    have := congrArg length hU; simp only [hP, sizes, length_map, length_append, length_singleton] at this ⊢; omega, split, take_left, drop_left]
  rw [map_append, map_append, map_append, map_append (l₁ := up), map_append (l₁ := source.j1)] at perm
  simp only [split, map_append (l₁ := up), map_append (l₁ := source.j1)] at link A ⊢
  have u' : Unmasked _ := fun v m => u v (perm.symm.subset m); have p' := fun v m => p v (perm.symm.subset m)
  have alive ξ (r : InRange ξ) : index ((live up).map σ) ξ = index (up.map σ) ξ ∧ volume ((live up).map σ) = volume (up.map σ) :=
    index_live r σ _ fun v m e => by have := p' (σ v) (by simp [mem_map_of_mem m, -mem_map]); rw [same] at this ⊢; simp at e; omega
  have sub : (live up).map σ ⊆ up.map σ := (filter_sublist.map σ).subset
  generalize source.j1.map σ ++ source.j2.map σ = chunk, low.map σ = low', (live up).map σ = upper, up.map σ = up', (U ++ [group]).map σ = inChunk,
    R.map σ = all, R₀.map σ = runs at *
  refine makes_evaluable.bind fun _ shown => (makes_known (A := []) nofun).bind fun _ _ => ?_
  refine (makes_further (fs := x.factors) fun g m => mem_grouped (mem_filter.1 m).1).bind fun ⟨more, far⟩ ⟨m1, m2⟩ => .bind .require ?_
  rintro _ ⟨nd, -, -, -, -, parts⟩
  rw [free (nodup_cons.1 nd).2] at parts ⊢; rw [perm.nodup_iff] at nd
  simp only [← cons_append] at nd p' u' perm
  have cards : card.size = 2 * (card.size / 2) := by have := ok.lies.cards; simp only [Layout.cards, ok.lies.sides, two] at *; omega
  have reads fs : readBy.V [card] fs ↔ card ∈ variablesOf.V fs := by
    have := p card (.head _); simp [readBy.V, meets, live, show 1 < card.size by omega]
  have G : volume (up' ++ low') = q.g * volume inChunk := by
    have : volume inChunk = volume upper * (volume low' / q.g) := by simpa [volume, sizes] using congrArg List.prod cut
    rw [volume_append, this, (alive 0 .zero).2, mul_left_comm, ← hlow]
  have goods {fs} (s : fs ⊆ x.factors) : Goods fs := h.sub (by simp) s
  have show' {fs} (s : fs ⊆ x.factors) : AllShown fs := fun f m => shown f (s m)
  have flat {gs : List (List FactorV)} (s : ∀ g ∈ gs, g ⊆ x.factors) : gs.flatten ⊆ x.factors := fun f m => let ⟨g, a, b⟩ := mem_flatten.1 m; s g a b
  generalize hk : card :: runs ++ chunk ++ inChunk ++ (up' ++ low') = kept at parts ⊢
  have n0 := flat fun g (m : g ∈ (grouped.V x.factors kept).filter (readBy.V low')) => mem_grouped (mem_filter.1 m).1
  generalize flatten (filter (readBy.V low') _) = near at parts n0 ⊢
  generalize hb : (_ && readBy.V [card] near) = b at parts ⊢
  generalize hz : (if b = true then (_, _) else ([], far)) = z at parts ⊢
  generalize ho : (if source.table.paged.isSome = true then sortBy _ _ else chunk ++ upper) = order
  replace ho : order ⊆ chunk ++ upper := by subst ho; split; exacts [fun _ => mem_sortBy.1, fun _ => id]
  replace hz : z.1 ⊆ far ∧ z.2 ⊆ far ∧ (b → ∀ g ∈ z.2, card ∉ variablesOf.V g) := by subst hz; cases b <;> simp +contextual [← reads]
  have n1 := append_subset.2 ⟨append_subset.2 ⟨n0, m1⟩, flat fun g m => m2 g (hz.1 m)⟩
  have n2 p := flat fun g (m : g ∈ z.2.filter p) => m2 g (hz.2.1 (mem_filter.1 m).1)
  have le : card :: chunk ++ upper ++ inChunk ⊆ kept := fun v => by have := @sub v; simp only [← hk, mem_append, mem_cons]; tauto
  refine (makes_joined (goods n1) (show' n1) (hk ▸ u') (hk ▸ p') (by once_by nd) (append_subset.2 ⟨append_subset.2 ⟨Subset.trans (take_subset ..) (by simp [← hk]),
    Subset.trans ho (Subset.trans (by amongst) le)⟩, hk ▸ by amongst⟩)).bind fun ⟨T, rows⟩ ⟨e, hT⟩ =>
    (makes_joined (goods (n2 _)) (show' (n2 _)) (hk ▸ u') (hk ▸ p') (by once_by nd) (hk ▸ by amongst)).bind fun R hR =>
    (makes_productOn (goods (n2 _)) (show' (n2 _)) (hk ▸ u') le).bind fun y ⟨_, rest⟩ => .pure ?_
  rw [filter_append, filter_eq_self.2 fun v m => by
    cases b; · cases m
    obtain ⟨f, i, j⟩ := mem_variablesOf.1 ((reads _).1 (Bool.and_eq_true_iff.1 hb).2)
    exact mem_singleton.1 m ▸ (reads _).2 (mem_variablesOf.2 ⟨f, by simp [i], j⟩)] at e
  have main θ := through (rows := if b then { card with size := 2 } :: rows.tail else rows) (T := T) (b := b) (k := x.coef) (w := w)
    (fun s n => Queries.offset.V q d.table s (c.pageOf n)) q.digit _ (source.table.liveAt · = 1) nd p' cards (fun n lt => ⟨tie.1 n lt, switch n lt⟩)
    ⟨sub, (alive 0 .zero).2, fun ξ r => (alive ξ r).1⟩ cut hlow (by cases b <;> rfl)
    ⟨by cases e; cases b <;> exact Subset.trans (filter_subset_self _) ho, fun ξ r => .trans (by cases e; cases b <;> rfl) (hT θ ξ r)⟩
    ⟨hR.1 ▸ filter_subset_self _, hR.2 θ⟩ (S := val θ kept ⟨1, flatten (z.2.filter _)⟩) (rest := (value.V ⟨if b then 1 else x.coef, y.factors⟩ · false))
    ⟨fun on => reads_val.mono fun v m => by
      rintro rfl; obtain ⟨f, i, j⟩ := mem_variablesOf.1 m.1; obtain ⟨g, k, i⟩ := mem_flatten.1 i
      exact hz.2.2 on g (mem_filter.1 k).1 (mem_variablesOf.2 ⟨f, i, j⟩),
    fun ξ r => (rest _ (by split; exacts [by simp, h.coef]) θ ξ r).trans (congrArg (· * _) (by cases b <;> simp))⟩
  refine ⟨rfl, (term (by rw [← L.own.queried]) rfl rfl fun i hi => ?_).imp_right fun e θ => e.trans ((main θ).2.trans ?_)⟩
  · rw [chunks, A, G, Nat.mul_div_cancel_left _ g0, show q.sides = 2 from two]; exact (main 0).1 i hi
  symm
  rw [hk] at nd perm ⊢
  rw [val_eq_sumOn .zero (A := kept ++ (variablesOf.V x.factors).removeAll kept) (Nodup.filter _ (nodup_append.2
    ⟨nd, nodup_variablesOf.filter _, fun v m w k e => by simp [removeAll, ← e, m] at k⟩)) fun v _ => by
      simp only [vars.V, mem_variablesOf, mem_append, removeAll, mem_filter, exists_mem_cons_iff, perm.mem_iff]; simp [or_and_left, em], sumOn_append]
  refine sumOn_congr .zero fun ξ r _ => ?_
  have := splits_val (θ := θ) (goods (Subset.refl _)) (forall_mem_cons.2 ⟨goods n1, forall_mem_cons.2 ⟨goods (n2 _), forall_mem_singleton.2 (goods (n2 _))⟩⟩)
    parts (Subset.refl _) r
  simp only [val_eq (t := ⟨1, x.factors⟩), Rat.cast_one, one_mul, map, prod_cons, prod_nil, vars.V] at this
  simp only [prodVal, factorVal, ← mul_assoc]
  rw [sumOn_mul fun η ζ e => by rw [map_congr_left fun v m => e v (by simp [removeAll, perm.subset m])], this, link θ ξ r]
  have lt := index_lt r (A := inChunk) (volume_pos fun v m => p' v (by simp [m]))
  simp only [G, Nat.mul_div_cancel_left _ g0, index_append (A := all), Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, Nat.mul_add_mod,
    Nat.mod_eq_of_lt lt, add_zero, ← tie.2]
  by_cases e : index chunk ξ = index all ξ <;> simp [e, ind, ite_and]
  split_ifs <;> ring
/-- **A deferred term is worth what the term is.** -/
theorem makes_deferTerm {d : QueryState.V} {i o} (h : x.Good) (ok : d.Ok) : Makes (deferTerm.V x d i o) fun p => ∃ y,
    p = ((((), QueryState.V.push { d with terms := d.terms + 1 } y), i), o) ∧ y.stage < d.queries.size ∧ y.Fits d.queries[y.stage]! ∧
    ∀ θ, y.val d.queries[y.stage]! = x.val θ [] 0 := by
  unfold deferTerm.V
  generalize e : x.factors.partition _ = z; obtain ⟨more, fs⟩ := z
  simp only [partition_eq_filter_filter, Prod.mk.injEq] at e ⊢
  have need {α P Q} {f : Unit → StateT _ (StateT _ (StateT _ V)) α} (h : P → Makes (f () d i o) Q) :
      Makes ((StateT.lift (StateT.lift (StateT.lift (V.require P))) >>= f) d i o) Q := Makes.bind (f := fun u => f u d i o) .require fun _ => h
  refine need fun k => ?_
  have all : (more ++ fs).Perm x.factors := e.1 ▸ e.2 ▸ filter_append_perm ..
  have fixed f (m : f ∈ more) : f.1.kind = .known (fixedEntry f.1.id f.1.axes) := by
    obtain ⟨m, k⟩ := mem_filter.1 (e.1 ▸ m); obtain ⟨-, n, k⟩ := of_decide_eq_true k; have := (h.atoms f m).fine.untagged n
    cases e : f.1.kind <;> simp only [e, Bool.false_eq_true] at k this; rw [this.2.2.2]
  have g : TermOf.Good ⟨x.coef, fs⟩ := h.sub h.coef fun _ m => all.subset (mem_append_right _ m)
  have each f (m : f ∈ more) : f.2 ⊆ variablesOf.V fs ∧ ∀ θ η, InRange η → prodVal θ fs η ≠ 0 → f.1.val θ (f.2.map η) = 1 := by
    obtain ⟨⟨y, v⟩, a, b⟩ := any_eq_true.1 (all_eq_true.1 k f m); obtain ⟨gate, id, vs, none⟩ := of_decide_eq_true b
    obtain ⟨e, i, z, j, l, w⟩ := mem_masksOf.1 a
    rw [vs]; simp only [bare_val (a := f.1) (unmasked_masked (by simp [none])), fixed f m, Kind.V.val, fixedEntry, id, Nat.add_sub_cancel_left, Nat.unpair_pair]
    simp only [show ∀ n, ¬2 ^ 63 + n < 2 ^ 60 by omega, show ∀ n, ¬2 ^ 63 + n < 2 ^ 63 by omega, if_false]
    obtain ⟨big, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩ := w
    · exact ⟨by simpa using mem_variablesOf.2 ⟨e, i, (of_mem_zip j).1⟩, fun θ η r n => by_contra fun off => n (g.goods.dead i j l (.inl big) off)⟩
    exact ⟨nil_subset _, fun θ η r n => by_contra fun off => n ((gates_dead g.goods gate).2 θ η r off)⟩
  have same θ : x.val θ [] 0 = val θ [] ⟨x.coef, fs⟩ 0 := by
    rw [val_eq_sumOn (A := variablesOf.V fs) .zero (nodup_variablesOf.filter _) fun v _ => ?_, val_eq]
    · refine (sumOn_congr .zero fun η r _ => congrArg _ ?_).trans (congrArg (sumOn · _ 0) removeAll_nil.symm)
      rw [prodVal_eq, ← (all.map _).prod_eq, map_append, prod_append, ← prodVal_eq (fs := fs)]
      by_cases z : prodVal θ fs η = 0; exacts [by simp [z], by rw [prod_eq_one (forall_mem_map.2 fun f m => (each f m).2 θ η r z), one_mul]]
    simp only [vars.V, mem_variablesOf (fs := x.factors), ← all.mem_iff, mem_append, or_and_right, exists_or, ← mem_variablesOf (fs := fs), not_mem_nil, not_false_eq_true, and_true]
    exact (or_iff_right_of_imp fun ⟨f, m, j⟩ => (each f m).1 j).symm
  simp only [same]; clear * - g ok
  have perm := filter_append_perm (·.1.hasLink) fs
  generalize fs.filter (·.1.hasLink) = l at perm
  obtain _ | ⟨⟨a, _ | ⟨card, vs⟩⟩, _ | _⟩ := l <;> try exact .fail
  change Makes (((d.links.find? (· == a)).elim _ _ : StateT _ (StateT _ (StateT _ V)) _) { d with terms := d.terms + 1 } i o) _
  cases e : d.links.find? (· == a) with | none => exact .fail | some b => ?_
  obtain ⟨c, t, source, lt, L⟩ := ok.links b (mem_of_find?_eq_some e)
  have m := perm.subset mem_cons_self
  have alike θ := (L.elim (·.choose_spec.good) (·.good)).alike (θ := θ) (g.atoms _ m) (find?_some e :)
  refine (L.elim (makes_throughLink ·.choose_spec) makes_throughCut (ok.queries _ (by rw [getElem!_pos d.queries _ lt]; exact Array.getElem_mem _)) (g.sub g.coef filter_sublist.subset)
    ((alike 0).1 ▸ (g.vars _ m).1) (g.vars _ m).2).bind fun y ⟨s, fits, v⟩ => .pure ⟨y, rfl, s ▸ lt, s ▸ fits, fun θ => ?_⟩
  rw [s, v θ]
  exact congrFun (val_same (fun v => by simp only [mem_variablesOf, ← perm.mem_iff]; simp [-mem_filter]; rfl) (funext fun η => by
    rw [prodVal_eq, prodVal_eq, ← (perm.map _).prod_eq, map_cons, (alike θ).2]; rfl)) 0
theorem wp_deferTerm [Judge] {d : QueryState.V} {i o s} (h : x.Good) (ok : d.Ok) (fine : s.Fine) : wp (deferTerm.V x) (d, i, o, s) fun _ p =>
    ∃ d' s' δ, p = (d', i, o, s') ∧ d'.Ok ∧ d'.queries = d.queries ∧ d'.links = d.links ∧ Gains s s' (fun _ => δ) ∧
      ∀ θ, δ + d'.waiting = d.waiting + x.val θ [] 0 := fun goal k a => by
  have := makes_deferTerm (i := i) (o := o) h ok _ s (fun p s => k p.1.1.1 (p.1.1.2, p.1.2, p.2, s)) rfl
  change Judge.holds goal (deferTerm.V x d i o _ s); generalize deferTerm.V x d i o _ s = tree at this
  induction this with
  | fail => exact Judge.fail
  | any _ ih => exact Judge.any ih
  | given _ ih => exact Judge.given ih
  | leaf p =>
    obtain ⟨_, n, le, ⟨y, rfl, lt, fits, v⟩, rfl⟩ := p
    have := QueryState.V.Ok.push (x := { d with terms := d.terms + 1 }) ⟨ok.1, ok.2, ok.3⟩ lt fits
    exact a _ _ ⟨_, _, 0, rfl, this.1, rfl, rfl, fine.more le, fun θ => (zero_add _).trans (v θ ▸ this.2)⟩
end Readable.Direct
