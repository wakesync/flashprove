-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The link of a copy whose places were picked by offsets β of another table. After Dyadic/CopiesLink. -/
import Dyadic.CopiesLink
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Dy
open Finset KL QueryState.V
variable [Setting] {A B : Axes} {y z : List ℕ}

variable [Judge] {x : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {stage : ℕ} {c : Copy.V} {source : Grid.V}
omit [Judge] in
theorem relink {a : Atom.V} {n t u e} (G : a.Good) (k : a.kind = .link n c t u e) {c'} (page : c'.page = c.page) :
    Atom.V.Good { a with kind := .link n c' t u e } := by
  obtain ⟨F, p⟩ := Atom.V.good_iff.1 G
  have v θ : ({ a with kind := .link n c' t u e } : Atom.V).val θ = a.val θ := funext fun _ => by simp only [atom_val_eq, k, Kind.V.val]
  refine Atom.V.good_iff.2 ⟨{ F with parts := by simpa only [v] using F.parts, reads := by simpa only [v] using F.reads
                                     kind := by simpa only [k, page] using F.kind, tagged := fun h => (F.tagged h).trans ?_
                                     untagged := by simpa only [k] using F.untagged }, p⟩
  unfold Atom.V.core; simp only [k, v]
/-- The offsets of d under q' are β. -/
structure Offsets (q q' : Queries.V) (u : Table.V) (d : Queried.V) (β : ℕ → ℕ → ℕ → ℕ) : Prop where
  (same : q'.g = q.g ∧ q'.sides = q.sides) (sizes : d.table.toTable.J1 = u.J1 ∧ d.table.toTable.J2 = u.J2 ∧ u.A ≤ d.table.toTable.A)
  reach : ∀ chunk < u.J1 * u.J2, ∀ i, q.g * i < u.A → d.table.slab.group q.g chunk i < q'.toFolded.numbers / q.g
  digit : ∀ side < 2, ∀ chunk i, q.g * i < u.A → q'.digit (Queries.offset.V q' d.table side chunk i) = β side chunk i
theorem wp_linkBy {tables β} (Q : x.queries[stage]!.Ok) (of : c.Of tables x.queries[stage]!.g stage) (its : c.source = some source.table) (G : source.Good)
    (drawn : let q := x.queries[stage]!; let t := source.table; let G := ceilDiv t.A q.g; q.g ∣ t.A → ∃ M ∈ q.picks.lookup t.id,
      ∀ side < q.sides, ∀ j1 < t.J1, ∀ j2 < t.J2, ∀ i < G, ∀ p, M [t.J1 * t.J2 * G * side + (G * (t.J2 * j1 + j2) + i), p] =
        if p = t.J2 * (t.A * (t.J1 * side + j1) + (q.g * i + β side (t.J2 * j1 + j2) i % q.g)) + j2 then 1 else 0) :
    wp (linkOf.V source c) (x, i, o, s) fun y r => ∃ n E, s.count ≤ n ∧ r = ({ x with links := y.2.toP :: x.links }, i, o, { s with count := n }) ∧
      y.1.table = c.whole ∧ y.2.kind = .link (1 + (Grid.place.V y.1).length) c y.1 source E ∧ x.queries[stage]!.g ∣ source.table.A ∧
      ∀ q' c' d', c'.queried = [d'] → c'.whole = c.whole → c'.page = c.page → Offsets x.queries[stage]! q' source.table d' β →
        Links q' { y.2 with kind := .link (1 + (Grid.place.V y.1).length) c' y.1 source E } d' y.1 source := by
  have g0 := Nat.pos_of_dvd_of_pos Q.g (by decide)
  have sized : Grid.sized.V source = Grid.axes.V source := List.ext_getElem (by simp [Grid.sized.V, masked]) fun n _ k => by
    have : source.masks[n]?.getD [] = [] := by cases e : source.masks[n]?; exacts [rfl, G.masks _ (List.mem_of_getElem? e)]
    simp only [Grid.sized.V, masked, List.getElem_mapIdx, this]; exact unmask (G.axes.2.1 _ (List.getElem_mem _)).2
  have own {A l : Axes} (h : A ⊆ l) : A.filterMap (List.lookup · (l.zip l)) = A := by
    rw [List.filterMap_congr (g := some) fun v m => ?_, List.filterMap_some]
    replace m := h m; clear h
    induction l with
    | nil => cases m
    | cons w l ih => by_cases e : v = w <;> simp_all [List.lookup_cons, beq_false_of_ne]
  have along : source.along ⊆ Grid.axes.V source := by simp +contextual [Grid.axes.V, Grid.place.V, List.subset_def]
  unfold linkOf.V queriesOf.V Grid.parted.V; dsimp only
  refine wp_listCases (fun _ => by wp_step) fun d _ e => wp_listCases (fun z => ?_) fun _ _ _ => by wp_step
  subst z
  obtain ⟨-, rfl, count, -⟩ := Of.mem of (d := d) (by simp [e])
  have places := of.places
  wp_step; refine wp_require fun h => ?_
  generalize hq : x.queries[d.stage]! = q at *
  generalize hk : Option.getD (List.getLast? _) 0 = k
  obtain ⟨two, whole⟩ := of_decide_eq_true h
  simp only [sized, List.splitAt_eq, own (List.Subset.trans (List.take_subset k _) along), own (List.Subset.trans (List.drop_subset k _) along), G.plain.1, Grid.shared.V,
    Grid.drawn.V, of.runs.1, Option.isNone_none, if_true,
    List.flatMap_eq_nil_iff.2 fun v m => (G.axes.2.1 v (along (List.drop_subset k _ m))).2, List.mapM_nil, List.partition_eq_filter_filter, Function.comp_def]
  have pos {A} (h : A ⊆ Grid.axes.V source) : 0 < Readable.volume A := List.prod_pos (List.forall_mem_map.2 fun v m => G.axes.2.2 v (h m))
  generalize hr : Axis.mk (toString "run" ++ _) _ _ _ _ = run
  generalize toString "abreast" ++ _ = name
  obtain ⟨lead, slots, e₁, e₂, e₃, e₄, bare', l₁, l₂, l₃, J2⟩ : ∃ lead slots, let n := source.table.slots; let m := Readable.volume source.slots
      [⟨name, n, false, 0, []⟩, run].drop (n == m).toNat = lead ++ [run] ∧ source.slots.filter (fun _ => decide ¬n = m) = source.apart ∧
      source.slots.filter (fun _ => !decide ¬n = m) = slots ∧ (if n = m then (0, 1) else (1, n)) = (lead.length, source.abreast) ∧ Bare lead ∧
      source.lead = lead.length ∧ Readable.volume lead = source.abreast ∧ source.apart ++ slots = source.slots ∧
      source.abreast * source.table.J2 = Readable.volume (source.j2 ++ source.apart) := by
    have := G.sizes.2.2; unfold Grid.V.apart Grid.V.abreast Grid.V.lead
    by_cases z : source.table.slots = Readable.volume source.slots
    · rw [z, volume_append] at this
      exact ⟨[], source.slots, by simp [z, Bare, Nat.eq_of_mul_eq_mul_right (pos (by simp +contextual [Grid.axes.V, List.subset_def])) this]⟩
    · exact ⟨[⟨name, source.table.slots, false, 0, []⟩], [], by simp [z, Bare, beq_false_of_ne z, ← this, mul_comm, -volume_append]⟩
  have far : Grid.place.V source ++ source.apart ⊆ Grid.axes.V source := by simp +contextual [Grid.axes.V, List.subset_def, ← l₃, or_imp]
  simp only [ne_eq, e₁, e₂, e₃, e₄, Option.isSome_none, Bool.false_eq_true, if_false, List.diff_nil, List.take_left, own far,
    own (show slots ++ source.lanes ⊆ Grid.axes.V source by simp +contextual [Grid.axes.V, List.subset_def, ← l₃, or_imp])]
  clear e₁ e₂ e₃ e₄
  wp_step
  generalize hB : List.map _ (live _ ++ [_]) = B
  refine wp_require fun h => ?_
  have bare : Bare (run :: B) := by
    subst hB hr
    simp only [Bare, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_append]
    refine ⟨by simp, fun v m => ?_, by simp⟩
    obtain rfl | m := List.mem_cons.1 (List.mem_of_mem_filter m); exacts [⟨rfl, rfl⟩, G.axes.2.1 v (along (List.take_subset k _ m))]
  rw [(show Bare (lead ++ [run]) from List.forall_mem_append.2 ⟨bare', fun v m => bare v (by simp_all)⟩).unmasked.bare, (show Bare B from fun v m => bare v (.tail _ m)).unmasked.bare] at h ⊢
  obtain ⟨nodup, cards, -⟩ := of_decide_eq_true h
  obtain ⟨n, chunks⟩ := of.runs.2 _ its
  obtain ⟨table, -, -, width, -⟩ := of.own _ its
  obtain ⟨groups, lower⟩ : q.g ∣ Readable.volume (source.along.drop k) := Nat.dvd_of_mod_eq_zero (by
    subst hk; cases z : List.getLast? _ with
    | none => exact G.sizes.2.1 ▸ whole
    | some k => simpa using (List.mem_filter.1 (List.mem_of_getLast? z)).2)
  have p1 : 0 < Readable.volume source.j1 := pos (by simp +contextual [Grid.axes.V, Grid.place.V, List.subset_def])
  obtain ⟨p3, p2⟩ := CanonicallyOrderedAdd.mul_pos.1 (J2 ▸ pos fun v m => far (by simp only [Grid.place.V, List.mem_append] at *; tauto))
  rw [Table.chunks.V, G.sizes.1] at chunks
  have fit := And.intro G.sizes.1 G.sizes.2.1
  replace table : d.table.toTable = source.table := (List.cons.inj (e ▸ table)).1
  rw [Table.chunks.V, G.sizes.1, chunks, Nat.mul_div_cancel_left _ of.pos.1, lower, Nat.mul_div_cancel_left _ g0] at hB
  replace drawn := drawn (Nat.dvd_of_mod_eq_zero whole)
  rw [← table] at fit J2 p2 chunks drawn
  have A : Readable.volume source.along = q.g * (Readable.volume (source.along.take k) * groups) := by
    rw [mul_left_comm, ← lower, ← volume_append, List.take_append_drop]
  have up : ceilDiv (Readable.volume source.along) q.g = Readable.volume source.along / q.g := by
    rw [ceilDiv, A, Nat.add_sub_assoc g0, Nat.mul_add_div g0, Nat.div_eq_of_lt (by omega), Nat.mul_div_cancel_left _ g0, add_zero]
  obtain ⟨runs, upper, group, rfl, v1, v2, v3⟩ : ∃ runs upper group, B = runs ++ upper ++ [group] ∧ Readable.volume runs = n ∧
      sizes upper = sizes (live (source.along.take k)) ∧ group.size = groups := by
    refine ⟨_, _, _, by rw [← hB, List.map_append, live, ← List.singleton_append, List.filter_append, List.map_append]; rfl, ?_, by exact List.map_map, by rfl⟩
    refine (congrArg _ List.map_map).trans ((volume_live ?_).trans (mul_one n))
    simpa using Nat.pos_of_mul_pos_left (chunks ▸ Nat.mul_pos p1 p2)
  replace hr : run.size = c.whole.J1 := hr ▸ rfl
  have v4 : Readable.volume upper = Readable.volume (source.along.take k) :=
    (congrArg List.prod v2).trans (volume_live fun v m => G.axes.2.2 v (along (List.take_subset k _ m)))
  simp only [e, List.map_singleton, List.sum_singleton, count, fit, up] at places
  have v5 : Readable.volume (runs ++ upper ++ [group]) = c.whole.A := Nat.eq_of_mul_eq_mul_left of.pos.1 (by
    simp only [places, chunks, A, Nat.mul_div_cancel_left _ g0, volume_append, v1, v3, v4, volume_cons, volume_nil]; ring)
  generalize ht : Grid.V.mk .. = t at nodup ⊢
  generalize hT : run :: runs ++ upper ++ [group] = T
  have place : Grid.place.V t = lead ++ T := by simp [← ht, ← hT, Grid.place.V]
  obtain ⟨M, look, picks⟩ := drawn
  have lift (l : List (ℕ × Direct.LeafV)) k : (l.map (.map id LeafV.of)).lookup k = (l.lookup k).map .of := by
    induction l with | nil => rfl | cons _ _ ih => simp only [List.map_cons, Prod.map, List.lookup, id]; split <;> simp [ih]
  rw [lift, show List.lookup _ _ = some M from look, Option.map_some, Option.get!_some]
  simp only [fit, up] at picks count
  generalize hE : (fun i : List ℕ => (_ : F)) = E
  have val card (hc : card < source.card.size) u x j1 a j2 (hu : InBox u (sizes lead)) (hx : InBox x (sizes T)) (h1 : InBox j1 (sizes source.j1))
      (ha : InBox a (sizes source.along)) (h2 : InBox j2 (sizes (source.j2 ++ source.apart))) :
      let G := Readable.volume source.along / q.g; let y := flat.V T x; let z := flat.V (source.j2 ++ source.apart) j2
      E (card :: (u ++ x) ++ (j1 ++ a ++ j2)) = if flat.V lead u = z % source.abreast ∧
        d.table.toTable.J2 * flat.V source.j1 j1 + z / source.abreast = y / G ∧ flat.V source.along a =
        q.g * (y % G) + β (card / (source.card.size / 2)) (y / G) (y % G) % q.g then 1 else 0 := by
    intro N y z
    have lz : z / source.abreast < d.table.toTable.J2 := Nat.div_lt_of_lt_mul (J2 ▸ (flat_box h2).1)
    have len {A y} (h : InBox y (sizes A)) : A.length = y.length := by simpa [sizes] using h.length_eq.symm
    have half : source.card.size = 2 * (source.card.size / 2) := by rw [cards, ← Q.lies.cards, Layout.cards, Q.lies.sides, two]; omega
    have ly : y < Readable.volume source.j1 * d.table.toTable.J2 * N := (flat_box hx).1.trans_eq (by rw [← hT, ← places, ← v5, ← hr]; rfl)
    have lc := Nat.div_lt_of_lt_mul (mul_comm _ N ▸ ly)
    have N0 : 0 < N := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt ly)
    have := picks (card / (source.card.size / 2)) ((Nat.div_lt_of_lt_mul (hc.trans_eq (half.trans (mul_comm ..)))).trans_eq two.symm) _
      (Nat.div_lt_of_lt_mul (lc.trans_eq (mul_comm ..))) _ (Nat.mod_lt (y / N) p2) _ (Nat.mod_lt y N0)
    simp only [Nat.div_add_mod, N] at this
    have room : q.g * (y % N) + q.g ≤ Readable.volume source.along := by
      rw [← mul_add_one, ← Nat.mul_div_cancel' (Dvd.intro _ A.symm)]; exact Nat.mul_le_mul_left _ (Nat.mod_lt y N0)
    simp only [← hE, place, add_comm 1, List.cons_append, List.drop_succ_cons, show (lead ++ T).length = (u ++ x).length by simp [len hu, len hx], List.drop_left,
      show (source.j1 ++ source.along).length = (j1 ++ a).length by simp [len h1, len ha], List.tail_cons, List.head!_cons, fit, Table.places.V]
    simp only [len hu, List.append_assoc u, List.drop_left, (flat_box hu).2.1, (flat_box hx).2.1, show flat.V _ j2 = z from rfl, digits_iff (l₂ ▸ (flat_box hu).1)]
    by_cases slot : flat.V lead u = z % source.abreast; swap; · simp [slot]
    simp only [slot, true_and, mul_assoc, ← mul_sum, sum_tied lz]
    rw [count, List.append_assoc j1, (flat_box h1).2.2.1 _ _ (by simp [len ha]), (flat_box ha).2.1]
    refine .trans ?_ (((sum_split (hc.trans_eq half) fun side _ => LeafV.of M [_ * side + y, d.table.toTable.J2 * (Readable.volume source.along *
      (Readable.volume source.j1 * side + flat.V source.j1 j1) + flat.V source.along a) + z / source.abreast]).trans
      (congrArg Dya.lift (this _))).trans ((apply_ite ..).trans (if_congr ?_ (by simp [Dya.lift]) (by simp [Dya.lift]))))
    · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg₂ _ (by congr) (by congr 3; ring)
    rw [digit_eq lz (Nat.mod_lt _ p2), digit_eq (flat_box ha).1 ((Nat.add_lt_add_left (Nat.mod_lt _ g0) _).trans_le room), Nat.add_left_cancel_iff, and_right_comm,
      ← digit_eq lz (Nat.mod_lt _ p2), Nat.div_add_mod]
  have all : Bare (source.card :: Grid.place.V t ++ (Grid.place.V source ++ source.apart)) := by
    rw [place, ← hT]
    exact List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨G.axes.2.1 _ (.head _), List.forall_mem_append.2 ⟨bare', bare⟩⟩, fun v m => G.axes.2.1 _ (far m)⟩
  rw [show source.card :: _ ++ _ ++ _ = source.card :: Grid.place.V t ++ (Grid.place.V source ++ source.apart) by simp [place, ← hT], Atom.laid.V]
  simp only [all.unmasked.bare]
  wp_step
  refine Gives.wp (makes_numbered (fun id tag named meant nodup pos => Atom.V.good_iff.2 ⟨⟨nodup, fun v m => ⟨pos v m, (all v m).2⟩,
    List.forall_mem_map.2 fun v m => (all v m).2, rfl, rfl, rfl, rfl, (absurd rfl ·), fun _ _ _ => funext fun _ => by simp only [atom_val_eq, Kind.V.val], ?_,
    fun _ => meant.trans (by funext; simp only [Atom.V.core, atom_val_eq, Kind.V.val]), (absurd · named)⟩, by simp⟩) _) ?_
  · rw [show Grid.place.V source ++ _ = source.j1 ++ source.along ++ (source.j2 ++ source.apart) from List.append_assoc ..]
    refine ⟨?_, of.runs.1⟩; rintro _ _ (_ | ⟨hc, u⟩) (_ | ⟨-, w⟩) same
    obtain ⟨x, _, rfl, hx, u⟩ := box_append u; obtain ⟨_, j2, rfl, u, h2⟩ := box_append u; obtain ⟨j1, a, rfl, h1, ha⟩ := box_append u
    obtain ⟨x', _, rfl, hx', w⟩ := box_append w; obtain ⟨_, k2, rfl, w, g2⟩ := box_append w; obtain ⟨k1, b, rfl, g1, hb⟩ := box_append w
    rw [add_comm, List.take_succ_cons, List.take_succ_cons, List.take_left' (by simpa [sizes] using hx.length_eq), List.take_left' (by simpa [sizes] using hx'.length_eq)] at same
    cases same
    obtain ⟨v, x, rfl, hv, hx⟩ := box_append (place ▸ hx)
    have u := val _ hc _ _ _ _ _ hv hx h1 ha h2; have w := val _ hc _ _ _ _ _ hv hx g1 hb g2
    rw [List.cons_append] at u w
    rw [u, w]; refine ⟨by split <;> simp, fun z => ?_⟩; split_ifs with u w <;> simp
    have := (digit_eq (Nat.div_lt_of_lt_mul (J2 ▸ (flat_box h2).1)) (Nat.div_lt_of_lt_mul (J2 ▸ (flat_box g2).1))).1 (u.2.1.trans w.2.1.symm)
    exact z (by rw [(flat_box h1).2.2.2 _ g1 this.1, (flat_box h2).2.2.2 _ g2 (Nat.ext_div_mod this.2 (u.1.symm.trans w.1)),
      (flat_box ha).2.2.2 _ hb (u.2.2.trans w.2.2.symm)])
  rintro _ m le ⟨good, id, tag, rfl⟩
  wp_steps
  refine ⟨m, E, le, rfl, ht ▸ rfl, rfl, table ▸ fit.2 ▸ ⟨_, A⟩, fun q' c' d' one whole' page ⟨⟨eg, es⟩, ⟨e1, e2, e3⟩, reach, digit⟩ => ?_⟩
  rw [← table] at e1 e2 e3 reach digit; rw [fit.2] at e3 reach digit
  have j1 : t.j1 = lead ++ [run] := ht ▸ rfl
  refine ⟨⟨c', E, rfl, one, whole' ▸ ht ▸ rfl⟩, relink good rfl (page.trans of.runs.1.symm), (Atom.V.good_iff.1 good).1.untagged, ⟨rfl, rfl, rfl⟩, ht ▸ rfl, es.trans two, ht ▸ cards,
    by rwa [eg, e1, e2], ⟨G.plain.1, e2.trans (table ▸ rfl), G.masks⟩, ⟨e1.trans fit.1, e3, e2 ▸ J2⟩, eg ▸ ⟨_, A⟩, ht ▸ width, ht ▸ ⟨rfl, l₃, rfl, rfl, rfl⟩,
    ⟨nodup, ?_, fun v m => (all v (by simp [m])).1⟩, by rw [eg, e2]; exact ht ▸ ⟨by simp [l₁, hr], v5, places⟩, by simp [j1, l₁, l₂],
    ⟨k, _, _, _, eg ▸ hk.symm, by rw [place, l₁, List.drop_left, hT], by rw [volume_cons, hr, v1, e2, chunks], v2, eg ▸ v3 ▸ lower.symm⟩, fun θ => ?_⟩
  · subst ht
    simp only [Bare, List.forall_mem_map, List.cons_append, List.forall_mem_cons, List.forall_mem_append] at bare ⊢
    refine ⟨(G.axes.2.1 _ (.head _)).2, ⟨⟨fun v m => (bare' v m).2, by simp_all⟩, by simp_all⟩, ?_, ?_⟩ <;>
      exact fun v m => (G.axes.2.1 _ (by simp [Grid.axes.V, m, ← l₃])).2
  simp only [atom_val_eq, Kind.V.val, show t.card = source.card from ht ▸ rfl, place, j1, l₁, List.take_left, List.drop_left, eg, e2]
  intro card hc u y a b z hu hy ha hb hz
  have half : source.card.size = 2 * (source.card.size / 2) := by rw [cards, ← Q.lies.cards, Layout.cards, Q.lies.sides, two]; omega
  have N0 : 0 < Readable.volume source.along / q.g := Nat.div_pos (Nat.le_of_dvd (pos along) ⟨_, A⟩) g0
  rw [digit _ (Nat.div_lt_of_lt_mul (hc.trans_eq (half.trans (mul_comm ..)))) _ _
    (((Nat.mul_lt_mul_left g0).2 (Nat.mod_lt _ N0)).trans_eq (Nat.mul_div_cancel' ⟨_, A⟩))]
  exact val card hc u y a b z hu hy ha hb hz
end Readable.Direct.Dy
