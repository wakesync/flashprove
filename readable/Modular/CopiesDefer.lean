-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A deferred term has the value of the term. -/
import Modular.CopiesDeferParts
import Modular.Queries
noncomputable section
namespace Readable.Direct.Mod
open List TermOf Defer
variable [Setting] {x : TermV}
set_option maxHeartbeats 400000 in
theorem makes_throughLink {qs : Array Queries.V} {n a d t source card vs} (L : Links qs[d.stage]! a d t source) (ok : qs[d.stage]!.Ok)
    (h : x.Good) (size : sizes (card :: vs) = sizes a.axes) (u : Unmasked (card :: vs)) : Makes (throughLink.V qs n a card vs x) fun y =>
      y.stage = d.stage ∧ y.Fits qs[d.stage]! ∧ ∀ θ, y.val qs[d.stage]! = val θ [] ⟨x.coef, (a, card :: vs) :: x.factors⟩ 0 := by
  obtain ⟨c, e, kind, one, -⟩ := L.kind
  have fine := (Atom.V.good_iff.1 L.good).1
  have once := fine.nodup; have pos := fun v m => (fine.axes v m).1
  rw [L.axes, cons_append] at once size pos
  obtain ⟨σ, rfl, same, named⟩ := exists_names (nodup_cons.1 once).2 (cons.inj size).2
  have sc : t.card.size = card.size := (cons.inj size).1.symm
  obtain ⟨up, low, along, parted, R, I, seat, len⟩ : ∃ up low, source.along = up ++ low ∧ Grid.parted.V source qs[d.stage]!.g = (up, low) ∧
      ∃ R I, (Grid.place.V t).drop source.lead = R ++ I ∧ I.length = (live up).length + 1 :=
    let ⟨_, _, _, _, k, e, _, s, _⟩ := L.cut
    ⟨_, _, (take_append_drop ..).symm, splitAt_eq .., _, _, e.trans (append_assoc ..), by simpa [sizes, k] using congrArg length s⟩
  have place : Grid.place.V source ++ source.apart = source.j1 ++ (up ++ low) ++ (source.j2 ++ source.apart) := along ▸ append_assoc ..
  have seats : Grid.place.V t = t.j1.take source.lead ++ (R ++ I) := by
    rw [← seat, ← take_append_of_le_length L.lead.2.le, ← take_append_of_le_length (l₂ := t.j2) (by have := L.lead.2; simp; omega)]
    exact (take_append_drop ..).symm
  have sized := L.sized; have reach := L.table; have link := L.val; have two : qs[d.stage]!.toFolded.sides = 2 := L.sides
  have switch : value.V (under.V ⟨1, []⟩ (among (Grid.sized.V source) source.along)) (source.along.map (·, 0)) true = 1 := by
    rw [under_eq fun v m => ?_]; · simp [value.V, vars.V, variablesOf.V, masksOf.V, sizes]; rfl
    obtain ⟨i, _, rfl⟩ := mem_mapIdx.1 (mem_filter.1 m).1
    cases k : source.masks[i]?; exacts [rfl, L.plain.2.2 _ (mem_of_getElem? k)]
  unfold throughLink.V
  simp only [kind, one, switch, parted, L.plain.1, L.axes, two, Bool.false_eq_true, if_false, Bool.toNat_false, Bool.false_and, Bool.false_or, pure_bind, flatten_nil, append_nil, nil_append, take_zero,
    Option.isSome_none, false_or, cons_append, tail_cons, one_mul, mul_one, partition_eq_filter_filter, decide_eq_true_eq]
  have bare : Unmasked (Grid.place.V t ++ (Grid.place.V source ++ source.apart)) := fun v m => (fine.axes v (L.axes ▸ .tail _ m)).2
  rw [place, seats] at once pos size u same named bare ⊢; rw [along] at sized reach link ⊢; rw [seat] at link
  generalize hj : Axis.mk "j2" _ _ _ _ = j
  have lead := L.lead; have J2 : j.size = d.table.toTable.J2 := hj ▸ L.plain.2.1.symm; replace hj : j.masks = [] := hj ▸ rfl
  obtain ⟨n0, j0⟩ := CanonicallyOrderedAdd.mul_pos.1 (sized.2.2 ▸ volume_pos fun v m => pos v (by revert v; amongst))
  refine makes_evaluable.bind fun _ shown => (makes_known ?_).bind fun tie ⟨good, axes, known, _⟩ => ?_
  · split; swap; · nofun
    have z := bne_iff_ne.1 ‹_›; simp only [Grid.V.apart, Grid.V.lead, if_neg z] at bare
    exact forall_mem_cons.2 ⟨hj, fun v m => bare v (by revert v; amongst)⟩
  generalize hE : @ite (List FactorV) _ (_) _ _ = E, hK : @ite _ _ (_) [j] _ = K'
  generalize hS : t.j1.take source.lead = S at *; generalize hZ : source.j2 ++ source.apart = Z at *
  -- The link's condition on j2 and the slot, as a sum over a new variable.
  obtain ⟨N, drops, new, sK, vK, gE, sE, both, tied⟩ : ∃ N, (source.table.slots != volume source.slots).toNat = (S.map σ).length ∧ N <+ [j] ∧
      K' <+ Z.map σ ++ N ∧ volume K' = j.size ∧ Goods E ∧ AllShown E ∧ (∀ v, v ∈ S.map σ ++ Z.map σ ++ N ↔ v ∈ K' ++ variablesOf.V E) ∧
      (j ∉ S.map σ ++ Z.map σ → ∀ θ ξ, InRange ξ → ∀ φ : ℕ → F, sumOn N (fun ζ => φ (index K' ζ) * prodVal θ E ζ) ξ =
        if index (S.map σ) ξ = index (Z.map σ) ξ % source.abreast then φ (index (Z.map σ) ξ / source.abreast) else 0) := by
    have sz {A : Axes} (s : A ⊆ S ++ Z) : sizes (A.map σ) = sizes A := by
      simpa [sizes] using fun v m => same v ((show S ++ Z ⊆ _ by amongst) (s m))
    have vZ := (volume_of_sizes (sz (subset_append_right ..))).trans sized.2.2.symm
    by_cases z : source.table.slots = volume source.slots <;>
      simp only [Grid.V.apart, Grid.V.lead, Grid.V.abreast, z, bne_iff_ne, ne_eq, not_true, not_false_iff, if_true, if_false] at hS hZ hE hK axes lead vZ n0 ⊢
    · rw [append_nil] at hZ; rw [hZ, named _ (by amongst)] at hK; subst hS hE hK
      exact ⟨[], by simp, by simp, by simp, by simp [vZ, J2], h.sub (by simp) (nil_subset _), nofun, by simp [variablesOf.V], by simp [sumOn, prodVal, Nat.mod_one]⟩
    rw [hS, hZ] at axes; rw [axes, tail_cons, named _ (by amongst)] at hE; rw [hZ] at known
    obtain ⟨s, rfl⟩ : ∃ s, S = [s] := length_eq_one_iff.1 (by rw [← hS, length_take]; omega)
    subst hE hK
    refine ⟨[j], by simp [bne_iff_ne.2 z], .refl _, by simp, by simp, ⟨⟨by simp, forall_mem_singleton.2 ⟨axes ▸ congrArg (_ :: ·) (sz (.refl _)),
      forall_mem_cons.2 ⟨hj, fun v m => u v (.tail _ (map_subset σ (by amongst) m))⟩⟩⟩, forall_mem_singleton.2 good⟩, forall_mem_singleton.2 (.inl ⟨_, known⟩),
      fun v => by simp only [mem_variablesOf, mem_append, exists_mem_cons_iff, map_append, mem_cons (a := v)]; simp [or_comm], fun far θ ξ r φ => ?_⟩
    have a : ξ (σ s) < source.table.slots := by simpa [← lead.1, same s (by simp)] using r (σ s) (same s (by simp) ▸ pos s (by simp))
    have b := Nat.div_lt_of_lt_mul (vZ ▸ index_lt r (vZ ▸ Nat.mul_pos n0 j0))
    have off i : map (Function.update ξ j i) (([s] ++ Z).map σ) = ξ (σ s) :: (Z.map σ).map ξ :=
      map_congr_left fun v m => Function.update_of_ne (fun e => far (by rwa [← e, ← map_append])) ..
    simp only [sumOn, prodVal, factorVal, atom_val_eq, known, Kind.V.val, map_cons (a := j), off, index_one, Function.update_self, getElem!_cons_zero,
      getElem!_cons_succ, drop_succ_cons, drop_zero, ← flat_sizes (sz (subset_append_right ..)), flat_map', digits_iff a, map_singleton]
    split_ifs with c <;> simp [c, J2, b]
  clear hE hK hS hZ place seats seat along switch parted kind axes known
  generalize source.j1 = J, qs[d.stage]! = q at *
  simp only [named (S ++ (R ++ I)) (by amongst), named J (by amongst), named low (by amongst), named (up ++ low) (by amongst),
    named (live up) (Subset.trans filter_sublist.subset (by amongst))]
  simp only [map_append] at u ⊢
  rw [show splitAt _ _ = (S.map σ ++ R.map σ, I.map σ) by
    rw [splitAt_eq, ← append_assoc (S.map σ), take_left' (by simp; omega), drop_left' (by simp; omega)], drops, drop_left]
  dsimp only
  replace shown : AllShown (x.factors ++ E) := forall_mem_append.2 ⟨shown, sE⟩
  have all : Goods (x.factors ++ E) := ⟨⟨gE.coef, forall_mem_append.2 ⟨h.vars, gE.vars⟩⟩, forall_mem_append.2 ⟨h.atoms, gE.atoms⟩⟩
  have goods {fs} (s : fs ⊆ x.factors ++ E) : Goods fs := TermOf.Good.sub all gE.coef s
  have flat {gs : List (List FactorV)} (s : ∀ g ∈ gs, g ⊆ x.factors ++ E) (p) : (gs.filter p).flatten ⊆ x.factors ++ E := fun f m =>
    let ⟨g, a, b⟩ := mem_flatten.1 m; s g (mem_filter.1 a).1 b
  refine (makes_further (fs := x.factors ++ E) fun g m => mem_grouped (mem_filter.1 m).1).bind fun ⟨more, far⟩ ⟨m1, m2⟩ => ?_
  -- The table may depend on the card, and then nothing else does.
  generalize hb : (lateParameters.advice && _) = b
  generalize hp : @ite (_ × _) (b = true) _ _ _ = pair
  replace m2 : (∀ g ∈ pair.1, g ⊆ x.factors ++ E) ∧ ∀ g ∈ pair.2, g ⊆ x.factors ++ E ∧ (b → ¬readBy.V [card] g) := by
    subst hp; cases b; exacts [⟨nofun, fun g m => ⟨m2 g m, nofun⟩⟩, ⟨fun g m => m2 g (mem_filter.1 m).1, fun g m => (mem_filter.1 m).imp (m2 g) (by simp +contextual)⟩]
  generalize hn : _ ++ (more, far).1 ++ pair.1.flatten = near
  obtain ⟨n1, onCard⟩ : near ⊆ x.factors ++ E ∧ (b → readBy.V [card] near) := by
    subst hn hb
    refine ⟨append_subset.2 ⟨append_subset.2 ⟨flat (fun g => mem_grouped) _, m1⟩, fun f m => let ⟨g, a, b⟩ := mem_flatten.1 m; m2.1 g a b⟩, ?_⟩
    simp only [Bool.and_eq_true, readBy.V, meets, any_eq_true, contains_iff_mem, decide_eq_true_eq, mem_variablesOf, mem_append]
    exact fun ⟨_, v, m, f, k, z⟩ => ⟨v, m, f, .inl (.inl k), z⟩
  clear hb hp hn m1; replace m2 := m2.2; generalize pair.2 = far at *
  refine .bind .require ?_
  rintro _ ⟨nd₀, fresh, cut, hlow, runs', parts⟩
  replace tied := tied fun m => fresh (by revert m; generalize j = v; revert v; amongst)
  replace fresh v (m : v ∈ N) := (mem_singleton.1 (new.subset m)).symm ▸ And.intro fresh (And.intro hj (J2 ▸ j0))
  have wide := ((sK.append_left (J.map σ ++ (up.map σ ++ low.map σ))).append_left (R.map σ ++ I.map σ)).cons₂ card
  have nd₁ := nodup_append.2 ⟨nd₀, new.nodup (nodup_singleton j), fun v m w k e => (fresh w k).1 (e ▸ mem_append_left _ m)⟩
  have nd := wide.nodup (by once_by nd₁)
  have free : (R.map σ).diff (J.map σ ++ K') = R.map σ := by
    rw [(show (R.map σ).Nodup by once_by nd).sdiff_eq_filter, filter_eq_self]
    exact fun v m => decide_eq_true fun k => (nodup_append.1 (by once_by nd)).2.2 v m v k rfl
  rw [free] at runs' parts ⊢; clear free
  have sz {A : Axes} (s : A ⊆ S ++ (R ++ I) ++ (J ++ (up ++ low) ++ Z)) : sizes (A.map σ) = sizes A := by simpa [sizes] using fun v m => same v (s m)
  have sP := sz (A := R ++ I) (by amongst); have sJ := sz (A := J) (by amongst); have sZ := sz (A := Z) (by amongst)
  have sA := sz (A := up ++ low) (by amongst); have sS := sz (A := S) (by amongst)
  have p : ∀ v ∈ card :: (S ++ (R ++ I) ++ (J ++ (up ++ low) ++ Z)).map σ, 0 < v.size :=
    forall_mem_cons.2 ⟨sc ▸ pos _ (by simp), forall_mem_map.2 fun v m => same v m ▸ pos v (mem_cons_of_mem _ m)⟩
  have alive ξ (r : InRange ξ) : index ((live up).map σ) ξ = index (up.map σ) ξ ∧ volume ((live up).map σ) = volume (up.map σ) :=
    index_live r σ _ fun v m e => by have := pos v (by simp [m]); rw [same v (by simp [m])]; simp at e; omega
  have sub : (live up).map σ <+ up.map σ := filter_sublist.map σ
  simp only [map_append] at p sP sA ⊢
  generalize J.map σ = J', Z.map σ = Z', low.map σ = low', (live up).map σ = upper, up.map σ = up', S.map σ = S', R.map σ = runs, I.map σ = inChunk at *
  have n2 := flat (m2 · · |>.1) (readBy.V runs); have n3 := flat (m2 · · |>.1) (not ∘ readBy.V runs)
  have show' {fs} (s : fs ⊆ x.factors ++ E) : AllShown fs := fun f m => shown f (s m)
  have le : card :: (runs ++ (J' ++ K') ++ inChunk ++ (up' ++ low')) ⊆ card :: (S' ++ (runs ++ inChunk) ++ (J' ++ (up' ++ low') ++ Z')) ++ N :=
    Subset.trans (Subset.trans (by amongst) wide.subset) (by amongst)
  have u' : Unmasked _ := fun v m => (mem_append.1 (le m)).elim (u v) (fresh v · |>.2.1)
  have p' := fun v m => (mem_append.1 (le m)).elim (p v) (fresh v · |>.2.2)
  have s1 : _ <+ card :: (J' ++ K' ++ up' ++ low') := ((take_sublist b.toNat [card]).append (sub.append_left (J' ++ K'))).append_right low'
  have s2 := ((sub.append_left (J' ++ K')).append_right inChunk).cons₂ card
  refine (makes_joined (goods n1) (show' n1) u' p' (s1.nodup (by once_by nd)) (Subset.trans s1.subset (by amongst))).bind fun T hT =>
    (makes_joined (goods n2) (show' n2) u' p' (by once_by nd) (by amongst)).bind fun R hR =>
    (makes_productOn (goods n3) u').bind fun _ ⟨rest, ties⟩ => .pure ?_
  subst rest
  obtain ⟨T, rows⟩ := T
  obtain ⟨rows, rfl, sr⟩ : ∃ l, rows = [card].take b.toNat ++ l ∧ l <+ J' ++ K' ++ upper :=
    ⟨_, hT.1.2.trans ((filter_append ..).trans (congrArg (· ++ _) (by cases b <;> simp [onCard]))), filter_sublist⟩
  have cards : card.size = 2 * (card.size / 2) := by
    have := ok.lies.cards; have := L.cards; simp only [Layout.cards, ok.lies.sides, two] at *; omega
  have g0 := Nat.pos_of_dvd_of_pos ok.g (by decide)
  have G : volume (up ++ low) = q.g * volume inChunk := by
    have : volume inChunk = volume upper * (volume low' / q.g) := by simpa [volume, sizes] using congrArg List.prod cut
    rw [← volume_of_sizes sA, volume_append, this, (alive 0 .zero).2, mul_left_comm, ← hlow]
  let wide := if b then { card with size := 2 } :: rows else rows
  have counts : sizes wide = [2].take b.toNat ++ sizes rows ∧ ((source.table.slots != volume source.slots && b &&
    (j ∈ wide ∧ source.table.J2 ^ 2 < volume wide)) → wide ≠ []) := by cases b <;> simp [wide, sizes]
  let kept := card :: (runs ++ (J' ++ K') ++ inChunk ++ (up' ++ low')); let rest := (far.filter (not ∘ readBy.V runs)).flatten
  have main θ := through (k := b.toNat) (T := fun c r => if b then x.coef * T ((card.size / 2 * r[0]! + c) :: r.tail) else T r)
    (N := fun ξ => (if b then x.coef else 1) * val θ kept ⟨1, near⟩ ξ) (S := fun ξ => (if b then 1 else x.coef : ℚ) * val θ kept ⟨1, rest⟩ ξ)
    (rest := fun s c l => value.V ⟨if b then 1 else x.coef, rest⟩ ((card, card.size / 2 * s + if b then 0 else c) :: l) false)
    (counts.1 ▸ counts_flat (j := j) counts.2) b.toNat_le (Queries.offset.V q d.table) q.digit (by once_by nd) p' cards runs' ⟨sub, (alive 0 .zero).2, fun ξ r => (alive ξ r).1⟩
    cut hlow ⟨sr, fun s _ c _ ξ r e => by rw [← hT.2 θ ξ r]; cases b <;> simp [e]⟩ ⟨hR.1.1, hR.2 θ⟩ fun s hs c hc ξ r e => by
      have use k ζ := value_graph (kept := kept) (θ := θ) (ξ := ζ) (c := k) (A := card :: (J' ++ K' ++ upper ++ inChunk)) (goods n3)
      cases b; · exact e ▸ use _ ξ h.coef (show' n3) r (Subset.trans s2.subset (by unfold kept; amongst)) ties
      have off v (m : v ≠ card) := Function.update_of_ne m (card.size / 2 * s) ξ
      refine .trans ?_ ((use 1 (Function.update ξ card (card.size / 2 * s)) (by simp) (show' n3) (fun v p => if z : v = card then by
        subst z; simp; nlinarith else off v z ▸ r v p) (Subset.trans s2.subset (by unfold kept; amongst)) ties).trans (congrArg _ (reads_val _ _ fun v m => off v ?_)))
      · rw [graph, graph, map_cons, Function.update_self, map_congr_left fun v m => by rw [← off v fun z => (nodup_cons.1 (s2.nodup (by once_by nd))).1 (z ▸ m)]]; rfl
      rintro rfl
      obtain ⟨f, k, z⟩ := mem_varsV.1 m.1; obtain ⟨g, a, k⟩ := mem_flatten.1 k
      exact (m2 g (mem_filter.1 a).1).2 rfl (by simpa [readBy.V, meets, live, mem_variablesOf, show 1 < v.size by omega] using ⟨_, _, k, z⟩)
  dsimp only [kept, rest] at main; clear_value kept rest
  refine ⟨rfl, ⟨rfl, fun i hi => ?_⟩, fun θ => .trans (overAll_congr fun i _ => ?_) ((main θ).2.trans ?_)⟩
  · obtain ⟨⟨s, hs, c, hc, y, hy, e⟩, row⟩ := (main 0).1 i hi
    refine ⟨e.trans_lt (lt_of_lt_of_le ?_ ok.room), by cases b <;> exact row⟩
    rw [volume_append, volume_of_sizes sJ, vK, J2, ← sized.1] at hc
    have : _ < q.layout.numbers / q.g := reach c hc y (((Nat.mul_lt_mul_left g0).2 hy).trans_eq G.symm)
    show q.sides * d.table.slab.group q.g c y + s < q.layout.numbers / q.g * _
    rw [show q.sides = 2 from two]; omega
  · cases b <;> simp only [Option.elim, mul_one, if_true, if_false, Bool.false_eq_true, onFirst, onNone, ite_self, one_mul]
    · rw [Finset.mul_sum, Finset.sum_mul]; rfl
    · rw [← Finset.mul_sum, ← overAll_sum, Finset.sum_range_one]; simp only [Finset.mul_sum, Finset.sum_comm (s := .range (card.size / 2))]; rfl
  generalize hk : card :: runs ++ (J' ++ K') ++ inChunk ++ (up' ++ low') = kept
  have nk : kept.Nodup := hk ▸ by once_by nd
  let φ (ξ : Place) (k : ℕ) : F := if volume K' * index J' ξ + k = index runs ξ ∧ index (up' ++ low') ξ = q.g * index inChunk ξ +
    q.digit (Queries.offset.V q d.table (ξ card / (card.size / 2)) (index runs ξ) (index inChunk ξ)) % q.g then 1 else 0
  have reads {ξ ζ : Place} (e : ∀ v ∈ card :: (runs ++ inChunk ++ (J' ++ (up' ++ low'))), ξ v = ζ v) : φ ξ = φ ζ := by
    have i {A : Axes} (s : A ⊆ _) : index A ξ = index A ζ := index_congr fun v m => e v (s m)
    simp only [φ, e card (.head _), i (A := J') (by amongst), i (A := runs) (by amongst), i (A := inChunk) (by amongst), i (A := up' ++ low') (by amongst)]
  refine .trans (b := sumOn (kept ++ (variablesOf.V (x.factors ++ E)).removeAll kept)
    (fun ξ => φ ξ (index K' ξ) * x.coef * prodVal θ (x.factors ++ E) ξ) 0) ((sumOn_congr .zero fun ξ r _ => ?_).trans sumOn_append.symm) ?_
  · have := splits_val (θ := θ) all (forall_mem_cons.2 ⟨goods n1, forall_mem_cons.2 ⟨goods n2, forall_mem_singleton.2 (goods n3)⟩⟩) parts (Subset.refl _) r
    simp only [cons_append] at hk
    simp only [hk, val_eq (t := ⟨1, x.factors ++ E⟩), (by simp : ((1 : ℚ) : F) = 1), one_mul, map, prod_cons, prod_nil, vars.V] at this ⊢
    rw [sumOn_mul fun η ζ e => ?_, this, index_append (A := J')]; · cases b <;> simp only [if_true, if_false, Bool.false_eq_true, (by simp : ((1 : ℚ) : F) = 1)] <;> ring
    replace e v (m : v ∈ kept) := e v (by simp [removeAll, m])
    rw [reads fun v m => e v (hk ▸ by revert v; amongst), index_congr fun v m => e v (hk ▸ by revert v; amongst)]
  generalize hA : card :: (S' ++ (runs ++ inChunk) ++ (J' ++ (up' ++ low') ++ Z')) = A at nd₁ p
  have out v (m : v ∈ A ∨ v ∈ vars.V x) : v ∉ N := fun k => (fresh v k).1 (mem_append.2 (hA ▸ m))
  have its v : v ∈ (vars.V ⟨x.coef, (a, A) :: x.factors⟩).removeAll [] ↔ v ∈ A ∨ v ∈ vars.V x := by simp [mem_remove, mem_varsV]
  rw [val_eq, sumOn_same (l := kept ++ removeAll ..) (l' := removeAll _ [] ++ N) (nodup_append.2 ⟨nk, nodup_variablesOf.filter _, fun v m w k e => by simp [removeAll, ← e, m] at k⟩)
    (nodup_append.2 ⟨nodup_others, nd₁.of_append_right, fun v m w k e => out v ((its v).1 m) (e ▸ k)⟩) fun v => by
      have := both v; rw [mem_append, mem_append, its]
      simp only [mem_append, mem_remove (A := variablesOf.V _), mem_varsV, mem_variablesOf, or_and_right, exists_or, ← hA, ← hk, mem_cons] at this ⊢
      clear * - this; grind, sumOn_append]
  refine sumOn_congr .zero fun ξ r _ => ?_
  rw [sumOn_congr (g := fun ζ => x.coef * prodVal θ x.factors ξ * (φ ξ (index K' ζ) * prodVal θ E ζ)) r fun ζ _ e => ?_, sumOn_smul, tied θ ξ r]; swap
  · rw [reads fun v m => e v (out v (.inl (hA ▸ by revert v; amongst))), prodVal_append, prodVal_eq (fs := x.factors), prodVal_eq (fs := x.factors),
      map_congr_left fun f m => by rw [map_congr_left fun v k => e v (out v (.inr (mem_varsV.2 ⟨f, m, k⟩)))]]; ring
  subst hA
  have box {A B : Axes} (s : sizes A = sizes B) (m : A ⊆ _) : InBox (A.map ξ) (sizes B) := s ▸ below r fun v k => p v (m k)
  have := link θ _ (sc ▸ r card (p _ (by simp))) _ _ _ _ _ (box sS (by amongst)) (box sP (by amongst)) (box sJ (by amongst)) (box sA (by amongst))
    (box sZ (by amongst))
  have lt := index_lt r (A := inChunk) (volume_pos fun v m => p v (by simp [m]))
  simp only [← flat_sizes sP, ← flat_sizes sJ, ← flat_sizes sZ, ← flat_sizes sA, ← flat_sizes sS, flat_map', G, Nat.mul_div_cancel_left _ g0, ← J2, ← vK,
    index_append (A := runs), Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, Nat.mul_add_mod, Nat.mod_eq_of_lt lt, add_zero,
    sc, ← map_append, cons_append] at this
  simp only [prodVal, factorVal, map_cons, this, ite_and (P := index S' ξ = _)]; ring
theorem Makes.sure [Judge] {β} {m : V β} {Q} {s : State} (h : Makes m Q) (fine : s.Fine) : wp m s fun b s' => Gains s s' 0 ∧ Q b := fun g k u => by
  have := h _ s k rfl
  change Judge.holds g (m k s); generalize m k s = t at this
  induction this with
  | leaf p => obtain ⟨_, _, le, q, rfl⟩ := p; exact u _ _ ⟨fine.more le, q⟩
  | fail => exact Judge.fail
  | any _ ih => exact Judge.any ih
  | given _ ih => exact Judge.given ih
/-- **A deferred term is worth what the term is.** -/
theorem wp_deferTerm [Judge] {d : QueryState.V} {i o} {s : State} (h : x.Good) (ok : d.Ok s.gains.length) (fine : s.Fine) :
    wp (deferTerm.V x) (d, i, o, s) fun _ p => ∃ d' s', p = (d', i, o, s') ∧ d'.Ok s.gains.length ∧ d'.queries = d.queries ∧
      d'.links = d.links ∧ Gains s s' 0 ∧ ∀ θ, d'.waiting s.since = d.waiting s.since + x.val θ [] 0 := by
  unfold deferTerm.V
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_require fun _ => ?_))))
  simp only [partition_eq_filter_filter]
  rw [(filter_eq_self (l := x.factors)).2 fun f m => by
    have := (Atom.V.good_iff.1 (h.atoms f m)).1.untagged; revert this; rw [Function.comp]; cases f.1.kind <;> simp +contextual]
  have perm := filter_append_perm (·.1.hasLink) x.factors
  generalize x.factors.filter (·.1.hasLink) = l at perm
  obtain _ | ⟨⟨a, _ | ⟨card, vs⟩⟩, _ | _⟩ := l <;> try exact fun _ _ _ => Judge.fail
  change wp (((d.links.find? (· == a)).elim _ _ : StateT _ (StateT _ (StateT _ V)) _) ) ({ d with terms := d.terms + 1 }, i, o, s) _
  cases e : d.links.find? (· == a) with | none => exact fun _ _ _ => Judge.fail | some b => ?_
  obtain ⟨c, t, source, lt, L⟩ := ok.links b (mem_of_find?_eq_some e)
  have m := perm.subset mem_cons_self
  have alike θ := L.good.alike (θ := θ) (h.atoms _ m) (find?_some e :)
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono ((makes_throughLink L (ok.queries _ (by rw [getElem!_pos d.queries _ lt]; exact Array.getElem_mem _)) (h.sub h.coef filter_sublist.subset)
    ((alike 0).1 ▸ (h.vars _ m).1) (h.vars _ m).2).sure fine) fun y s' ⟨g, u, fits, v⟩ _ _ k => ?_))))
  have := QueryState.V.Ok.push (x := { d with terms := d.terms + 1 }) ⟨ok.1, ok.2, ok.3⟩ (u ▸ lt) (u ▸ fits) s.since
  refine k _ _ ⟨_, _, by rw [g.gains]; rfl, this.1, rfl, rfl, g, fun θ => this.2.trans (congrArg _ ?_)⟩
  rw [show s.since s.gains.length = 1 by simp [State.since], one_mul, u, v θ]
  exact congrFun (val_same (fun v => by simp only [mem_variablesOf, ← perm.mem_iff]; simp [-mem_filter]; rfl) (funext fun η => by
    rw [prodVal_eq, prodVal_eq, ← (perm.map _).prod_eq, map_cons, (alike θ).2]; rfl)) 0
end Readable.Direct.Mod
