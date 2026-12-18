-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The closing as two moves, with what each takes and leaves. -/
import Direct.QueriesCloseParts
import Direct.Move
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Deferred
open Finset Sumcheck
variable [Setting] {r p : List CoinV} {s : Summand.V} {y : Reduced.V} {a b : Dim} {l : List Closes}
local notation "c" => Setting.parameters.cards
theorem left_two (h : IsLeft s r y) (w : s.Within r.length) (e : s.dims = [a, b]) (lanes : s.lanes = none) :
    (y.points = [Dim.point.V a r, Dim.point.V b r] ∧ (Dim.point.V a r).length = log2 a.size) ∧
    (∀ i < a.size, Reduced.eq.V y 0 i = eqAtV (Dim.point.V a r) i) ∧ ∀ i < b.size, Reduced.eq.V y 1 i = eqAtV (Dim.point.V b r) i := by
  have u := h.weights 0 (by simp [e]); have v := h.weights 1 (by simp [e]); have w := w.1
  simp only [Summand.bound.V, e, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.forall_mem_append] at w
  simp only [eqAtV_point w.1, eqAtV_point w.2]
  refine ⟨⟨by simp [h.points, e], ?_⟩, by simpa [e, Summand.V.weight, lanes, Summand.V.eq, Reduced.eq.V] using u.2, by simpa [e, Summand.V.weight, lanes, Summand.V.eq, Reduced.eq.V] using v.2⟩
  rw [Dim.point.V, List.length_take, List.length_drop]
  cases q : log2 a.size with | zero => simp | succ n => have := w.1 (a.first + n) (List.mem_range'_1.2 (by omega)); omega
theorem owed_two (e : s.dims = [a, b]) (u : s.unknown = [([0, 1], 1)]) (Y) : y.owed s Y =
    ∑ i ∈ range a.size, ∑ j ∈ range b.size, Y 0 [i, j] * (Reduced.coef.V y 0 * Reduced.eq.V y 0 i * Reduced.eq.V y 1 j) := by
  simp [Reduced.V.owed, Summand.V.under, Summand.V.sizes, e, u, overAll, mul_sum, mul_assoc, mul_left_comm]
theorem by_summand {β : Type} [Inhabited β] {left : List β} (h : (l.map (·.2)).flatten.length = left.length) (f : Summand.V → (ℕ → Values) → β → F) :
    ∑ n ∈ range (l.map (·.2)).flatten.length, f (l.map (·.2)).flatten[n]! (onOffsets l p n) left[n]! =
      ((l.flatMap fun z => z.2.map (·, z)).zipWith (fun z => f z.1 (drawn p z.2.1)) left).sum := by
  have e : (l.map (·.2)).flatten = (l.flatMap fun z => z.2.map (·, z)).map (·.1) := by simp [Function.comp_def, List.flatMap]
  rw [e, List.length_map] at h ⊢; rw [← sum_at h]
  exact sum_congr rfl fun n m => by rw [getElem!_pos (List.map ..) n (by simpa using m), List.getElem_map, ← getElem!_pos]; rfl
theorem value_offsets : valueAll (l.map (·.2)).flatten (onOffsets l p) =
    (l.map fun z => (z.2.map (·.value (drawn p z.1))).sum).sum := by
  rw [valueAll, by_summand (left := l.flatMap fun z => z.2.map (·, z)) (by simp [List.length_flatMap, Function.comp_def]) fun s Y _ => s.value Y, List.zipWith_self]
  induction l <;> simp [Function.comp_def, *]
/-- An operand on (card, i) is left at one point on offsets. -/
theorem left_cards {q : Queries.V} (ok : q.Ok) (h : IsLeft (Summand.placed.V s r.length) r y) (w : (Summand.placed.V s r.length).Within r.length)
    (dims : s.dims = [⟨c, log2 (q.n / c)⟩, ⟨q.n / c, 0⟩]) (lanes : s.lanes = none) (card : s.byCard) :
    y.points = [Dim.point.V ⟨c, r.length - log2 c⟩ r, Dim.point.V ⟨q.n / c, 0⟩ r] ∧ ∀ u j,
      s.under [0, 1] (byCard u j) (Reduced.eq.V y) = ∑ b ∈ range q.n, u b * eqAtV y.points.flatten b := by
  have cards : c = 2 ^ log2 c := by
    obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 6)).1 (ok.lies.cards ▸ ok.lies.ok.cards); rw [e, log2_pow]
  obtain ⟨⟨points, long⟩, u, v⟩ := left_two (a := ⟨c, r.length - log2 c⟩) (b := ⟨q.n / c, 0⟩) h w
    (by simp [Summand.placed.V, dims, card]) (by simp [Summand.placed.V, lanes, card])
  refine ⟨points, fun z _ => ?_⟩
  rw [← by_cards ((Dvd.intro_left _ rfl).trans ok.whole), points]
  simp only [Summand.V.under, Summand.V.sizes, dims, List.map, List.getElem!_cons_zero, List.getElem!_cons_succ, overAll]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
  have hk : k < c := mem_range.1 hk
  have split := eqBy_append (·.val 0) (r := Dim.point.V ⟨c, r.length - log2 c⟩ r) (Dim.point.V ⟨q.n / c, 0⟩ r) j (l := k) (by erw [long, ← cards]; exact hk)
  erw [long, ← cards] at split
  rw [show eqAtV _ (c * j + k) = eqAtV _ k * eqAtV _ j by simp only [List.flatten_cons, List.flatten_nil, List.append_nil]; exact split]
  simp [u k hk, v j (mem_range.1 hj), byCard]
theorem owed_offsets {left} (h : ∀ z ∈ l, z.1.1.Ok ∧ ∃ ss, (∀ s ∈ ss, Plain z.1.1.n s) ∧ (z.2 = ss ∧ z.1.2 = [] ∨ z.2 = ss ++ [double z.1.1.n]))
    (moved : Moved (l.map (·.2)).flatten r left) {v : LeafV} :
    let second := ((l.map (·.2)).map List.length).splitLengths left; let all := (l.map (·.1.1)).zip second
    (∀ i (h : i < all.length), v [i] = ∑ b ∈ range all[i].1.n, ∑ d ∈ range 64,
      eqAtV all[i].2.head!.points.flatten b * eqAtV p d * all[i].1.D [b, d]) →
    owedAll (l.map (·.2)).flatten (onOffsets l p) left = (second.mapIdx fun i x => (x.map (Reduced.coef.V · 0 * v [i])).sum).sum +
      (l.mapIdx fun i z => let y := second[i]!.getLast!
        Reduced.coef.V y 1 * ∑ b ∈ range z.1.1.n, onPages z.1.1 z.1.2 b * eqAtV y.points.flatten b).sum := by
  intro second all hv
  obtain ⟨each, e⟩ := grouped (·.2) (fun z s (y : Reduced.V) => y.owed s (drawn p z.1)) l moved.left
  have len : l.length = second.length := each.length_eq
  rw [owedAll, by_summand moved.left.length_eq fun s Y y => y.owed s Y, e, List.sum_add_sum_eq_sum_zipWith_of_length_eq _ _ (by simp [len])]
  refine congrArg _ (List.ext_getElem (by simp [second]) fun i a b => ?_)
  replace b : i < second.length := by simp only [List.length_zipWith, List.length_mapIdx] at b; omega
  have each := each.get (len ▸ b) b
  obtain ⟨ok, ss, plain, form⟩ := h _ (List.getElem_mem (len ▸ b))
  simp only [List.getElem_zipWith, List.getElem_mapIdx, hv i (by simp [all, len, b]), all, List.getElem_zip, List.getElem_map, List.get_eq_getElem,
    getElem!_pos second i b] at each ⊢
  change List.Forall₂ _ _ second[i] at each; change (List.zipWith _ _ second[i]).sum = _
  generalize second[i] = x, l[i].1 = z, l[i].2 = ts at *
  let π := [Dim.point.V ⟨c, r.length - log2 c⟩ r, Dim.point.V ⟨z.1.n / c, 0⟩ r]
  have D π : ∑ b ∈ range z.1.n, ∑ d ∈ range 64, eqAtV π b * eqAtV p d * z.1.D [b, d] = ∑ b ∈ range z.1.n, eqAtV p (z.1.digit b) * eqAtV π b :=
    sum_congr rfl fun b m => by simp [(ok.hot _ (mem_range.1 m)).2, (ok.hot _ (mem_range.1 m)).1, mul_comm]
  have all {x} (g : List.Forall₂ (fun s y => let z := Summand.placed.V s r.length; IsLeft z r y ∧ z.Within r.length) ss x) : (∀ y ∈ x, y.points = π) ∧
      (ss.zipWith (fun s y => y.owed s (drawn p z)) x).sum = (x.map (Reduced.coef.V · 0 * ∑ b ∈ range z.1.n, eqAtV p (z.1.digit b) * eqAtV π.flatten b)).sum := by
    clear form each
    induction g with
    | nil => exact ⟨nofun, rfl⟩
    | cons g _ ih =>
      obtain ⟨dims, one, lanes, card⟩ := plain _ (.head _); obtain ⟨u, w⟩ := left_cards ok g.1 g.2 dims lanes card
      have ih := ih fun s m => plain s (.tail _ m)
      exact ⟨List.forall_mem_cons.2 ⟨u, ih.1⟩, congrArg₂ (· + ·) (by simp [Reduced.V.owed, one, drawn, w, u, π]) ih.2⟩
  replace each := each.imp fun _ _ g => And.intro g.1 g.2.1
  rw [D]
  obtain ⟨rfl, none⟩ | rfl := form
  · rw [(all each).2, none]; cases x with | nil => simp [onPages] | cons y _ => simp [onPages, (all each).1 y (.head _)]
  obtain ⟨x, y, rfl⟩ : ∃ u y, x = u ++ [y] := x.eq_nil_or_concat'.resolve_left (by rintro rfl; simpa using each.length_eq)
  have len : ss.length = x.length := by simpa using each.length_eq
  have a := List.forall₂_take ss.length each; have b := List.forall₂_drop ss.length each
  rw [List.take_left, List.take_left' len.symm] at a; rw [List.drop_left, List.drop_left' len.symm] at b
  obtain ⟨u, w⟩ := left_cards ok (List.forall₂_cons.1 b).1.1 (List.forall₂_cons.1 b).1.2 (by simp [double, stacked]) rfl rfl
  rw [List.zipWith_append len, List.sum_append, (all a).2, show (x ++ [y]).head!.points = π by cases x; exacts [u, (all a).1 _ (.head _)]]
  simp [Reduced.V.owed, show (double z.1.n).unknown = [([0, 1], 1), ([0, 1], 1)] from rfl, sum_range_succ, drawn, w, u, π, add_assoc]
/-- Terms on pages, whose weights are owed at points. -/
def due (qs : Array Queries.V) (l : List (QueryTerm.V × List CoinV)) : F := (l.map fun z => read (z.1.unpaged qs[z.1.stage]!) fun _ => eqAtV z.2).sum
def Due (qs : Array Queries.V) (l : List (QueryTerm.V × List CoinV)) : Prop := ∃ π : ℕ → List CoinV,
  ∀ z ∈ l, z.1.stage < qs.size ∧ z.1.Fits qs[z.1.stage]! ∧ z.1.paged.isSome ∧ z.2 = π z.1.stage
abbrev moving (ss : List Summand.V) (Y : ℕ → ℕ → Values) : StateT Oracles.V V Outcome.V :=
  StateT.lift (V.ghost (shown Y)) >>= fun _ => move.V ss none false 1
/-- **The equations of the closing.** -/
theorem closeTerms_eq {qs : Array Queries.V} {ds : List QueryTerm.V} (k) (hq : ∀ q ∈ qs, q.Ok)
    (hd : ∀ x ∈ ds, x.stage < qs.size ∧ x.Fits qs[x.stage]!) : ∃ (P : Prop) (S : _) (S' : _ → _) (Y : _) (Y' : _ → _) (K : _ → _ → F) (R : _ → _ → _),
    closeTerms.V qs ds k = (StateT.lift (V.require P) >>= fun _ => moving S Y >>= fun o => moving (S' o) (Y' o) >>= fun o' =>
      StateT.lift (V.addKnown (K o o')) >>= fun _ => pure (R o o')) ∧
    valueAll S Y = (ds.map fun x => x.val qs[x.stage]!).sum ∧ (P → ∀ o, Moved S o.point o.left → owedAll S Y o.left = valueAll (S' o) (Y' o)) ∧
    (P → ∀ o (o' : Outcome.V), Due qs (R o o') ∧ (Moved (S' o) o'.point o'.left → owedAll (S' o) (Y' o) o'.left = due qs (R o o') + K o o')) := by
  have perm := List.sortBy_perm ds fun x y => decide (QueryTerm.room.V x ≥ QueryTerm.room.V y)
  unfold closeTerms.V
  generalize ds.sortBy _ = l at perm ⊢
  simp only [← perm.mem_iff, ← perm.all_eq, ← (perm.map _).sum_eq] at hd ⊢
  have ok x (m : x ∈ l) : qs[x.stage]!.Ok := hq _ (by simp [(hd x m).1])
  have inside x (m : x ∈ l) i h := have u := unpaged_inside (ok x m) (hd x m).2 i h; And.intro u.2 ((ok x m).hot _ u.1).1
  obtain ⟨T, e, shape, hT⟩ := stack_eq qs l fun x m => (ok x m).g
  choose ss hss plain value using summands_eq
  choose v hv val using drawsAt_eq
  let weighed (o : Outcome.V) := l.zipWith (fun x first => ({ x with weight := fun i => x.weight i * KL.clip (tops [(firsts l).getLast!]) (onFirst fun row =>
    onNone (Reduced.coef.V o.left.head! 0 * Reduced.eq.V o.left.head! 0 row)) [first + x.row i] } : QueryTerm.V)) (firsts l)
  have as o : weighed o = (l.zip (firsts l)).map _ := List.map_uncurry_zip_eq_zipWith.symm
  have fits o x (m : x ∈ weighed o) : (x.stage < qs.size ∧ (l.all (k ≤ ·.stage) → k ≤ x.stage)) ∧ x.Fits qs[x.stage]! := by
    obtain ⟨z, u, rfl⟩ := List.mem_map.1 (as o ▸ m); have m := (List.of_mem_zip u).1
    exact ⟨⟨(hd _ m).1, fun P => of_decide_eq_true (List.all_eq_true.1 P z.1 m)⟩, (hd _ m).2.1, (hd _ m).2.2⟩
  let stages := qs.toList.zipIdx.drop k
  have stage z (m : z ∈ stages) : qs[z.2]! = z.1 ∧ z.1.Ok := by
    have := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_mem_drop m)
    exact ⟨by rw [Array.getElem?_toList] at this; rw [getElem!_def, this], hq _ (Array.mem_toList_iff.1 (List.mem_of_getElem? this))⟩
  have keys : stages.map (·.2) = List.range' k (qs.size - k) := by simp [stages]
  have own {o p z} (m : z ∈ stages) x (u : x ∈ ((weighed o).filter p).filter (·.stage = z.2)) : x.stage = z.2 ∧ x.Fits z.1 ∧ p x := by
    obtain ⟨u, t⟩ := List.mem_filter.1 u; obtain ⟨u, w⟩ := List.mem_filter.1 u
    exact ⟨of_decide_eq_true t, (stage z m).1 ▸ of_decide_eq_true t ▸ (fits o x u).2, w⟩
  have total (P : l.all (k ≤ ·.stage)) o p (f : QueryTerm.V → F) :
      (stages.map fun z => ((((weighed o).filter p).filter (·.stage = z.2)).map f).sum).sum = (((weighed o).filter p).map f).sum :=
    .trans (by rw [List.map_map]; rfl) (by_key (·.stage) f (keys := stages.map (·.2)) (keys ▸ List.nodup_range') fun x m => by
      have := (fits o x (List.mem_filter.1 m).1).1; have := this.2 P; exact keys ▸ List.mem_range'_1.2 (by omega))
  let paged o := (weighed o).filter (·.paged.isSome)
  let all o : List Closes := stages.map fun z => ((z.1, (paged o).filter (·.stage = z.2)),
    ss z.1 (((weighed o).filter (not ∘ (·.paged.isSome))).filter (·.stage = z.2)) ++ if (paged o).any (·.stage = z.2) then [double z.1.n] else [])
  have none {o n} (h : ¬(paged o).any (·.stage = n)) : (paged o).filter (·.stage = n) = [] := by simpa using h
  let last o (o' : Outcome.V) (n : ℕ) := ((((all o).map (·.2)).map List.length).splitLengths o'.left)[n - k]!.getLast!
  refine ⟨l.all (k ≤ ·.stage), [⟨stacked T.shape, [([0, 1], T)], [([0, 1], 1)], false, .none, false⟩], fun o => ((all o).map (·.2)).flatten,
    fun _ _ => onTables qs (l.zip (firsts l)), fun o => onOffsets (all o) o.left.head!.points[1]!, _, fun o o' => (paged o).map fun x =>
      ({ x with weight := (Reduced.coef.V (last o o' x.stage) 1 * x.weight ·) }, (last o o' x.stage).points.flatten), ?_, ?_, fun P o moved => ?_,
    fun P o o' => ⟨⟨(last o o' · |>.points.flatten), List.forall_mem_map.2 fun x m => ?_⟩, fun moved =>
      (owed_offsets (List.forall_mem_map.2 fun z m => ⟨(stage z m).2, ?_⟩) moved (val _ _)).trans ((add_comm ..).trans (congrArg (· + _) ?_))⟩⟩
  rotate_left 3
  · obtain ⟨m, u⟩ := List.mem_filter.1 m; exact ⟨(fits o x m).1.1, ⟨(fits o x m).2.1, (fits o x m).2.2⟩, u, rfl⟩
  · dsimp only; split; exacts [⟨_, plain _ _, .inr rfl⟩, ⟨_, plain _ _, .inl ⟨List.append_nil _, none ‹_›⟩⟩]
  · refine .trans ?_ ((total P ..).trans (congrArg _ List.map_map.symm))
    refine congrArg _ (List.ext_getElem (by simp) fun i a b => ?_)
    rw [List.length_map] at b; have m := List.getElem_mem b
    have at' : stages[i].2 - k = i := by simp [stages]
    simp only [List.getElem_mapIdx, List.getElem_map]
    rw [onPages_sum (stage _ m).2 fun x u => (own m x u).2.1, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun x u => ?_)
    rw [Function.comp, read_weighed _ x _ (fun _ => _) fun _ => mul_comm ..]
    simp only [(own m x u).1, (stage _ m).1, last, at', read, mul_comm (Reduced.coef.V ..), over_mul, mul_assoc, all]
  · have lift {α} (a : α) : (StateT.lift (pure a) : StateT Oracles.V V α) = pure a := rfl
    simp only [e, hv, V.define, lift, pure_bind, List.partition_eq_filter_filter, hss, List.mapM_pure, bind_assoc, all, last, List.map_map, List.zip_map']
    rfl
  · rw [← map_zip_firsts QueryTerm.room.V l 0]
    refine .trans ?_ ((onTables_sum inside fun r d => T [r, d]).trans (congrArg _ (List.map_congr_left fun z m => over_congr fun i h => ?_))); swap
    · have := inside _ (List.of_mem_zip m).1 i h; simp only [hT _ _ m _ this.1 _ this.2]
      unfold QueryTerm.V.unpaged; cases z.1.paged <;> rfl
    simp only [mul_comm (onTables ..)]; simp [valueAll, Summand.V.value, shape, stacked, overAll, -List.getLast!_eq_getLast?_getD]
  let f (x : QueryTerm.V) := read (x.unpaged qs[x.stage]!) fun _ b => eqAtV o.left.head!.points[1]! (qs[x.stage]!.digit b)
  rw [value_offsets, List.map_map, List.map_congr_left (g := fun z => (((paged o).filter (·.stage = z.2)).map f).sum +
    ((((weighed o).filter (not ∘ (·.paged.isSome))).filter (·.stage = z.2)).map f).sum) fun z m => ?_, List.sum_map_add, total P, total P, ← List.sum_append,
    ← List.map_append, Function.comp_def, ((List.filter_append_perm _ _).map f).sum_eq]; swap
  · have whole := (Dvd.intro_left _ rfl).trans (stage z m).2.whole
    rw [Function.comp, List.map_append, List.sum_append, add_comm, value _ _ whole (fun x u i h => ((own m x u).2.1.inside i h).1)
      (fun b => eqAtV _ (z.1.digit b)) (drawn _ (z.1, _)) rfl]
    refine congrArg₂ _ ?_ (congrArg _ (List.map_congr_left fun x u => ?_))
    · rw [List.map_congr_left (f := f) fun x u => by simp only [f, (own m x u).1, (stage z m).1]; rfl, ← onPages_sum (stage z m).2 fun x u => (own m x u).2.1]
      split; swap; · rw [none ‹_›]; simp [onPages]
      simp [← by_cards whole, Summand.V.value, double, stacked, overAll, prod_range_succ, drawn, byCard, mul_comm, paged]
    · simp [f, QueryTerm.V.unpaged, show x.paged = .none by simpa using (own m x u).2.2, (own m x u).1, (stage z m).1]
  obtain ⟨point, left, _⟩ := o
  obtain _ | ⟨⟨g, within, -⟩, ⟨⟩⟩ := moved.left
  have dims : stacked T.shape = [⟨(firsts l).getLast!, 6⟩, ⟨64, 0⟩] := by rw [shape]; rfl
  obtain ⟨⟨points, -⟩, -, w⟩ := left_two g within dims rfl
  rw [owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, List.getElem!_cons_zero, owed_two dims rfl, onTables_sum inside, as, List.map_map]
  refine congrArg _ (List.map_congr_left fun z m => ?_)
  simp only [Function.comp, f, Function.uncurry]
  rw [read_weighed _ z.1 _ (fun r => KL.clip _ _ [z.2 + r]) fun _ => rfl]
  refine over_congr fun i h => ?_
  have := inside _ (List.of_mem_zip m).1 i h
  simp only [clip_one (row_lt m this.1), w _ this.2, List.head!_cons, points, List.getElem!_cons_succ, List.getElem!_cons_zero]
end Readable.Direct.Deferred
