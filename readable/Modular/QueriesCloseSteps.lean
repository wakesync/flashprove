-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The closing as two moves, with what each takes and leaves. -/
import Modular.QueriesCloseParts
import Modular.Move
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod.Deferred
open Finset Sumcheck
variable [Setting] {r p : List CoinV} {s : Summand.V} {y : Reduced.V} {a b : Dim} {l : List (Queries.V × List Summand.V)}
local notation "c" => Setting.parameters.cards
theorem one_min : (1 : Direct.F).valMinAbs = 1 := by simpa using ZMod.valMinAbs_natCast_of_le_half (n := prime) (a := 1) (by decide)
theorem left_two {κ} (h : IsLeft κ s r y) (w : s.Within r.length) (e : s.dims = [a, b]) (lanes : s.lanes = none) :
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
      ((l.flatMap fun z => z.2.map (·, z)).zipWith (fun z => f z.1 (byCard fun b => eqAtV p (z.2.1.digit b))) left).sum := by
  have e : (l.map (·.2)).flatten = (l.flatMap fun z => z.2.map (·, z)).map (·.1) := by simp [Function.comp_def, List.flatMap]
  rw [e, List.length_map] at h ⊢; rw [← sum_at h]
  exact sum_congr rfl fun n m => by rw [getElem!_pos (List.map ..) n (by simpa using m), List.getElem_map, ← getElem!_pos]; rfl
theorem value_offsets : valueAll (l.map (·.2)).flatten (onOffsets l p) =
    (l.map fun z => (z.2.map (·.value (byCard fun b => eqAtV p (z.1.digit b)))).sum).sum := by
  rw [valueAll, by_summand (left := l.flatMap fun z => z.2.map (·, z)) (by simp [List.length_flatMap, Function.comp_def]) fun s Y _ => s.value Y, List.zipWith_self]
  induction l <;> simp [Function.comp_def, *]
theorem owed_offsets {left κ} (h : ∀ z ∈ l, z.1.Ok ∧ ∀ s ∈ z.2, Plain z.1.n s) (moved : Moved κ (l.map (·.2)).flatten r left) {v : LeafV} :
    let second := ((l.map (·.2)).map List.length).splitLengths left; let all := (l.map (·.1)).zip second
    (∀ i (h : i < all.length), v [i] = ∑ b ∈ range all[i].1.n, ∑ d ∈ range 64,
      eqAtV all[i].2.head!.points.flatten b * eqAtV p d * LeafV.of all[i].1.D [b, d]) →
    owedAll (l.map (·.2)).flatten (onOffsets l p) left = (second.mapIdx fun i x => (x.map (Reduced.coef.V · 0 * v [i])).sum).sum := by
  intro second all hv
  obtain ⟨each, e⟩ := grouped (·.2) (fun z s (y : Reduced.V) => y.owed s (byCard fun b => eqAtV p (z.1.digit b))) l moved.left
  rw [owedAll, by_summand moved.left.length_eq fun s Y y => y.owed s Y, e]
  have len : l.length = second.length := each.length_eq
  refine congrArg _ (List.ext_getElem (by simp [second]) fun i a b => ?_)
  rw [List.length_mapIdx] at b
  have each := each.get (len ▸ b) b
  obtain ⟨ok, plain⟩ := h _ (List.getElem_mem (len ▸ b))
  simp only [List.getElem_zipWith, List.getElem_mapIdx, hv i (by simp [all, len, b]), all, List.getElem_zip, List.getElem_map, List.get_eq_getElem] at each ⊢
  change List.Forall₂ _ _ second[i] at each; change (List.zipWith _ _ second[i]).sum = _
  generalize second[i] = x, l[i].1 = q, l[i].2 = ss at *
  have cards : c = 2 ^ log2 c := by
    obtain ⟨k, -, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 6)).1 (ok.lies.cards ▸ ok.lies.ok.cards); rw [e, log2_pow]
  let π := [Dim.point.V ⟨c, r.length - log2 c⟩ r, Dim.point.V ⟨q.n / c, 0⟩ r]
  replace each : List.Forall₂ (fun s y => y.points = π ∧ y.owed s (byCard fun b => eqAtV p (q.digit b)) = Reduced.coef.V y 0 *
      ∑ b ∈ range q.n, ∑ d ∈ range 64, eqAtV π.flatten b * eqAtV p d * LeafV.of q.D [b, d]) ss x := by
    refine List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 each).imp_right fun g s y m => ?_)
    obtain ⟨dims, one, lanes, card, -⟩ := plain s (List.of_mem_zip m).1
    obtain ⟨⟨points, long⟩, u, w⟩ := left_two (a := ⟨c, r.length - log2 c⟩) (b := ⟨q.n / c, 0⟩) (g m).1 (g m).2.1
      (by simp [Summand.placed.V, dims, card]) (by simp [Summand.placed.V, lanes, card])
    refine ⟨points, (owed_two dims one _).trans ?_⟩
    rw [mul_sum, ← by_cards ((Dvd.intro_left _ rfl).trans ok.whole)]
    refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
    have hk : k < c := mem_range.1 hk
    have lt : c * j + k < q.n := by
      have := KL.Lot.pair_lt (mem_range.1 hj) hk; rwa [Nat.div_mul_cancel ((Dvd.intro_left _ rfl).trans ok.whole), mul_comm] at this
    have split := eqBy_append (·.val 0) (r := Dim.point.V ⟨c, r.length - log2 c⟩ r) (Dim.point.V ⟨q.n / c, 0⟩ r) j (l := k) (by erw [long, ← cards]; exact hk)
    erw [long, ← cards] at split
    rw [u k hk, w j (mem_range.1 hj), show eqAtV π.flatten (c * j + k) = eqAtV _ k * eqAtV _ j by simp only [π, List.flatten_cons, List.flatten_nil, List.append_nil]; exact split]
    simp [(ok.hot _ lt).2, (ok.hot _ lt).1, byCard, LeafV.of, apply_ite ZMod.valMinAbs, one_min]; ring
  have all x₀ (h : x ≠ [] → x₀ = π) : (ss.zipWith (fun s y => y.owed s (byCard fun b => eqAtV p (q.digit b))) x).sum = (x.map (Reduced.coef.V · 0 *
      ∑ b ∈ range q.n, ∑ d ∈ range 64, eqAtV x₀.flatten b * eqAtV p d * LeafV.of q.D [b, d])).sum := by
    clear plain
    induction each with
    | nil => rfl
    | cons g _ ih => rw [List.zipWith_cons_cons, List.sum_cons, ih fun _ => h nofun, g.2, h nofun]; rfl
  exact all _ fun _ => by cases each; contradiction; exact And.left ‹_›
abbrev moving (ss : List Summand.V) (Y : ℕ → ℕ → Values) : StateT Oracles.V V Outcome.V :=
  StateT.lift (V.ghost (shown Y)) >>= fun _ => move.V ss none false 1
/-- **The equations of the closing.** -/
theorem closeTerms_eq {qs : Array Queries.V} {ds : List QueryTerm.V} (k) (hq : ∀ q ∈ qs, q.Ok)
    (hd : ∀ x ∈ ds, x.stage < qs.size ∧ x.Fits qs[x.stage]!) : ∃ (P : Prop) (S : _) (S' : _ → _) (Y : _) (Y' : _ → _) (K : _ → _ → F),
    closeTerms.V qs ds k = (StateT.lift (V.require P) >>= fun _ => moving S Y >>= fun o => moving (S' o) (Y' o) >>= fun o' =>
      StateT.lift (V.addKnown (K o o')) >>= fun _ => pure []) ∧ ((∀ s ∈ S, s.veilsAll = false) ∧ ∀ o, ∀ s ∈ S' o, s.veilsAll = false) ∧
    valueAll S Y = (ds.map fun x => x.val qs[x.stage]!).sum ∧ (P → ∀ o {κ}, Moved κ S o.point o.left → owedAll S Y o.left = valueAll (S' o) (Y' o)) ∧
    ∀ o (o' : Outcome.V) {κ}, Moved κ (S' o) o'.point o'.left → owedAll (S' o) (Y' o) o'.left = K o o' := by
  have perm := List.sortBy_perm ds fun x y => decide (QueryTerm.room.V x ≥ QueryTerm.room.V y)
  unfold closeTerms.V
  generalize ds.sortBy _ = l at perm ⊢
  simp only [← perm.mem_iff, ← perm.all_eq, ← (perm.map _).sum_eq] at hd ⊢
  have ok x (m : x ∈ l) : qs[x.stage]!.Ok := hq _ (by simp [(hd x m).1])
  have inside x (m : x ∈ l) i (h : List.Forall₂ (· < ·) i x.shape) := And.intro ((hd x m).2.inside i h).2 ((ok x m).hot _ ((hd x m).2.inside i h).1).1
  obtain ⟨T, e, shape, hT⟩ := stack_eq qs l fun x m => (ok x m).g
  choose ss hss plain value using summands_eq
  choose v hv val using drawsAt_eq
  let weighed (w : Values) := l.zipWith (fun x first => ({ x with weight := fun i => x.weight i * w [first + x.row i] } : QueryTerm.V)) (firsts l)
  have as w : weighed w = (l.zip (firsts l)).map _ := List.map_uncurry_zip_eq_zipWith.symm
  have flat w : (weighed w).partition (·.paged.isSome) = ([], weighed w) := by
    simp +contextual only [as, List.partition_eq_filter_filter, Prod.mk.injEq, List.filter_eq_nil_iff, List.filter_eq_self, List.forall_mem_map]
    exact ⟨fun z m => by simp [Function.uncurry, (hd _ (List.of_mem_zip m).1).2.plain], fun z m => by simp [Function.uncurry, (hd _ (List.of_mem_zip m).1).2.plain]⟩
  let stages := qs.toList.zipIdx.drop k
  have stage z (m : z ∈ stages) : qs[z.2]! = z.1 ∧ z.1.Ok := by
    have := List.mem_zipIdx_iff_getElem?.1 (List.mem_of_mem_drop m)
    exact ⟨by rw [Array.getElem?_toList] at this; rw [getElem!_def, this], hq _ (Array.mem_toList_iff.1 (List.mem_of_getElem? this))⟩
  let all (o : Outcome.V) := stages.map fun z => (z.1, ss z.1 ((weighed (KL.clip (tops [(firsts l).getLast!]) (onFirst fun row =>
    onNone (Reduced.coef.V o.left.head! 0 * Reduced.eq.V o.left.head! 0 row)))).filter (·.stage = z.2)))
  refine ⟨l.all (k ≤ ·.stage), [⟨stacked T.shape, [([0, 1], T)], [([0, 1], 1)], false, none, false⟩], fun o => ((all o).map (·.2)).flatten,
    fun _ _ => onTables qs (l.zip (firsts l)), fun o => onOffsets (all o) o.left.head!.points[1]!, _, ?_, ⟨by simp, fun o => by
      simpa only [List.forall_mem_flatten, List.forall_mem_map, all] using fun z _ s m => (plain _ _ s m).2.2.2.2⟩, ?_, fun P o _ moved => ?_,
    fun o o' _ moved => owed_offsets (List.forall_mem_map.2 fun z m => ⟨(stage z m).2, plain _ _⟩) moved (val _ _)⟩
  · have lift {α} (a : α) : (StateT.lift (pure a) : StateT Oracles.V V α) = pure a := rfl
    simp only [weighed] at flat
    simp only [e, hv, V.define, ArrV.residue, lift, pure_bind, flat, List.any_nil, hss, List.mapM_pure, List.map_nil, bind_assoc, all, List.map_map, List.zip_map']
    rfl
  · rw [← map_zip_firsts QueryTerm.room.V l 0]
    refine .trans ?_ ((onTables_sum inside fun r d => T [r, d]).trans (congrArg _ (List.map_congr_left fun z m => over_congr fun i h => ?_))); swap
    · have := inside _ (List.of_mem_zip m).1 i h; simp only [hT _ _ m _ this.1 _ this.2]
    simp only [mul_comm (onTables ..)]; simp [valueAll, Summand.V.value, shape, stacked, overAll, -List.getLast!_eq_getLast?_getD]
  obtain ⟨point, left, _⟩ := o
  obtain _ | ⟨⟨g, within, -⟩, ⟨⟩⟩ := moved.left
  have dims : stacked T.shape = [⟨(firsts l).getLast!, 6⟩, ⟨64, 0⟩] := by rw [shape]; rfl
  obtain ⟨⟨points, -⟩, -, w⟩ := left_two g within dims rfl
  rw [value_offsets, List.map_map, List.map_congr_left (g := fun z => _) fun z m => by
    refine (value _ _ ((Dvd.intro_left _ rfl).trans (stage z m).2.whole) (fun x u => ?_) _).trans (congrArg _ (List.map_congr_left
      (g := fun x => read x fun _ b => eqAtV _ (qs[x.stage]!.digit b)) fun x u => by rw [of_decide_eq_true (List.mem_filter.1 u).2, (stage z m).1]))
    obtain ⟨u, t⟩ := List.mem_filter.1 u; obtain ⟨x, u', rfl⟩ := List.mem_map.1 (as _ ▸ u)
    exact fun i h => (stage z m).1 ▸ of_decide_eq_true t ▸ ((hd _ (List.of_mem_zip u').1).2.inside i h).1]
  have keys : stages.map (·.2) = List.range' k (qs.size - k) := by simp [stages]
  refine .trans ?_ (((congrArg _ (List.map_map ..)).symm.trans (by_key _ _ (keys := stages.map (·.2)) (keys ▸ List.nodup_range') ?_))).symm
  · rw [owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, List.getElem!_cons_zero, owed_two dims rfl, onTables_sum inside, as, List.map_map]
    refine congrArg _ (List.map_congr_left fun z m => over_congr fun i h => ?_)
    have := inside _ (List.of_mem_zip m).1 i h
    simp only [Function.uncurry, clip_one (row_lt m this.1), w _ this.2, List.head!_cons, points, List.getElem!_cons_succ, List.getElem!_cons_zero]; ring
  · rw [keys, as]
    refine List.forall_mem_map.2 fun z m => ?_
    have m := (List.of_mem_zip m).1; have := (hd _ m).1; have := of_decide_eq_true (List.all_eq_true.1 P _ m)
    exact List.mem_range'_1.2 ⟨this, show z.1.stage < _ by omega⟩
end Readable.Direct.Mod.Deferred
