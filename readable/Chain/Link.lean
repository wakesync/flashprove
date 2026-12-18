-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The term on e comes down to the held tables. -/
import Chain.Join
import Chain.Ways
import Direct.Descent
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open Finset Direct
open Model hiding heads
open Bfloat (heads source coordinates)
local notation "𝔽" => Direct.F
theorem chunks_all {α} (n) (l : List α) : (l.toChunks n).flatten = l ∧ [] ∉ l.toChunks n := by
  have go (l : List α) : ∀ x y, let z := List.toChunks.go n l x y
      z.flatten = y.toList.flatten ++ (x.toList ++ l) ∧ (x.toList ≠ [] → [] ∉ y.toList → [] ∉ z) := by
    induction l with
    | nil => simp +contextual [List.toChunks.go]
    | cons a l ih =>
      intro x y; simp only [List.toChunks.go]
      split <;> exact ⟨(ih ..).1.trans (by simp), fun u v => (ih ..).2 (by simp) (by simp_all)⟩
  obtain _ | ⟨a, l⟩ := l; · simp [List.toChunks]
  cases n; · simp [List.toChunks]
  exact ⟨(go ..).1, (go ..).2 (by simp) (by simp)⟩
theorem pairs_at {α β} [Inhabited α] [Inhabited β] (u v : α → β) : ∀ (l : List α), let z := l.flatMap fun x => [u x, v x]
    z.length = l.length * 2 ∧ ∀ i < l.length, z[2 * i]! = u l[i]! ∧ z[2 * i + 1]! = v l[i]!
  | [] => by simp
  | a :: l => ⟨by simp [(pairs_at u v l).1, -List.length_flatMap, add_mul], Nat.forall_lt_succ_left.2 ⟨⟨rfl, rfl⟩, (pairs_at u v l).2⟩⟩
theorem all_at {is ns : List ℕ} (h : is.length = ns.length) : (List.range ns.length).map (is[·]!) = is :=
  List.ext_getElem (by simp [h]) fun _ _ k => by simp [k]
theorem stacked_sizes (l) : (stacked l).map (·.size) = l := List.ext_getElem (by simp [stacked]) (by simp [stacked])
variable [Setting]
theorem sum_at {α : Type} [Inhabited α] (l : List α) (u : α → 𝔽) : (l.map u).sum = ∑ i ∈ range l.length, u l[i]! :=
  (congrArg _ (List.ext_getElem (by simp) (by simp))).trans (Sumcheck.sum_mapIdx l fun _ => u)
/-- The weights on axes of these sizes are ρ. -/
def Weighed (ns : List ℕ) (ρ : ℕ → ℕ → 𝔽) (u : Reduced.V) : Prop :=
  u.weights.map (·.shape) = ns.map ([·]) ∧ ∀ a < ns.length, ∀ i < ns[a]!, Reduced.eq.V u a i = ρ a i
theorem moved_weighed {ss r left ns} (h : Sumcheck.Moved ss r left) (all : ∀ x ∈ ss, x.dims = stacked ns ∧ x.byCard ∧ x.lanes = none) :
    left.length = ss.length ∧ ∃ ρ, ∀ i < ss.length, Weighed ns ρ left[i]! := by
  let ds := (stacked ns).modifyHead fun d => { d with first := r.length - log2 d.size }
  have sizes : ds.map (·.size) = ns := .trans (by unfold ds; cases stacked ns <;> rfl) (stacked_sizes ns)
  have len := h.left.length_eq
  refine ⟨len.symm, fun a => Sumcheck.eqOn (Sumcheck.pointOf r) ds[a]!.first (log2 ds[a]!.size), fun i lt => ?_⟩
  obtain ⟨a, b, c⟩ := all _ (List.getElem_mem lt); have k := (h.left.get lt (len ▸ lt)).1
  have w := k.weights; have l := k.length
  simp only [Summand.placed.V, List.get_eq_getElem, a, b, c, if_true, Summand.V.weight, Summand.V.eq, reduceCtorEq, if_false] at w l
  rw [getElem!_pos left i (len ▸ lt), ← sizes]
  change ∀ a < ds.length, _ = [ds[a]!.size] ∧ ∀ i < ds[a]!.size, _ at w; change _ = ds.length at l
  refine ⟨List.ext_getElem (by simpa using l) fun j p q => ?_, fun j p n q => ?_⟩ <;> rw [List.length_map] at p
  exacts [by simpa [p, l ▸ p] using (w j (l ▸ p)).1, (w j p).2 n (by simpa [p] using q)]
variable {ns cs : List ℕ} {ρ s s' u v}
theorem Weighed.later (h : Weighed (ns ++ cs) ρ s) (g : Weighed (ns ++ cs) ρ s') {i} (b : InBox i cs) :
    i.mapIdx (Reduced.eq.V s <| ns.length + ·) = (s'.weights.drop ns.length).zipWith (· [·]) i := by
  have l := congrArg List.length g.1; have e := b.length_eq
  refine List.ext_getElem (by simp at l ⊢; omega) fun j p q => ?_
  have lt : j < cs.length := by simpa [e] using p
  have k : i[j] < (ns ++ cs)[ns.length + j]! := by simpa [lt] using b.get (e ▸ lt) lt
  rw [List.getElem_mapIdx, h.2 _ (by simpa) _ k, ← g.2 _ (by simpa) _ k]
  simp [Reduced.eq.V, show ns.length + j < s'.weights.length by simp at l; omega]
theorem Weighed.drop (h : Weighed (ns ++ cs) ρ s) : (s.weights.drop ns.length).map (·.shape) = cs.map ([·]) := by simp [List.map_drop, h.1]
theorem under_all (y : Values) : overAll ((List.range ns.length).map ((stacked ns)[·]!.size)) (fun is => ((List.range ns.length).zipWith (Reduced.eq.V s) is).prod * y is) =
    overAll ns fun is => (is.mapIdx (Reduced.eq.V s)).prod * y is := by
  rw [show List.map _ _ = ns from List.ext_getElem (by simp) fun j p _ => by simp [stacked, *]]
  exact Sumcheck.overAll_length _ fun is e => congrArg (List.prod · * _) (List.ext_getElem (by simp [e]) (by simp))
variable [M : Far] (f : Framed) (x : OnPairs.V) (q : Region.V × ℕ) (θ : Tabs 𝔽) {y : LeafV}
local notation "rowSizes" => M.cards :: M.slots :: strips :: sizes (source :: coordinates)
local notation "codeSizes" o:max => ranks o ++ [8, 16]
def Table (eq : List ArrV) (s : Reduced.V) (y : LeafV) : Prop := y.shape = codeSizes true ∧ ∀ i, InBox i y.shape → y i = atCode (fun b e u v =>
  Reduced.coef.V s 1 * overCodes false fun a d h l => eqCode eq a d h l * linkAt (downs * a + d + (downs * b + e)) (16 * h + l) (16 * u + v)) i
include f
theorem rows_total : overRows.V.total (x.onRows q) θ = x.scores (q.1.bits θ) q.2 := by
  rw [scores_eq f, Summand.V.total, overRows.V, stacked_sizes]
  refine (Sumcheck.overAll_length _ fun is e => ?_).trans (overAll_rows (fun i => x.onRows q 0 θ i * x.onRows q 1 θ i) _ fun z s c m i _ => ?_)
  · simp only [List.replicate, List.mapIdx_cons, all_at e]; simp
  · exact (congrArg₂ _ (byStrip_at x _ _ m i).1 (byStrip_at x _ _ m i).2).trans (atCode_mul ..)
theorem rows_rest (h : Weighed (rowSizes ++ codeSizes false) ρ s) (g : Weighed (rowSizes ++ codeSizes false) ρ s') (t : Table (s'.weights.drop 8) s y) :
    overRows.V.rest s (x.onRows q) θ = (joinedAt x (q.1.bits θ) q.2 s s s)[1]! +
      ((overKeys.V y)[0]!.total (x.onKeys q.1 s 0) θ + (overKeys.V y)[1]!.total (x.onKeys q.1 s 1) θ) := by
  have tail {is ns : List ℕ} (e : is.length = List.length ns) : (List.range ns.length).tail.map (is[·]!) = is.tail := by rw [List.map_tail, all_at e]
  simp only [Summand.V.rest, overRows.V, List.replicate, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil, under_all, add_zero]
  refine congrArg₂ _ (congrArg _ (over_byStrip x _ _ s h.drop (fun _ => h.later h) false))
    ((congrArg _ (over_byStrip x _ _ s g.drop (fun _ => h.later g) true)).trans ((keys_eq ..).trans ?_))
  refine (congrArg₂ _ (over_byCard f x _ s _ (y ·.tail) 1 _ fun c _ i b => (t.2 i (t.1 ▸ b)).trans (one_mul _).symm)
    (over_byCard f x _ s _ (fun i => (q.1.bits θ).far i[0]! * y i.tail) _ _ fun c _ i b => congrArg _ (t.2 i (t.1 ▸ b)))).symm.trans ?_
  rw [← t.1]
  simp only [Summand.V.total, overKeys.V, List.map, List.getElem!_cons_zero, List.getElem!_cons_succ, stacked_sizes]
  congr 1 <;> refine Sumcheck.overAll_length _ fun is e => ?_ <;> simp only [List.mapIdx_cons, all_at e, tail e] <;> simp [OnPairs.V.onKeys]
  ring
theorem keys_rest (h : Weighed ([M.cards] ++ codeSizes true) ρ u) (g : Weighed ([M.cards] ++ codeSizes true) ρ v) (t : y.shape = codeSizes true) :
    (overKeys.V y)[0]!.rest u (x.onKeys q.1 s 0) θ + (overKeys.V y)[1]!.rest v (x.onKeys q.1 s 1) θ =
      (joinedAt x (q.1.bits θ) q.2 s u v)[0]! + (joinedAt x (q.1.bits θ) q.2 s u v)[2]! := by
  have k {v} (g : Weighed ([M.cards] ++ codeSizes true) ρ v) (p) := over_byCard f x (q.1.bits θ) s p (fun i => (i.mapIdx (Reduced.eq.V v)).prod)
    (Reduced.eq.V u 0) (eqCode u.weights.tail) fun c lt i b => by
      rw [← eqCode_eq (List.drop_one ▸ h.drop) b, ← List.drop_one, h.2 0 (by simp) c lt, ← g.2 0 (by simp) c lt]
      rw [List.mapIdx_cons, List.prod_cons]; exact congrArg _ (congrArg _ (by simpa [add_comm] using g.later h b))
  simp only [Summand.V.rest, overKeys.V, List.map, List.getElem!_cons_zero, List.getElem!_cons_succ, List.mapIdx_cons, List.mapIdx_nil, List.sum_cons,
    List.sum_nil, under_all, add_zero, t, OnPairs.V.onKeys, if_true, k h, k g, joinedAt, ← add_assoc, mul_sum (range _), ← sum_add_distrib]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => by simp [Reduced.coef.V]; ring) (by simp [stacked, mul_sum, Reduced.coef.V]; simp only [mul_comm, mul_left_comm, mul_assoc])
variable [Walk] {I : Order} (Φ : Floor I False) (Ψ : Moves I) {x} {rs : List (Region.V × ℕ)} (fine : ∀ q ∈ rs, q.1.Fine)
include Φ Ψ fine
attribute [local irreducible] joinedAt Region.join.V Summand.V.total Summand.V.rest in
theorem adds_joinFew {C} (c : C.Fine) (ne : rs ≠ []) : Adds I (joinFew.V x C rs) fun θ => (rs.map fun q => x.term (q.1.bits θ) q.2).sum := fun d w r h => by
  have move {w} {r : Rider} {ss y} (p) (s : StandsOn I d w fun θ => r θ + ∑ i ∈ range ss.length, ss[i]!.total (y i) θ) {ns} (all) {k : Outcome.V → FV Unit} {Q}
      (g : ∀ z w ρ, z.left.length = ss.length → (∀ i < ss.length, Weighed ns ρ z.left[i]!) →
        StandsOn I d w (fun θ => r θ + ∑ i ∈ range ss.length, ss[i]!.rest z.left[i]! (y i) θ) → Goes (k z) d w Q) :
      Goes (StateT.lift (fromP (V.operands y)) >>= fun _ => StateT.lift (fromO (move.V ss none false 1)) >>= k) d w Q :=
    .bind (.lift (Walk.mono (Ψ (r := fun θ => r θ + d.owed θ) p (same_rider s.2.2 fun θ => by rw [totals, Sumcheck.sum_mapIdx, add_right_comm])) fun _ _ m =>
      .bind (.lift (Walk.mono m fun z w ⟨a, b⟩ => let ⟨len, ρ, e⟩ := moved_weighed a all; g z w ρ len e ⟨s.1, s.2.1, same_rider b fun θ => by
        rw [rests, Sumcheck.sum_mapIdx, add_right_comm, List.length_zip, len, min_self]
        exact congrArg (_ + · + _) (sum_congr rfl fun i m => by have := mem_range.1 m; simp [*])⟩))))
  let J θ (i : ℕ) := joinedAt x (rs[i]!.1.bits θ) rs[i]!.2; let n := rs.length
  have one i (m : i ∈ range n) : (rs.map fun _ => overRows.V)[i]! = overRows.V := by simp [show i < rs.length from mem_range.1 m]
  refine move (r := fun θ => r θ + ∑ i ∈ range n, x.others (rs[i]!.1.bits θ) rs[i]!.2) (by simp [overRows.V]) (h.congr fun θ => ?_)
    (ns := rowSizes ++ codeSizes false) (by simp [overRows.V]) fun z w ρ len e s => ?_
  · rw [List.length_map, add_assoc, ← sum_add_distrib]
    exact congrArg _ ((sum_at ..).trans (sum_congr rfl fun i m => by rw [one i m, rows_total f, add_comm]; rfl))
  rw [List.length_map] at len e s
  have top : Weighed (rowSizes ++ codeSizes false) ρ z.left.head! := by have := e 0 (List.length_pos_iff.2 ne); revert this; cases z.left <;> exact id
  refine .bind (Φ.make (makes_tableAt top.drop) s fun table w t s => ?_)
  have all : ∀ l : List Reduced.V, Makes (l.flatMapM fun s => table (Reduced.coef.V s 1) >>= fun y => pure (overKeys.V y)) fun ss =>
      ∃ ys, List.Forall₂ (Table (z.left.head!.weights.drop 8)) l ys ∧ ss = ys.flatMap overKeys.V := fun l => by
    induction l with
    | nil => exact .pure ⟨[], .nil, rfl⟩
    | cons a l ih => rw [List.flatMapM_cons, bind_assoc]; exact (t _).bind fun y u => ih.bind fun _ ⟨ys, v, e⟩ => .pure ⟨y :: ys, .cons u v, e ▸ rfl⟩
  refine .bind (Φ.make (all _) s ?_); rintro _ w ⟨ys, t, rfl⟩ s
  have ly : ys.length = n := t.length_eq.symm.trans len
  have two := ly ▸ pairs_at (fun y => (overKeys.V y)[0]!) (fun y => (overKeys.V y)[1]!) ys
  change (ys.flatMap overKeys.V).length = _ ∧ ∀ i < n, (ys.flatMap overKeys.V)[_]! = _ ∧ (ys.flatMap overKeys.V)[_]! = _ at two
  have tab i (lt : i < n) : Table (z.left.head!.weights.drop 8) z.left[i]! ys[i]! := by
    rw [getElem!_pos _ i (len ▸ lt), getElem!_pos ys i (ly ▸ lt)]; exact t.get (len ▸ lt) (ly ▸ lt)
  have cut i : 2 * i / 2 = i ∧ 2 * i % 2 = 0 ∧ (2 * i + 1) / 2 = i ∧ (2 * i + 1) % 2 = 1 := by omega
  refine move (r := fun θ => r θ + ∑ i ∈ range n, (x.others (rs[i]!.1.bits θ) rs[i]!.2 + (J θ i z.left[i]! z.left[i]! z.left[i]!)[1]!)) (List.forall_mem_flatMap.2 (by simp [overKeys.V]))
    (s.congr fun θ => ?_) (ns := [M.cards] ++ codeSizes true) (List.forall_mem_flatMap.2 fun y m => ?_) fun k w ρ _ e' s => ?_
  · simp only [two.1, n, sum_digits, sum_range_succ, sum_range_zero, zero_add, add_zero, cut, add_assoc, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i m => by
      have lt := mem_range.1 m; rw [one i m, rows_rest f _ _ _ (e i lt) top (tab i lt), (two.2 i lt).1, (two.2 i lt).2])
  · obtain ⟨_, -, u⟩ := forall₂_right_mem t m; simp [overKeys.V, u.1]
  rw [two.1] at e' s
  refine (Adds.forIn (fun i θ => ∑ j ∈ range 5, (J θ i z.left[i]! k.left[2 * i]! k.left[2 * i + 1]!)[j]!) (fun i m d w r s => ?_) d w r (s.congr fun θ => ?_)).then
    fun _ _ _ q => .pure q
  · have lt := List.mem_range.1 m
    refine .bind (Φ.make (makes_join f c x (fine _ (by simp [lt])) (e i lt).drop (List.drop_one ▸ (e' (2 * i) (by omega)).drop :)) s fun l w ⟨five, k⟩ s => ?_)
    refine (Adds.forIn (fun a θ => owed θ (whole a)) (fun a m d w r s => ?_) d w r (s.congr fun θ => ?_)).then fun _ _ _ q => .pure ⟨rfl, q⟩
    · obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m
      exact (adds_addTerms Φ (getElem!_pos l j lt ▸ (k j (five ▸ lt)).1) d w r s).then fun _ _ _ q => .pure ⟨rfl, q⟩
    · beta_reduce; rw [sum_at, five]; exact congrArg _ (sum_congr rfl fun j m => ((k j (mem_range.1 m)).2 θ).symm)
  · simp only [sum_digits, sum_range_succ, sum_range_zero, zero_add, add_zero, cut, add_assoc, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i m => ?_); have lt := mem_range.1 m
    rw [(two.2 i lt).1, (two.2 i lt).2, keys_rest f _ _ _ (e' _ (by omega)) (e' _ (by omega)) (tab i lt).1]
    simp only [J, joinedAt, OnPairs.V.others, List.getElem!_cons_zero, List.getElem!_cons_succ]; ring
/-- **The link**, second part. -/
theorem goes_joinLayers {d w} {r : Rider} (h : StandsOn I d w fun θ => r θ + (rs.map fun q => x.term (q.1.bits θ) q.2).sum) :
    Goes (joinLayers.V x rs) d w fun _ d' w' =>
      Descent.V.Near { d with ways := List.mapM readStates.V } d' ∧ StandsOn I d' w' r ∧ d'.shared = [] := by
  refine .bind (.modifyGet (.bind (Φ.make (makes_seen f) (stands_ways keeps_readStates h) fun C w c s => ?_)))
  generalize Descent.V.mk .. = d at s ⊢; clear h
  obtain ⟨all, ne⟩ := chunks_all (if isTotal then 1 else 4) rs
  generalize rs.toChunks _ = l at all ne; subst all
  let T (l : List (List (Region.V × ℕ) × ℕ)) θ := ((l.flatMap (·.1)).map fun q => x.term (q.1.bits θ) q.2).sum
  have e : l.zipIdx.flatMap (·.1) = l.flatten := by rw [List.flatMap_def, List.zipIdx_map_fst]
  refine .bind (Goes.forIn (fun done _ d' w => d.Near d' ∧ StandsOn I d' w fun θ => r θ + T l.zipIdx θ - T done θ)
    ⟨.refl, s.congr (by simp [T, e])⟩ (fun done a rest _ d₁ w u ⟨k, s⟩ => ?_) fun _ d₁ w ⟨k, s⟩ => .modifyGet
      ⟨k.like ⟨_, _, _, _, rfl⟩, ⟨{ s.1 with shared := nofun }, { s.2.1 with }, Φ.forget (same_rider s.2.2 (by simp [Descent.V.owed]))⟩, rfl⟩)
  have m : a.1 ∈ l := List.fst_mem_of_mem_zipIdx (k := 0) (by rw [u]; simp)
  have few := adds_joinFew (x := x) f Φ Ψ (fun q n => fine q (List.mem_flatten_of_mem m n)) c (ne <| · ▸ m)
  replace s := s.congr (r' := fun θ => r θ + T l.zipIdx θ - T (done ++ [a]) θ + (a.1.map fun q => x.term (q.1.bits θ) q.2).sum) (by simp [T]; intros; ring)
  exact .ite (fun _ => (goes_descend_nil Φ s).then fun _ _ _ q => (few _ _ _ q.2.1).then fun _ _ _ z => .pure ⟨(k.trans q.1).like z.1, z.2⟩)
    fun _ => (few _ _ _ s).then fun _ _ _ z => .pure ⟨k.like z.1, z.2⟩
end Readable.Chain
