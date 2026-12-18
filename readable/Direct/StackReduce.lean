-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step of an opening, for a stack. -/
import Direct.StackClaims
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
open Sumcheck
/-- The step after the second move. -/
def afterMove (i : ℕ) (closing : List Kept.V) (sheet : Sheet) (z : Stack.V) (tied : Bool) (new : List (List (ℕ × Summand.V))) (old : List Summand.V)
    (onLimb onWord : ArrV) (left : List Reduced.V) : StateT Oracles.V V Unit := do
  let promised ← (closing.zip (new.zip ((new.map (·.length)).splitLengths (left.drop old.length)))).mapM fun x => do
    let values ← Sheet.add.V sheet [x.1.rows]
    StateT.lift (V.ghost (Mind.keptValues z · x.1 values left[0]! onLimb onWord))
    let w ← StateT.lift (V.define ⟨[c * x.1.rows], onFirst fun row => onNone ((x.2.1.zip x.2.2).map fun x =>
      ∑ j ∈ range (Arr.size.V x.2.weights[1]!), (if row = x.1.1 + j then 1 else 0) * Reduced.coef.V x.2 0 * Reduced.eq.V x.2 1 j).sum⟩)
    pure (x.1, values, w)
  let onPlace ← StateT.lift (eqArray.V (left[0]!.points.drop 2).reverse.flatten (stackPlaces z))
  let now ← StateT.get
  StateT.lift (V.require (decide (Stack.idle.V now.stack[i]! = true ∧ now.stack[i]!.onFold.isNone = true ∧ now.tie.isSome = tied) = true))
  changeStack.V i fun _ => { z with
    promised, onFold := old.head?.map fun _ f => Reduced.coef.V left[0]! 0 * Reduced.eq.V left[0]! 1 f
    onRun := fun card j => Reduced.eq.V left[0]! 0 card * onPlace [j], onLimb := (onLimb [·]), onWord := (onWord [·]) }
theorem idle_iff {z : Stack.V} : Stack.idle.V z ↔ z.valued = [] ∧ z.promised = [] ∧ z.laid = none ∧ z.share = none ∧ z.tested = false := by
  simp [Stack.idle.V]
theorem quiet_trans {o' o''} (a : Quiet o o') (b : Quiet o' o'') : Quiet o o'' := by unfold Quiet at *; simp only [a, b, and_self]
theorem right_same {z z' : Stack.V} (h : z'.oracle = z.oracle) {tie row} : z'.Right μ tie row ↔ z.Right μ tie row := by simp only [Stack.V.Right, h]

/-- The last move's results, by summand. All have the same point on cards and places. -/
theorem parted_last {z : Stack.V} {old : List ArrV} {new : List (Kept.V × Summands)} {r left} (places : stackPlaces z ≠ 0) (some : (new.map (·.2)).flatten ≠ [])
    (shape : ∀ w ∈ old, w.shape = [c, 2, stackPlaces z]) (rows : ∀ q ∈ new, OnRows z q) (moved : Moved (old.map (Summand.dense.V · 1) ++ (new.map (·.2)).flatten.map (·.2)) r left) :
    ∃ (u : List (ArrV × Reduced.V)) (v : List (Kept.V × List ((ℕ × Summand.V) × Reduced.V))), old = u.map (·.1) ∧ new = v.map (fun x => (x.1, x.2.map (·.1))) ∧
      left = u.map (·.2) ++ (v.map (·.2.map (·.2))).flatten ∧ (∀ x ∈ v, ∀ y ∈ x.2, LeftOf r y.1.2 y.2) ∧
      (∀ x ∈ u, OnAxis r x.2 0 (r.length - log2 c) c ∧ OnAxis r x.2 1 (log2 (stackPlaces z)) 2 ∧ OnAxis r x.2 2 0 (stackPlaces z)) ∧
      OnAxis r left[0]! 0 (r.length - log2 c) c ∧ (left[0]!.points.drop 2).reverse.flatten = coinsAt r 0 (stackPlaces z) := by
  have h := moved.left
  simp only [List.map_flatten, List.map_map, Function.comp_def] at h
  obtain ⟨u, more, rfl, rfl, a, h⟩ := paired h
  obtain ⟨v, rfl, rfl, b⟩ := byParts h
  replace a x m := axes_of (dense_dims (shape _ (List.mem_map_of_mem m))) rfl rfl (a x m).1 (a x m).2.1
  replace b x m y n : LeftOf r _ _ := ⟨(b x m y n).1, (b x m y n).2.1⟩
  refine ⟨u, v, rfl, rfl, rfl, b, fun x m => ⟨(a x m).1, (a x m).2.1, (a x m).2.2.1⟩, ?_⟩
  set left := u.map (·.2) ++ (v.map (·.2.map (·.2))).flatten with hl
  have head : left[0]! ∈ left := by
    rw [getElem!_pos left 0 (List.length_pos_iff.2 (List.append_ne_nil_of_right_ne_nil _ (by simpa using some)))]; exact List.getElem_mem _
  revert head; generalize left[0]! = y; revert y
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x m => ⟨(a x m).1, ?_⟩, List.forall_mem_flatten.2 (List.forall_mem_map.2 fun x m => List.forall_mem_map.2 fun y n => ?_)⟩
  · obtain ⟨_, _, _, e⟩ := List.length_eq_three.1 (a x m).2.2.2
    rw [← (a x m).2.2.1.points, e]; simp
  · obtain ⟨_, -, k⟩ := rows _ (List.mem_map_of_mem m) _ (List.mem_map_of_mem n); have := owed_rowed k places (b x m y n); exact ⟨this.1, this.2.2.1⟩
/-- What it leaves is the worth of the stack with the new weights. -/
theorem worth_last [Decoding] {z : Stack.V} {L W : ArrV} {r} {u : List (ArrV × Reduced.V)} {v : List (Kept.V × List ((ℕ × Summand.V) × Reduced.V))} {onRun out} (places : stackPlaces z ≠ 0)
    (few : u.length ≤ 1) (shape : ∀ x ∈ u, x.1.shape = [c, 2, stackPlaces z]) (rows : ∀ x ∈ v, OnRows z (x.1, x.2.map (·.1))) (b : ∀ x ∈ v, ∀ y ∈ x.2, LeftOf r y.1.2 y.2)
    (a : ∀ x ∈ u, OnAxis r x.2 0 (r.length - log2 c) c ∧ OnAxis r x.2 1 (log2 (stackPlaces z)) 2 ∧ OnAxis r x.2 2 0 (stackPlaces z))
    (run : ∀ card < c, ∀ j < stackPlaces z, onRun card j = eqAtV (coinsAt r (r.length - log2 c) c) card * eqAtV (coinsAt r 0 (stackPlaces z)) j)
    (each : List.Forall₂ (fun x (q : Kept.V × SecretV × LeafV) => q.1 = x.1 ∧ ∀ row < c * x.1.rows, q.2.2 [row] = (x.2.map fun y => ∑ j ∈ range (Arr.size.V y.2.weights[1]!),
      (if row = y.1.1 + j then 1 else 0) * Reduced.coef.V y.2 0 * Reduced.eq.V y.2 1 j).sum) v out) :
    let left := u.map (·.2) ++ (v.map (·.2.map (·.2))).flatten
    let P := (u.map (·.1)).map (fun w => (Summand.dense.V w 1, foldPlaces z (L [·]) (W [·]))) ++ rowPairs z L W (v.map fun x => (x.1, x.2.map (·.1)))
    Stack.V.worth { z with
      promised := out, onFold := (u.map (Summand.dense.V ·.1 1)).head?.map fun _ f => Reduced.coef.V left[0]! 0 * Reduced.eq.V left[0]! 1 f
      onRun, onLimb := (L [·]), onWord := (W [·]) } = owedAll (P.map (·.1)) (operandsOf P) left := by
  intro left P
  have owed := owed_pairs (u.map (fun x => ((Summand.dense.V x.1 1, foldPlaces z (L [·]) (W [·])), x.2)) ++
    v.flatMap fun x => x.2.map fun y => ((y.1.2, onRow (runsOf z L W x.1) y.1), y.2))
  simp only [P, left, rowPairs, List.map_append, List.map_map, Function.comp_def, List.sum_append, List.flatMap_def, List.map_flatten, List.sum_flatten] at owed ⊢
  rw [owed]; generalize hz : Stack.V.mk .. = z'
  have pz : stackPlaces z = stackPlaces z' := hz ▸ rfl
  refine congrArg₂ (· + ·) ?_ ?_
  · obtain _ | ⟨x, _ | _⟩ := u; · subst hz; rfl
    · have := owed_foldPlaces (z := z') (y := x.2) (Y := fun _ => _) (pz ▸ shape x (by simp)) rfl fun card d j e => by
        subst hz; rw [(a x (by simp)).1.eq _ d, (a x (by simp)).2.2.eq _ e]; exact run _ d _ e
      subst hz; exact this.symm.trans (by simp; rfl)
    · simp at few
  · rw [show z'.promised = out from hz ▸ rfl]
    refine congrArg _ (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_iff_zip.2 ⟨each.length_eq.symm, ?_⟩)))
    intro y x m
    have m := List.mem_map_of_mem (f := Prod.swap) m; rw [List.zip_swap] at m
    obtain ⟨d, e⟩ := (List.forall₂_iff_zip.1 each).2 m; have m := (List.of_mem_zip m).1
    subst hz; rw [d]; exact owed_onRows (rows x m) (b x m) places run e
theorem steps_afterMove {i} {z : Stack.V} {onLimb onWord : ArrV} {old : List ArrV} {new : List (Kept.V × Summands)} (fine : o.Fine μ s)
    (mine : z.Fine μ o.tie s) (idle : Stack.idle.V z) (rows : z.oracle.rows ≠ 0) (places : stackPlaces z ≠ 0)
    (same : (z.oracle, z.width, z.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs))
    (few : old.length ≤ 1) (fold : z.blocks ≠ [] → old ≠ []) (some : (new.map (·.2)).flatten ≠ [])
    (shape : ∀ w ∈ old, w.shape = [c, 2, stackPlaces z] ∧ Sumcheck.Lively (Summand.dense.V w 1)) (shape' : ∀ q ∈ new, OnRows z q)
    (limb : ∃ l < z.limbs, onLimb [l] ≠ 0) (word : ∃ e < z.width, onWord [e] ≠ 0) :
    Sumcheck.Steps (old.map (Summand.dense.V · 1) ++ (new.map (·.2)).flatten.map (·.2), afterMove i (new.map (·.1)) sheet z o.tie.isSome (new.map (·.2))
      (old.map (Summand.dense.V · 1)) onLimb onWord) (operandsOf (old.map (fun w => (Summand.dense.V w 1, foldPlaces z (onLimb [·]) (onWord [·]))) ++
      rowPairs z onLimb onWord new)) (old ≠ []) μ o s := by
  refine ⟨fun a => ?_, fun μ' o' s' later r left moved alive ρ fine' => ?_⟩
  · obtain _ | ⟨w, old⟩ := old; · simp at a
    exact ⟨by simp, (shape w (by simp)).2⟩
  obtain ⟨old, new, rfl, rfl, hl, b, a, card, point⟩ := parted_last places some (fun w m => (shape w m).1) shape' moved
  have worth {onRun out} := worth_last (L := onLimb) (W := onWord) (onRun := onRun) (out := out) places (by simpa using few)
    (fun x m => (shape _ (List.mem_map_of_mem m)).1) (List.forall_mem_map.1 shape') b a
  dsimp only at worth ⊢; rw [← hl, List.map_append, rowPairs_fst, List.map_map (f := fun w => (_, _))] at worth
  generalize hT : owedAll .. = T; replace worth {onRun out} a b := (@worth onRun out a b).trans hT; clear hT
  have list := split_flatten new (·.2.map (·.2))
  have drop : left.drop old.length = (new.map (·.2.map (·.2))).flatten := by rw [hl, List.drop_left' (List.length_map _)]
  unfold afterMove
  simp only [List.map_map, Function.comp_def, List.length_map, drop] at list ⊢
  rw [list]; simp only [List.zip_map', List.mapM_map, Function.comp_def, List.map_id']
  refine wp_then (wp_mapM (fun done out p => o'.Later μ' s' μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ Quiet o' p.1 ∧
    (p.1.Holds μ' p.2 (ρ + T) → o'.Holds μ' s' (ρ + T)) ∧ (∀ q ∈ out, q.2.1.Picks ∧ Even q.2.1.key ∧ q.2.1.key < 2 * p.2.count) ∧
    List.Forall₂ (fun x q => q.1 = x.1 ∧ ∀ row < c * x.1.rows, q.2.2 [row] = (x.2.map fun y => ∑ j ∈ range (Arr.size.V y.2.weights[1]!),
      (if row = y.1.1 + j then 1 else 0) * Reduced.coef.V y.2 0 * Reduced.eq.V y.2 1 j).sum) done out)
    ⟨later_refl, fine', by simp [Quiet], id, by simp, .nil⟩ ?_) ?_
  · rintro done x _ out ⟨o₁, s₁⟩ e ⟨l, f, q, g, k, u⟩
    refine wp_bind (spec_add.use (ρ + T) f ?_)
    rintro v _ o₂ s₂ l' f' ⟨rfl, q', p, ev, lt, -⟩ g'
    refine wp_bind (wp_lift (wp_ghost ?_))
    refine wp_bind (wp_lift (wp_define fun w _ hw => wp_pure ⟨later_trans l l', f', quiet_trans q q', fun h => g (by simpa using (g' (by simpa using h)).1),
      List.forall_mem_append.2 ⟨fun y m => ⟨(k y m).1, (k y m).2.1, ?_⟩, List.forall_mem_singleton.2 ⟨p, ev, lt⟩⟩,
      List.rel_append u (.cons ⟨rfl, fun row lt => ?_⟩ .nil)⟩))
    · have := count_le f fun k a => (l'.keeps k a).1; have := (k y m).2.2; dsimp only at *; omega
    · exact hw _ (.cons lt .nil)
  rintro out ⟨o₁, s₁⟩ ⟨l, f, q, g, k, u⟩
  rw [point]
  refine wp_bind (wp_lift (wp_eqArray_if fun W _ hW => wp_bind (wp_get (wp_bind (wp_lift (wp_require fun req => wp_changeStack ?_))))))
  obtain ⟨now, none, tie⟩ := of_decide_eq_true req
  rw [idle_iff] at now idle
  have all := later_trans later l
  replace same := same.trans (later_stack all i).2.symm
  have orc : z.oracle = o₁.stack[i]!.oracle := congrArg (·.1) same
  have held := inside_of_rows (orc ▸ rows)
  replace tie : o₁.tie = o.tie := by
    cases e : o.tie.isSome; swap; · exact all.tie e
    rw [e] at tie; exact (Option.not_isSome_iff_eq_none.1 (by simp [tie])).trans (Option.not_isSome_iff_eq_none.1 (by simp [e])).symm
  replace mine := Stays.stack ⟨count_le fine fun k a => (all.keeps k a).1, fun k _ => all.keeps k⟩ fine.stack.2 mine
  simp only [eqArray_at] at hW
  replace worth := worth (onRun := fun card j => Reduced.eq.V left[0]! 0 card * W [j]) (fun _ d _ e => by rw [card.eq _ d, hW _ e]) u
  generalize hz : Stack.V.mk .. = z' at worth ⊢
  have same' : (z'.oracle, z'.width, z'.limbs) = (o₁.stack[i]!.oracle, o₁.stack[i]!.width, o₁.stack[i]!.limbs) := by subst hz; exact same
  refine ⟨μ', later_trans l (put_later held same'), put_fine held f ?_ (by subst hz; simp [idle]) (by subst hz; exact fun y m => (k y m).2.2),
    ⟨rfl, q⟩, fun h => ⟨g ?_, trivial⟩⟩
  · have live := mul_ne_zero (card.eq _ f.state.2.1 ▸ coinsAt_ne moved.drawn _) (hW _ (Nat.pos_of_ne_zero places) ▸ coinsAt_ne moved.drawn _)
    rw [tie]; subst hz
    refine { mine with
                      values := ⟨mine.values.1, fun y m => ⟨(k y m).1, (k y m).2.1⟩⟩, shared := by simp [idle]
                      blocks := ⟨mine.blocks.1, fun d => ⟨(mine.blocks.2 d).1, by simpa using fold d⟩⟩
                      live := fun _ => ⟨fun g m _ => ?_, fun _ => ⟨limb, word, 0, f.state.2.1, 0, Nat.pos_of_ne_zero places, live⟩⟩ }
    obtain _ | ⟨x, _⟩ := old; · simp at m
    cases m; subst hl
    exact ⟨0, two_pos, mul_ne_zero (alive (by simp)) ((a x (by simp)).2.1.eq 0 two_pos ▸ coinsAt_ne moved.drawn _)⟩
  · obtain ⟨d, e, n⟩ := (put_holds held same').1 h
    refine ⟨?_, (owes_at held).2 ⟨⟨by simp [now], by simp [now], fun _ row lt => ?_⟩, n⟩⟩
    · rw [worth] at d; simpa [Stack.V.worth, now, Option.isNone_iff_eq_none.1 none] using d
    · subst hz; exact (right_same orc).1 (e.2.2 (by simp [idle]) row (orc ▸ lt))

theorem wp_overTiles {z : Stack.V} {T : List (Kept.V × Summands)} {L W : ArrV} (h : ∀ x ∈ T, OnTiles z x ∧ Tiles.Fits (Kept.tiles.V x.1)) (ρ) (fine : o.Fine μ s) :
    wp (overTiles.V (T.map (·.1)) (T.map (·.2))) (o, s) fun out p => ∃ μ', ∃ A : List (Kept.V × Summands), o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ Quiet o p.1 ∧
      T.map (·.1) = A.map (·.1) ∧ out = A.map (·.2) ∧ (∀ x ∈ A, OnRows z x) ∧
      ((∀ x ∈ T, x.1.Tame) → p.1.Holds μ' p.2 (ρ + worthOf (rowPairs z L W A)) → o.Holds μ s (ρ + worthOf (tilePairs z L W T))) := by
  unfold overTiles.V
  refine wp_ite (fun e => wp_pure ⟨μ, T, later_refl, fine, .refl, rfl, rfl, (no_parts (L := L) (W := W) e).1, fun _ => (no_parts e).2 ▸ id⟩) fun _ => wp_bind (wp_lift (wp_pure (wp_bind
    ((spec_move (operandsOf (tilePairs z L W T))).use ρ fine ?_))))
  rintro ⟨r, left, _⟩ μ' o' s' later fine' ⟨still, len, moved⟩ back
  refine wp_mono (wp_areas (L := L) (W := W) h moved (len ▸ least_le)) ?_
  rintro _ _ ⟨rfl, A, a, b, d, e⟩
  exact ⟨μ', A, later, fine', still.1, a, b, d, fun t k => by simpa only [← tilePairs_fst z L W, value_pairs, worthOf] using (back (e t ▸ k)).1⟩
/-- The first move, in sums. -/
theorem first_sums [Decoding] {z : Stack.V} {b L W : ArrV} {n} {fold : List ((ℕ → F) × Reduced.V)} {q : List (Claiming × List (_ × Reduced.V))}
    (idle : z.promised = []) (e : z.onFold.toList = fold.map (·.1)) (size : Arr.size.V b = z.width) (hb : ∀ j < z.width, b [j] = z.onWord j)
    (columns : ∀ x ∈ q, x.1.columns = x.2.map (·.1))
    (a : ∀ x ∈ fold, (∀ j < z.width, Reduced.eq.V x.2 1 j = W [j]) ∧ ∀ l < z.limbs, Reduced.eq.V x.2 2 l = L [l]) :
    let Q := (q.map (·.1)).flatMap (·.columns.map fun y => (byLimbs z n y.1, y.2 z.oracle.value))
    let P := (fold.map (·.1)).map (fun g => (byLimbs z n (overColumns.V c b z.limbs z.onLimb), foldColumns z g)) ++ Q
    valueAll (P.map (·.1)) (operandsOf P) = z.worth + worthOf Q ∧ owedAll (P.map (·.1)) (operandsOf P) (fold.map (·.2) ++ (q.map (·.2.map (·.2))).flatten) =
      worthOf ((fold.map (foldWeights z)).map fun w => (Summand.dense.V w 1, foldPlaces z (L [·]) (W [·]))) +
      (q.map fun x => (x.2.map fun y => y.2.owed (byLimbs z n y.1.1) fun _ => y.1.2 z.oracle.value).sum).sum := by
  intro Q P
  refine ⟨?_, ?_⟩
  · rw [value_pairs, List.map_append, List.sum_append, ← e, byLimbs_columns]
    cases g : z.onFold <;> simp [Stack.V.worth, g, idle, value_fold (Y := fun _ => _) size hb rfl, worthOf]
  have owed := owed_pairs (fold.map (fun x => ((byLimbs z n (overColumns.V c b z.limbs z.onLimb), foldColumns z x.1), x.2)) ++
    q.flatMap (·.2.map fun y => ((byLimbs z n y.1.1, y.1.2 z.oracle.value), y.2)))
  have : Q = q.flatMap (·.2.map fun y => (byLimbs z n y.1.1, y.1.2 z.oracle.value)) := by
    rw [show Q = _ from List.flatMap_map ..]; exact List.flatMap_congr fun x m => by rw [columns x m, List.map_map]; rfl
  simp only [P, this, worthOf, List.map_append, List.map_map, Function.comp_def, List.sum_append, List.flatMap_def, List.map_flatten, List.sum_flatten] at owed ⊢
  rw [owed, byLimbs_columns, List.map_congr_left fun x m => (owed_fold size rfl (a x m).1 (a x m).2).trans (value_dense (w := foldWeights z x) (Y := fun _ => _) rfl).symm]
/-- If the labels of tiles are wrong, the state stays in order all the same. -/
theorem makes_reduceStack {i} {closing : List Kept.V} (h : ∀ k ∈ closing, k.stack = i ∧ Tiles.Fits (Kept.tiles.V k)) (ρ) (fine : o.Fine μ s) :
    wp (reduceStack.V i closing sheet) (o, s) fun step p => ∃ μ' Y alive, o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ (p.1.ending = o.ending ∧ p.1.closing = o.closing) ∧
      Steps step Y alive μ' p.1 p.2 ∧ ((∀ k ∈ closing, k.Tame) → p.1.Holds μ' p.2 (ρ + valueAll step.1 Y) → o.Holds μ s ρ) := by
  unfold reduceStack.V
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_pure (wp_bind (wp_get (wp_bind (wp_lift (wp_require fun req =>
    wp_bind (wp_get (wp_bind (wp_get (wp_bind (wp_lift (wp_ghost (wp_bind (wp_changeStack ?_)))))))))))))))))
  obtain ⟨idle, rows, places, -⟩ := of_decide_eq_true req
  have held := inside_of_rows rows
  have mine := (fine.stack.1 _ (stack_mem held)).1; have idle' := idle_iff.1 idle
  generalize hz : o.stack[i]! = z at *
  set z₀ : Stack.V := { z with blocks := [], onFold := none }
  have same : (z₀.oracle, z₀.width, z₀.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs) := hz ▸ rfl
  have fine₁ : (o.put i z₀).Fine μ s := put_fine held fine
    { mine with blocks := by simp [z₀], tied := by simp [z₀], live := by simp [z₀, idle'], shared := by simp [z₀, idle'] } (by simp [z₀, idle']) (by simp [z₀, idle'])
  refine wp_then (wp_keptClaims (z := z) h fine.claims.2 (by rw [put_at held, if_pos rfl]; exact ⟨rfl, rfl⟩) (mine.oracle rows).2.2.2.2 (mine.oracle rows).2.2.1) ?_
  rintro _ _ ⟨E, rest, tiled, rfl, rfl, rfl, sub, follows, -, parted⟩
  extract_lets old all longest
  let b : ArrV := ⟨[z.width], onFirst fun j => onNone (z.onWord j)⟩
  have size : Arr.size.V b = z.width := by simp [Arr.size.V, b]
  let P := old.map (fun g => (byLimbs z longest (overColumns.V c b z.limbs z.onLimb), foldColumns z g)) ++
    E.flatMap (·.columns.map fun y => (byLimbs z longest y.1, y.2 z.oracle.value))
  rw [show ite _ _ _ = P.map (·.1) by
    simp only [P, byLimbs, all, List.unzip_eq_map]; split <;> simp only [List.flatMap_def, List.map_append, List.map_flatten, List.map_map, Function.comp_def] <;> rfl]
  have live := mine.live trivial
  refine wp_bind ((spec_moveAlive (operandsOf P) (old.map fun _ => 0) (by cases e : z.onFold <;> simp [old, e]) ?_).use ρ
    (show Oracles.V.Fine μ { o.put i z₀ with rowClaims := rest, tileClaims := tiled } s from { fine₁ with claims := fine₁.claims.imp_right fun a x m => a x (sub m) }) ?_)
  · cases e : z.onFold; · simp [old, e]
    obtain ⟨⟨l, _, _⟩, ⟨j, _, _⟩, -⟩ := live.2 (by simp [e])
    simpa [old, e, P, byLimbs_columns] using show Sumcheck.Lively _ from lively_columns (i := j) (l := l) fine.state.2.1 (size ▸ ‹_›) ‹_› ‹_› ‹_›
  rintro ⟨r, left, _⟩ μ' o' s' later fine' ⟨still, -, moved, alive⟩ back
  obtain ⟨fold, q, e, rfl, rfl, a, d⟩ := parted_first (E := E) (old := old) (by simpa only [P, List.map_append, List.map_flatMap, List.map_map, Function.comp_def] using moved)
  have few : fold.length ≤ 1 := by simpa [← e] using (List.length_map (·.1)).ge.trans (e ▸ Option.length_toList_le)
  refine wp_bind (wp_lift (wp_eqArray_if fun L _ hL => wp_bind (wp_lift (wp_eqArray_if fun W _ hW => ?_))))
  replace hL l (m : l < z.limbs) : L [l] = eqAtV (coinsAt r (if z.limbs = 1 then 0 else longest) z.limbs) l := by
    rw [hL l m, ← eqArray_at]; split <;> rfl
  replace hW j (m : j < z.width) : W [j] = eqAtV (coinsAt r 0 z.width) j := (hW j m).trans (eqArray_at (r := r) (first := 0))
  have sums := first_sums (n := longest) idle'.2.1 e size (fun _ _ => rfl) (fun x m => (d x m).1) fun x m =>
    ⟨fun j k => ((a x m).2.1.eq j (size ▸ k)).trans (size ▸ (hW j k).symm), fun l k => ((a x m).2.2.1.eq l k).trans (hL l k).symm⟩
  simp only [P, e, sums.1, sums.2] at back; clear sums
  have list := split_flatten q (·.2.map (·.2))
  rw [List.map_congr_left (g := fun x => x.1.columns.length) fun x m => by simp [(d x m).1]] at list
  simp only [e, List.unzip_eq_map, List.map_map, Function.comp_def, List.length_map, List.drop_left' (List.length_map _), List.forall_mem_map] at list h follows ⊢
  rw [list]; simp only [List.zip_map', List.mapM_map, Function.comp_def]
  refine wp_then (wp_next (fun x m => ⟨follows x m, d x m⟩) hL hW) ?_
  rintro _ _ ⟨rfl, T, R, u, u', t, t', tiles, onRows, next⟩
  have all (p : Kept.V → Prop) : (∀ x ∈ q, p x.1.k) ↔ ∀ x ∈ T, p x.1 := by rw [← List.forall_mem_map (f := fun x : Claiming × _ => x.1.k), u, List.forall_mem_map]
  rw [t, t', u]
  refine wp_bind (wp_lift (wp_ghost (wp_then (wp_overTiles (L := L) (W := W) (fun x m => ⟨tiles x m, (all (Tiles.Fits <| Kept.tiles.V ·)).1 (h · · |>.2) x m⟩) (ρ + worthOf ((fold.map (foldWeights z)).map fun w =>
    (Summand.dense.V w 1, foldPlaces z (L [·]) (W [·]))) + worthOf (rowPairs z L W R)) fine') ?_)))
  rintro _ ⟨o₂, s₂⟩ ⟨μ₂, A, later₂, fine₂, quiet, v, rfl, areas, back₂⟩
  obtain ⟨new, v', w, shape, added⟩ := merge_rows (L := L) (W := W) (u'.symm.trans v) onRows areas
  rw [w, u', v']
  refine wp_bind (wp_lift (wp_require fun some => wp_bind (wp_lift (wp_ghost ?_))))
  have pos : 0 < z.limbs ∧ 0 < z.width := by constructor <;> refine Nat.pos_of_ne_zero fun e => places (by simp [e])
  replace later := later_trans (later_trans (later_trans (put_later held same) (later_of .refl)) later) later₂
  replace quiet := still.1.trans quiet
  have tie : o₂.tie = o.tie := quiet.2.2.2.2.2.2.2
  have steps := steps_afterMove (sheet := sheet) (i := i) (onLimb := L) (onWord := W) (old := fold.map (foldWeights z)) (new := new) fine₂
    (tie ▸ Stays.stack ⟨count_le fine fun k a => (later.keeps k a).1, fun k _ => later.keeps k⟩ fine.stack.2 mine) idle rows places
    (hz ▸ (later_stack later i).2.symm) (by simpa using few)
    (fun n k => by rw [List.map_eq_nil_iff.1 k] at e; simpa [Option.toList_eq_nil_iff.1 e] using (mine.blocks.2 n).2)
    (fun e => by simp [e] at some)
    (List.forall_mem_map.2 fun x m => ⟨rfl, ?_⟩) shape ⟨0, pos.1, hL 0 pos.1 ▸ coinsAt_ne moved.drawn _⟩ ⟨0, pos.2, hW 0 pos.2 ▸ coinsAt_ne moved.drawn _⟩
  swap
  · have g : z.onFold = x.1 := by simpa [old] using (e ▸ List.mem_map_of_mem m : x.1 ∈ old)
    obtain rfl : fold = [x] := by rcases fold with _ | ⟨_, _ | _⟩ <;> simp at m few; rw [m]
    obtain ⟨f, _, _⟩ := live.1 _ g (by simp [idle']); obtain ⟨-, -, card, k, j, _, _⟩ := live.2 (by simp [g])
    exact lively_dense (a := card) (i := f) (j := j) rfl k ‹_› ‹_› (mul_ne_zero (mul_ne_zero (mul_ne_zero (alive 0 (by simp [e]))
      ((a x m).1.eq _ k ▸ coinsAt_ne moved.drawn _)) ‹_›) ‹_›)
  generalize hs : Prod.mk _ _ = step at steps
  refine wp_pure ?_
  rw [show Prod.mk _ _ = step from ?_]
  · refine ⟨μ₂, _, _, later, fine₂, ⟨quiet.2.2.1, quiet.1⟩, steps, fun tame holds => ?_⟩
    subst hs; rw [last_value, added] at holds
    obtain ⟨⟨g, owes⟩, -⟩ := back (by rw [next]; convert back₂ ((all _).1 tame) (by convert holds using 1; ring) using 1; ring)
    obtain ⟨n, others⟩ := (put_owes held).1 (show (o.put i z₀).Owes μ s from { owes with })
    refine ⟨?_, (owes_at held).2 ⟨hz ▸ ⟨by simp [idle'], by simp [idle'], n.2.2⟩, others⟩⟩
    have one := put_worth (μ := μ) held same
    have four : z₀.worth = 0 := by simp [Stack.V.worth, z₀, idle']
    rw [hz] at one
    linear_combination g - one + parted μ longest - four
  · have zipped (more) : (fold.map (·.1)).zip (fold.map (·.2) ++ more) = fold := by clear * -; induction fold <;> simp [*]
    rw [← hs, tie]; unfold afterMove
    simp only [zipped, List.map_map, Function.comp_def, List.length_map]
    rfl
end Readable.Direct
