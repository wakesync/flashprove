-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The first step of an opening for a stack, for the honest prover. -/
import Direct.HonestStackFold
import Direct.HonestStep
import Direct.StackReduce
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
open Sumcheck
theorem operands_eq (P : List (Summand.V × Values)) : (fun n _ => (P.map (·.2))[n]!) = operandsOf P := funext₂ fun n _ => by
  by_cases h : n < P.length <;> simp [operandsOf, h]; rfl
theorem operand_eq (m : Mind) (vs) : (m.operands vs).operand = vs := funext₂ fun _ _ => by simp [Mind.operand, Mind.operands, Nat.unpaired]
theorem continues_afterMove {k Y} {onLimb onWord : ArrV} {old : List ArrV} {new : List (Kept.V × Summands)} (sure : o.Sure s L)
    (mine : ∀ h (D : Decoding) μ, L.Allows h D μ → z.Fine μ o.tie s) (idle : Stack.idle.V z) (rows : z.oracle.rows ≠ 0) (places : stackPlaces z ≠ 0)
    (same : (z.oracle, z.width, z.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs))
    (few : old.length ≤ 1) (fold : z.blocks ≠ [] → old ≠ []) (some : (new.map (·.2)).flatten ≠ [])
    (shape : ∀ w ∈ old, w.shape = [c, 2, stackPlaces z]) (shape' : ∀ q ∈ new, OnRows z q)
    (hY : ∀ h (D : Decoding) μ, L.Allows h D μ → (Y · · h) = operandsOf (old.map (fun w => (Summand.dense.V w 1, foldPlaces z (onLimb [·]) (onWord [·]))) ++
      rowPairs z onLimb onWord new)) :
    Continues A o s L (old.map (Summand.dense.V · 1) ++ (new.map (·.2)).flatten.map (·.2), afterMove i (new.map (·.1)) sheet z o.tie.isSome
      (new.map (·.2)) (old.map (Summand.dense.V · 1)) onLimb onWord) Y k 0 0 0 := by
  let _ := A.judge
  intro o' s' L' on sure' _ r left moved
  obtain ⟨old, new, rfl, rfl, hl, b, a, card, point⟩ := parted_last places some shape shape' moved
  have worth [Decoding] {onRun out} := worth_last (L := onLimb) (W := onWord) (onRun := onRun) (out := out) places (by simpa using few)
    (List.forall_mem_map.1 shape) (List.forall_mem_map.1 shape') b a
  have list := split_flatten new (·.2.map (·.2))
  have drop : left.drop old.length = (new.map (·.2.map (·.2))).flatten := by rw [hl, List.drop_left' (List.length_map _)]
  obtain ⟨g₀, p₀⟩ := sure'.some
  have later₀ := (on.allows _ _ _ (L'.allows p₀)).2; have := decoded
  replace same := same.trans (later_stack later₀ i).2.symm
  have orc : z.oracle = o'.stack[i]!.oracle := congrArg (·.1) same
  have held := inside_of_rows (orc ▸ rows); have known := orc ▸ sure'.opening.2 _ (stack_mem held) (orc ▸ rows)
  let z₁ : Stack.V := { z with
    onRun card j := Reduced.eq.V left[0]! 0 card * eqAtV (left[0]!.points.drop 2).reverse.flatten j, onLimb := (onLimb [·]), onWord := (onWord [·]) }
  generalize hQ : (fun _ _ _ => _) = Q
  unfold afterMove
  simp only [List.map_map, Function.comp_def, List.length_map, drop] at list ⊢
  rw [list]; simp only [List.zip_map', List.mapM_map, Function.comp_def, List.map_id']
  refine hp_then (hp_mapM (fun done out p L₁ => ∃ sheets, p = ({ o' with sheets }, s') ∧ Took o' { o' with sheets } s' s' L' L₁ (fun _ _ => 0) ∧
    (∀ q ∈ out, q.2.1.Picks ∧ Even q.2.1.key ∧ q.2.1.key < 2 * s'.count ∧ ∀ h (D : Decoding) μ, L₁.Allows h D μ → ∀ card < c, ∀ row < q.1.rows,
      q.2.1.at μ 1 [card, row] = z₁.rowValue (q.1.first + c * row + card)) ∧
    List.Forall₂ (fun x q => q.1 = x.1 ∧ ∀ row < c * x.1.rows, q.2.2 [row] = (x.2.map fun y => ∑ j ∈ range (Arr.size.V y.2.weights[1]!),
      (if row = y.1.1 + j then 1 else 0) * Reduced.coef.V y.2 0 * Reduced.eq.V y.2 1 j).sum) done out)
    ⟨_, rfl, .refl sure', by simp, .nil⟩ ?_) ?_
  · rintro done x _ out _ L₁ e ⟨_, rfl, g, k, u⟩
    refine hp_bind (hp_addFill g.sure ((g.after.grown g.sure).keeps known) (fun v l =>
      ∑ card ∈ range c, Stacked.onCard z₁ v card (x.1.first + c * l[1]! + l[0]!)) fun v _ g' ⟨p, ev, lt⟩ _ _ has => ?_)
    exact hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_wp (wp_define fun w _ hw => hp_pure ⟨_, rfl, (g.trans g').congr (by simp),
      List.forall_mem_append.2 ⟨fun y m => (k y m).imp_right (.imp_right (.imp_right fun t h D μ u => t h D μ (g'.after.allows h D μ u).1)),
        List.forall_mem_singleton.2 ⟨p, ev, lt, fun h D μ u card d row e => (has h D μ u _ (by simpa using ⟨d, e⟩)).trans (rowValue_eq _).symm⟩⟩,
      List.rel_append u (.cons ⟨rfl, fun row lt => hw _ (.cons lt .nil)⟩ .nil)⟩))))))
  rintro out _ L₁ ⟨_, rfl, g, k, u⟩
  rw [point]
  refine hp_bind (hp_lift (hp_wp (wp_eqArray_if fun W _ hW => hp_bind (hp_get (hp_bind (hp_lift (hp_wp (wp_require fun req => hp_changeStack ?_))))))))
  obtain ⟨now, none, tie⟩ := of_decide_eq_true req
  rw [idle_iff] at now idle
  replace tie : o'.tie = o.tie := by
    cases e : o.tie.isSome; swap; · exact later₀.tie e
    rw [e] at tie; exact (Option.not_isSome_iff_eq_none.1 (by simp [tie])).trans (Option.not_isSome_iff_eq_none.1 (by simp [e])).symm
  simp only [eqArray_at] at hW
  replace worth [Decoding] := worth (onRun := fun card j => Reduced.eq.V left[0]! 0 card * W [j]) (fun _ d _ e => by rw [card.eq _ d, hW _ e]) u
  simp only [← hl, List.map_append, rowPairs_fst] at worth
  generalize hz : Stack.V.mk .. = z' at worth ⊢
  have value [Decoding] row : z₁.rowValue row = z'.rowValue row := by
    rw [rowValue_eq, rowValue_eq]; subst hz
    exact sum_congr rfl fun card d => sum_congr rfl fun j e => congrArg (_ * · * _) (point ▸ (hW j (mem_range.1 e)).symm)
  have w := g.trans (.put (z := z') held g.sure (by subst hz; exact same) (by subst hz; simp [idle]) (by subst hz; exact fun y _ m => (k y m).2.2.1) fun h D μ v _ _ => ?_)
  · subst hQ
    refine ⟨w.sure, w.after, fun _ => id, w.frame.but, Quiet.refl, fun h D μ v valid ρ holds => w.holds h D μ v valid _ ?_⟩
    rw [hY h D μ (on.allows h D μ (g.after.allows h D μ v).1).1] at holds
    convert holds using 2; · exact add_zero ρ
    rw [zero_add, show o'.stack[i]!.worth = 0 by simp [Stack.V.worth, now, Option.isNone_iff_eq_none.1 none], sub_zero, worth, List.map_map (f := fun w => (_, _))]; rfl
  obtain ⟨v', later⟩ := on.allows h D μ (g.after.allows h D μ v).1
  replace mine := Stays.stack ⟨on.count, fun k _ => later.keeps k⟩ (sure.fine h D μ v').1.stack.2 (mine h D μ v')
  refine ⟨?_, ⟨fun y m card d row e => value _ ▸ (k y (hz ▸ m :)).2.2.2 h D μ v card d row e, by subst hz; simp [idle]⟩, fun t => ?_⟩ <;> subst hz
  · exact tie ▸ { mine with
      values := ⟨mine.values.1, fun y m => ⟨(k y m).1, (k y m).2.1⟩⟩, shared := by simp [idle]
      blocks := ⟨mine.blocks.1, fun d => ⟨(mine.blocks.2 d).1, by simpa using fold d⟩⟩, live := (v.plain · |>.elim) }
  · exact ⟨by simp [idle], by simp [idle], fun _ row lt => by simpa only [Stack.V.Right, orc] using t.2.2 (by simp [now]) row (orc ▸ lt)⟩

theorem hp_overTiles {T : List (Kept.V × Summands)} {K W : ArrV} (h : ∀ x ∈ T, OnTiles z x ∧ x.1.Tame) (sure : o.Sure s L) (known : L.Known z.oracle) :
    hp A (overTiles.V (T.map (·.1)) (T.map (·.2))) (o, s) (L.think (Mind.overTiles z · T K W)) fun out p L' => ∃ R : List (Kept.V × Summands),
      Took o p.1 s p.2 L L' (fun _ _ => worthOf (tilePairs z K W T) - worthOf (rowPairs z K W R)) ∧ (Quiet o p.1 ∧ p.1.stack = o.stack) ∧ s.pending ⊆ p.2.pending ∧
      T.map (·.1) = R.map (·.1) ∧ out = R.map (·.2) ∧ ∀ x ∈ R, OnRows z x := by
  let _ := A.judge
  have w₀ := Took.of (sure_keeps (f := (Mind.overTiles z · T K W)) sure fun _ _ n => Function.update_of_ne n ..)
  set L₀ := L.think _
  have op : L₀.mind.operand = fun n _ x => (Stacked.tiles z (L.mind.rows z.oracle.word.id x) T (K [·]) (W [·]))[n]! := operand_eq ..
  unfold overTiles.V
  refine hp_ite (fun e => hp_pure ⟨T, w₀.congr fun _ _ _ _ _ => by rw [(no_parts e).2, sub_self], ⟨.refl, rfl⟩, fun _ => id, rfl, rfl, (no_parts (L := K) (W := W) e).1⟩)
    fun _ => hp_bind (hp_lift (hp_pure (hp_then ((serves_move fun x y e _ _ _ _ _ _ => by
      rw [op]; dsimp only; rw [known.2.2 x y (w₀.after.le.same x y e)]).took w₀.sure) ?_)))
  rintro ⟨r, left, _⟩ ⟨o', s'⟩ L' ⟨w₁, still, gentle, len, moved⟩
  refine hp_of (wp_areas (L := K) (W := W) (fun x m => (h x m).imp_right (·.1)) moved (len ▸ least_le)) ?_
  rintro _ _ ⟨rfl, R, a, b, d, e⟩
  refine ⟨R, (w₀.trans w₁).congr fun x D μ u _ => ?_, ⟨still.1, still.2.2.2.1⟩, gentle.pending, a, b, d⟩
  have : (L₀.mind.operand · · x) = operandsOf (tilePairs z K W T) := by
    simp only [op, ← operands_eq, ← known.2.1.value ((w₀.trans w₁).after.allows x D μ u).1, tilePairs, List.map_flatMap, List.map_map, Function.comp_def]; rfl
  rw [zero_add, this, e fun x m => (h x m).2, ← tilePairs_fst z K W, value_pairs]; rfl
theorem begins_reduceStack {key} {closing : List Kept.V} (h : ∀ k ∈ closing, k.stack = i ∧ k.Tame) :
    Begins A o s L (reduceStack.V i closing sheet) key 0 0 0 0 fun _ o' => o'.ending = o.ending ∧ o'.closing = o.closing := by
  let _ := A.judge
  intro sure; obtain ⟨D₀, μ₀, fine⟩ := sure.shape
  unfold reduceStack.V
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_pure (hp_bind (hp_get (hp_bind (hp_lift (hp_wp (wp_require fun req =>
    hp_bind (hp_get (hp_bind (hp_get (hp_bind (hp_lift (hp_ghost (hp_bind (hp_changeStack ?_))))))))))))))))))
  obtain ⟨idle, rows, places, -⟩ := of_decide_eq_true req
  have held := inside_of_rows rows; have idle' := idle_iff.1 idle; have known := sure.opening.2 _ (stack_mem held) rows
  have mine₀ := (fine.stack.1 _ (stack_mem held)).1
  have mine x (D : Decoding) μ u := ((sure.fine x D μ u).1.stack.1 _ (stack_mem held)).1
  have w₀ := Took.of (sure_keeps (f := (Mind.overColumns o.stack[i]! · closing o.rowClaims o.tileClaims)) sure fun _ _ n => Function.update_of_ne n ..)
  have w₁ := w₀.trans (.put (z := { o.stack[i]! with blocks := [], onFold := none }) held w₀.sure rfl id (fun _ => id) fun _ _ _ u f r =>
    ⟨{ f with blocks := by simp, tied := by simp, live := (u.plain · |>.elim), shared := by simp [idle'] }, ⟨r.1, by simp [idle']⟩,
      fun t => ⟨t.1, by simp [idle'], t.2.2⟩⟩)
  have at' := put_at (z := { o.stack[i]! with blocks := [], onFold := none }) held
  generalize hz : o.stack[i]! = z at *
  set z₀ : Stack.V := { z with blocks := [], onFold := none }; set L₀ := L.think _
  refine hp_bind (hp_of (wp_keptClaims (z := z) (fun k m => (h k m).imp_right (·.1)) fine.claims.2 (by rw [at', if_pos rfl]; exact ⟨rfl, rfl⟩)
    (mine₀.oracle rows).2.2.2.2 (mine₀.oracle rows).2.2.1) ?_)
  rintro _ _ ⟨E, rest, tiled, rfl, rfl, rfl, sub, follows, taken, parted⟩
  extract_lets old all longest
  have w₂ : Took (o.put i z₀) { o.put i z₀ with rowClaims := rest, tileClaims := tiled } s s L₀ L₀
      fun _ _ => -worthOf (E.flatMap (·.columns.map fun q => (byLimbs z longest q.1, q.2 z.oracle.value))) := ⟨{ w₁.sure with
      fine := fun x D μ u => let ⟨f, r⟩ := w₁.sure.fine x D μ u; ⟨{ f with claims := f.claims.imp_right fun a x m => a x (sub m) }, { r with }⟩ },
    { after_refl.1 with allows := fun _ _ _ u => ⟨u, later_of .refl⟩ }, after_refl.2.1, fun x D μ u _ ρ g => ⟨by
      linear_combination g.1 - parted μ longest, { g.2 with }⟩⟩
  let b : ArrV := ⟨[z.width], onFirst fun j => onNone (z.onWord j)⟩
  have size : Arr.size.V b = z.width := by simp [Arr.size.V, b]
  let P [Decoding] := old.map (fun g => (byLimbs z longest (overColumns.V c b z.limbs z.onLimb), foldColumns z g)) ++
    E.flatMap (·.columns.map fun y => (byLimbs z longest y.1, y.2 z.oracle.value))
  have op : L₀.mind.operand = fun n _ x => (Stacked.columns z (L.mind.rows z.oracle.word.id x) (Stacked.taken (E.map (·.k)) o.rowClaims o.tileClaims))[n]! := operand_eq ..
  have hP x (D : Decoding) μ (u : L.Allows x D μ) : (L₀.mind.operand · · x) = operandsOf P := by
    have := taken z.oracle.value []; simp only [List.append_nil, Stacked.taken, List.flatMap_nil, Oracles.V.put] at this
    simp only [op, ← operands_eq, ← known.2.1.value u, P, List.map_append, List.map_flatMap, List.map_map, Function.comp_def, Stacked.columns, this]; rfl
  generalize hS : ite (z.limbs = 1) all _ = S
  replace hS : S = old.map (fun _ => byLimbs z longest (overColumns.V c b z.limbs z.onLimb)) ++ E.flatMap (·.columns.map (byLimbs z longest ·.1)) := by
    simp only [← hS, byLimbs, all, List.unzip_eq_map]; split <;> simp only [List.flatMap_def, List.map_append, List.map_flatten, List.map_map, Function.comp_def] <;> rfl
  have hS' [Decoding] : S = P.map (·.1) := by simp only [hS, P, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]
  refine hp_then ((serves_moveAlive fun x y e _ _ _ _ _ _ => by rw [op]; dsimp only; rw [known.2.2 x y (w₀.after.le.same x y e)]).took w₂.sure) ?_
  rintro ⟨r, left, _⟩ ⟨o', s'⟩ L' ⟨w₃, still, gentle, -, moved⟩
  obtain ⟨fold, q, e, rfl, rfl, a, d⟩ := parted_first (hS ▸ moved)
  have few : fold.length ≤ 1 := by simpa [← e] using (List.length_map (·.1)).ge.trans (e ▸ Option.length_toList_le)
  refine hp_bind (hp_lift (hp_wp (wp_eqArray_if fun K _ hL => hp_bind (hp_lift (hp_wp (wp_eqArray_if fun W _ hW => ?_))))))
  replace hL l (m : l < z.limbs) : K [l] = eqAtV (coinsAt r (if z.limbs = 1 then 0 else longest) z.limbs) l := by
    rw [hL l m, ← eqArray_at]; split <;> rfl
  replace hW j (m : j < z.width) : W [j] = eqAtV (coinsAt r 0 z.width) j := (hW j m).trans (eqArray_at (r := r) (first := 0))
  have sums [Decoding] := first_sums (n := longest) idle'.2.1 e size (fun _ _ => rfl) (fun x m => (d x m).1) fun x m =>
    ⟨fun j k => ((a x m).2.1.eq j (size ▸ k)).trans (size ▸ (hW j k).symm), fun l k => ((a x m).2.2.1.eq l k).trans (hL l k).symm⟩
  have list := split_flatten q (·.2.map (·.2))
  rw [List.map_congr_left (g := fun x => x.1.columns.length) fun x m => by simp [(d x m).1]] at list
  generalize hQ : (fun _ _ _ => _) = Q
  simp only [e, List.unzip_eq_map, List.map_map, Function.comp_def, List.length_map, List.drop_left' (List.length_map _), List.forall_mem_map] at list h follows ⊢
  rw [list]; simp only [List.zip_map', List.mapM_map, Function.comp_def]
  refine hp_bind (hp_of (wp_next (fun x m => ⟨follows x m, d x m⟩) hL hW) ?_)
  rintro _ _ ⟨rfl, T, R, u, u', t, t', tiles, onRows, next⟩
  rw [← List.forall_mem_map (f := fun x : Claiming × _ => x.1.k) (P := fun k => k.stack = i ∧ k.Tame), u, List.forall_mem_map] at h
  have all := (w₁.trans w₂).trans w₃
  have zip (l : List (Kept.V × Summands)) : (l.map (·.1)).zip (l.map (·.2)) = l := by simp [List.zip_map']
  rw [t, t', u, zip]
  refine hp_bind (hp_lift (hp_ghost (hp_then (hp_overTiles (fun x m => ⟨tiles x m, (h x m).2⟩) all.sure ((all.after.grown all.sure).keeps known)) ?_)))
  rintro _ ⟨o₂, s₂⟩ L₂ ⟨R', w₄, ⟨quiet, stack⟩, pending, v, rfl, areas⟩
  obtain ⟨new, v', w, shape, added⟩ := merge_rows (L := K) (W := W) (u'.symm.trans v) onRows areas
  rw [w, u', v', zip]
  refine hp_bind (hp_lift (hp_wp (wp_require fun some => hp_bind (hp_lift (hp_ghost (hp_pure ?_))))))
  replace all := all.trans w₄; replace quiet := still.1.trans quiet; have tie : o₂.tie = o.tie := quiet.2.2.2.2.2.2.2
  replace known := (all.after.grown all.sure).keeps known
  let Y (n _ : ℕ) x := (Stacked.runs z (L₂.mind.rows z.oracle.word.id x) new (K [·]) (W [·]))[n]!
  have hY x (D : Decoding) μ (u : L₂.Allows x D μ) : (Y · · x) = operandsOf ((fold.map (foldWeights z)).map (fun w => (Summand.dense.V w 1, foldPlaces z (K [·]) (W [·]))) ++
      rowPairs z K W new) := by
    simp only [Y, ← operands_eq, ← known.2.1.value u, List.map_append, List.map_map, Function.comp_def, Stacked.runs, show z.onFold.toList = _ from e,
      rowPairs, List.map_flatMap]; rfl
  have steps := continues_afterMove (A := A) (k := key) (sheet := sheet) (i := i) all.sure (fun x D μ u => let ⟨u', l⟩ := all.after.allows x D μ u
    tie ▸ Stays.stack ⟨all.after.count, fun k _ => l.keeps k⟩ (sure.fine x D μ u').1.stack.2 (mine x D μ u')) idle rows places
    (by rw [show o₂.stack = (o.put i z₀).stack from stack.trans still.2.2.2.1, at', if_pos rfl]) (by simpa using few)
    (fun n k => by rw [List.map_eq_nil_iff.1 k] at e; simpa [Option.toList_eq_nil_iff.1 e] using (mine₀.blocks.2 n).2)
    (fun e => by simp [e] at some) (List.forall_mem_map.2 fun x m => rfl) shape hY
  generalize hs : (Prod.mk _ _ : StepV) = step at steps
  refine (congrArg (Q · _ _) (?_ : step = _)).mp ?_; swap
  · subst hQ
    refine ⟨L₂, Y, congrArg (fun m => { L₂ with mind := m }) (Mind.overPlaces.eq_1 ..),
      all.sure, all.after, fun _ m => pending (gentle.pending m), all.frame, ⟨quiet.2.2.1, quiet.1⟩, fun n _ => known.2.2.map fun x => (Stacked.runs z x _ _ _)[n]!, steps,
      fun x D μ u valid ρ holds => all.holds x D μ u valid _ ?_⟩
    rw [hP x D μ (all.after.allows x D μ u).1, hS', hY x D μ u]; subst hs
    simp only [P, e, sums.1, sums.2, last_value, added, next]
    convert holds using 1; rw [show z₀.worth = 0 by simp [Stack.V.worth, z₀, idle']]; simp; ring
  · have zipped (more) : (fold.map (·.1)).zip (fold.map (·.2) ++ more) = fold := by clear * -; induction fold <;> simp [*]
    rw [← hs, tie]; unfold afterMove
    simp only [zipped, List.map_map, Function.comp_def, List.length_map]
    rfl
end Readable.Direct
