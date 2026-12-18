-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Folds, shares and the tie, for the honest prover. -/
import Direct.HonestStackFrame
import Direct.StackShare
import Direct.StackTest
import Direct.StackMath
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {sheet : Sheet} {i : ℕ} {z : Stack.V}
local notation "c" => cardCount
variable {x : Oracle.V} {blocks : List Block.V}
theorem wp_blocks [Judge] {codes l} (fine : s.Fine) : wp (drawBlocks.V codes l) s fun blocks s' => Gains s s' 0 ∧
    List.Forall₂ (fun k b => b.first = k.first ∧ b.count = c * k.rows) l blocks := by
  refine wp_mono (wp_mapM_each (Gains s · 0) (fun k b => b.first = k.1.first ∧ b.count = c * k.1.rows) (.refl fine) fun a _ t g => ?_)
    fun _ _ h => ⟨h.2, List.zipIdx_map_fst 0 l ▸ List.forall₂_map_left_iff.2 h.1⟩
  exact wp_bind (wp_pure (wp_ite (fun _ => wp_bind (wp_newWork (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure ⟨⟨rfl, rfl⟩, g.to_at ..⟩))))
    fun _ => wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure ⟨⟨rfl, rfl⟩, g.to_at ..⟩)))
/-- y has the cards' runs of n columns from first on, of both folds. -/
structure FoldRuns (L : Ledger) (x : Oracle.V) (blocks : List Block.V) (key first n : ℕ) (y : SecretV) : Prop where
  (picks : y.Picks) (key : y.key = key) (even : Even y.key) (shape : y.shape = [c, 2, n])
  has : ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ card < c, ∀ f < 2, ∀ i < n, y.at μ 1 [card, f, i] = foldOf blocks f (x.value [first + n * card + i, ·])
theorem FoldRuns.after {k first n y} (h : FoldRuns L x blocks k first n y) (a : o.After s L o' s' L') : FoldRuns L' x blocks k first n y :=
  { h with has := fun g D μ u => h.has g D μ (a.allows g D μ u).1 }
theorem hp_layFolds {first n Q} (sure : o.Sure s L) (known : L.Known x) (g : ∀ y sheets L', let o' := { o with sheets }; Took o o' s s L L' (fun _ _ => 0) →
    key o' sheet = key o sheet → FoldRuns L' x blocks (key o sheet) first n y → Q y (o', s) L') : hp A (layFolds.V x blocks sheet first n) (o, s) L Q :=
  letI := A.judge; hp_bind (hp_addFill sure known (fun v l => Stacked.fold blocks l[1]! (v [first + n * l[0]! + l[2]!, ·])) fun y _ took a k shape has =>
    hp_bind (hp_lift (hp_ghost (hp_pure (g y _ _ took k.2 ⟨a.1, k.1, a.2.1, shape, fun h D μ u card _ f _ i _ => has h D μ u _ (by simp [*])⟩)))))
theorem sum_run {first n e} (g : ℕ → ℕ → F) (G : ℕ → F) (h : ∀ card < c, ∀ i < n, g card i = G (first + n * card + i)) :
    ∑ card ∈ range c, ∑ i ∈ range n, (if e = first + (n * card + i) then 1 else 0) * g card i = if first ≤ e ∧ e < first + c * n then G e else 0 := by
  rw [sum_congr rfl fun card a => sum_congr rfl fun i b => by rw [h card (mem_range.1 a) i (mem_range.1 b), add_assoc],
    ← sum_range_mul (fun j => (if e = first + j then 1 else 0) * G (first + j)), sum_shift]
  split <;> [rw [Nat.add_sub_cancel' (by omega)]; rfl]
theorem FoldRuns.folds {k a b h} {D : Decoding} {μ} (ha : FoldRuns L x blocks k x.code.randomness (x.code.length / c) a) (hb : FoldRuns L x blocks k 0 (x.code.randomness / c) b)
    (d : c ∣ x.code.length ∧ c ∣ x.code.randomness) (u : L.Allows h D μ) : x.Folds blocks 2 ((foldedRows.V x.code a b false).at μ) := fun f m e lt => by
  have p := sum_run (e := e) _ (fun j => foldOf blocks f (x.value [j, ·])) fun card v i w => ha.has h D μ u card v f m i w
  have q := sum_run (e := e) _ (fun j => foldOf blocks f (x.value [j, ·])) fun card v i w => hb.has h D μ u card v f m i w
  rw [Nat.mul_div_cancel' d.1] at p; rw [Nat.mul_div_cancel' d.2, SecretV.at, hb.key, ← ha.key] at q
  replace lt : e < x.code.randomness + x.code.length := lt
  simp only [SecretV.at, foldedRows.V, ha.shape, hb.shape]
  exact (congrArg₂ (· + ·) q p).trans (by split_ifs <;> first | omega | simp)
theorem hp_changeStack {f Q} (h : Q () (o.put i (f o.stack[i]!), s) L) : hp A (changeStack.V i f) (o, s) L Q :=
  letI := A.judge; letI := decoded; hp_wp (wp_changeStack (Q := fun b p => Q b p L) h)
theorem hp_put {f Q} (held : i < o.stack.size) (h : o.Sure s L) (same : let z := o.stack[i]!
      ((f z).oracle, (f z).width, (f z).limbs) = (z.oracle, z.width, z.limbs) ∧ (f z).tested = z.tested ∧ (f z).promised = z.promised)
    (good : ∀ x (D : Decoding) μ, L.Allows x D μ → let z := o.stack[i]!
      z.Fine μ o.tie s → z.Ready μ → (f z).Fine μ o.tie s ∧ (f z).Ready μ ∧ (z.Owes μ o.tie → (f z).Owes μ o.tie))
    (g : let z := o.stack[i]!; Took o (o.put i (f z)) s s L L (fun _ _ => (f z).worth - z.worth) → Q () (o.put i (f z), s) L) :
    hp A (changeStack.V i f) (o, s) L Q := hp_changeStack (g (.put held h same.1 (same.2.1 ▸ id) (same.2.2 ▸ fun _ => id) good))
theorem serves_foldStack : Serves A (foldStack.V i sheet) o s L 0 0 fun _ o' s' _ =>
    o' = { o with sheets := o'.sheets, stack := o'.stack } ∧ s'.pending = s.pending := serves_took fun sure => by
  let _ := A.judge
  unfold foldStack.V
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_pure (hp_ite (fun _ => hp_pure ⟨.refl sure, rfl, rfl⟩) fun busy =>
    hp_bind (hp_lift (hp_wp (wp_require fun ok => ?_))))))))
  simp only [decide_eq_true_eq, List.all_eq_true, not_or, List.isEmpty_iff, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ok busy
  obtain ⟨D₀, μ₀, fine⟩ := sure.shape
  have held := inside_of_rows ok.2.1; have mem := stack_mem held; have good := (fine.stack.1 _ mem).1
  have pos := fine.state.2.1
  have put s z := Took.put (s := s) (z := z) (L := L) held
  set z := o.stack[i]!; obtain ⟨-, -, d, d', -⟩ := good.oracle ok.2.1
  refine hp_bind (hp_of (P := fun g p => ∃ s₁, p = (o, s₁) ∧ Gains s s₁ 0 ∧ (z.onFold = some g ∨ z.onFold = none ∧ z.blocks = []))
    (wp_getDM (fun e => wp_bind (wp_lift (wp_coins_all fun k _ _ size drawn => wp_pure ⟨_, rfl, (Gains.refl fine.state.1).to_at ..,
      .inr ⟨e, by_contra fun a => by simpa [e] using (good.blocks.2 a).2⟩⟩))) fun g e => ⟨_, rfl, .refl fine.state.1, .inl e⟩) ?_)
  rintro onFold _ ⟨s₁, rfl, g₁, was⟩
  refine hp_bind (hp_lift (hp_of (wp_blocks g₁.fine) fun blocks s₂ ⟨g₂, each⟩ => hp_bind (hp_of (wp_claimEach g₂.fine fun a m => ?_) ?_)))
  · have := Picks.lin (good.values.1 a.1.2 (List.mem_append_left _ (List.mem_map_of_mem (List.of_mem_zip m).1))).1; linear
  rintro - _ ⟨s₃, rfl, g₃⟩
  rw [List.forall₂_map_left_iff] at each
  have gain := (g₁.trans g₂).trans g₃; have w₃ := Took.gains sure gain
  have w₄ := (w₃.trans (put s₃ { z with blocks := z.blocks ++ blocks, valued := [], onFold := some onFold } w₃.sure rfl id (fun _ => id) fun h D μ u f r => ⟨{ f with
    values := ⟨fun x m => f.values.1 x (List.mem_append_right _ m), f.values.2⟩
    blocks := ⟨List.forall_mem_append.2 ⟨f.blocks.1, fun b m => ?_⟩, fun _ => ⟨(u.plain · |>.elim), rfl⟩⟩
    tied := (u.plain · |>.elim), live := (u.plain · |>.elim), shared := fun u => by simp_all }, ⟨r.1, by simp [ok.1]⟩,
    fun g => ⟨nofun, by simp [busy.2], g.2.2⟩⟩)).congr (δ' := fun _ _ => 0) fun h D μ u owes => ?_
  · refine hp_bind (hp_changeStack (hp_bind (hp_get (hp_ite (fun _ => ?_) fun _ => hp_pure ⟨w₄, rfl, gain.pending⟩))))
    have known := sure.opening.2 _ mem ok.2.1
    refine hp_bind (hp_layFolds w₄.sure known fun a _ L₅ w₅ k₅ ha => hp_bind (hp_layFolds w₅.sure ((w₅.after.grown w₅.sure).keeps known) fun b _ L₆ w₆ _ hb => ?_))
    replace ha := k₅ ▸ ha.after w₆.after
    have now z' := (put_at (z := z') held i).trans (if_pos rfl)
    refine hp_put (by simpa [Oracles.V.put] using held) w₆.sure ⟨rfl, rfl, rfl⟩ (fun h D μ u f r => ⟨{ f with laid := ?_ }, ⟨r.1, ?_⟩, id⟩) fun w =>
      ⟨(((w₄.trans w₅).trans w₆).trans w).congr fun _ _ _ _ _ => by simp only [add_zero, zero_add]; exact (sub_self _).symm, rfl, gain.pending⟩ <;> rintro _ ⟨⟩ <;> simp only [now]
    exacts [⟨ha.picks, ha.even, ha.shape, b, hb.picks, hb.shape, rfl⟩, ha.folds hb ⟨(dvd_mul_of_dvd_left (dvd_mul_right ..) _).trans d, d'⟩ u]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m; have := each.length_eq
    obtain ⟨u, v⟩ := (List.forall₂_iff_get.1 each).2 k (by omega) hk
    exact le_of_eq_of_le (congrArg₂ _ u v) (ok.2.2 _ (List.get_mem ..))
  · have zero := (fold_gain (μ := μ) each onFold z.rowValue).trans (List.sum_eq_zero (List.forall_mem_map.2 fun q m =>
      sum_eq_zero fun f _ => sum_eq_zero fun j lt => ?_))
    · have : z.onFold.elim 0 (fun g => ∑ f ∈ range 2, g f * foldOf z.blocks f z.rowValue) = ∑ f ∈ range 2, onFold f * foldOf z.blocks f z.rowValue := by
        rcases was with e | e <;> simp [e, foldOf]
      simp only [Stack.V.worth, this, Option.elim_some, foldOf_both, mul_add, sum_add_distrib, Pi.add_apply, Pi.zero_apply]
      exact zero.symm.trans ((by intros; ring : ∀ a b d e : F, a + b = 0 + 0 + b + (d + a + e - (d + e))) _ _ _ _)
    rw [mem_range, ((List.forall₂_iff_zip.1 each).2 m).2] at lt; dsimp only
    rw [(owes.stack _ mem).1 _ (List.of_mem_zip m).1 _ (Nat.mod_lt _ pos) _ (Nat.div_lt_of_lt_mul lt), add_assoc, Nat.div_add_mod]; simp
theorem serves_resumeFolds : Serves A resumeFolds.V o s L 0 0 fun _ o' s' L' => L' = L ∧ o' = { o with stack := o'.stack } ∧ s'.pending = s.pending :=
  serves_took fun sure => by
  let _ := A.judge
  refine hp_bind (hp_get (hp_then (hp_for (fun _ p L' => ∃ stack s₁, p = ({ o with stack }, s₁) ∧ L = L' ∧ Took o { o with stack } s s₁ L L (fun _ _ => 0) ∧
    s₁.pending = s.pending) ⟨_, _, rfl, rfl, .refl sure, rfl⟩ ?_) (by rintro _ _ _ ⟨_, _, rfl, rfl, g, p⟩; exact hp_pure ⟨g, rfl, rfl, p⟩)))
  rintro _ i _ _ _ _ ⟨stack, s₁, rfl, rfl, g, p⟩
  refine hp_bind (hp_get ?_); dsimp only
  cases e : stack[i]!.share with
  | none => exact hp_bind (hp_pure (hp_pure ⟨rfl, _, _, rfl, rfl, g, p⟩))
  | some y =>
    have held : i < stack.size := by by_contra a; rw [getElem!_neg stack i a] at e; cases e
    obtain ⟨D₀, μ₀, fine⟩ := g.sure.shape
    have good := (fine.stack.1 _ (stack_mem held)).1; have zero := good.shared (by simp [e])
    have := Picks.lin (good.values.1 y (by simp [e])).1
    simp only [Option.toList, List.forIn_cons, List.forIn_nil]; hp_step
    refine hp_wp (wp_coins_all fun k a b _ _ => ?_)
    hp_sure wp_claim (fine.state.1.at a b) (by linear)
    rintro _ s₂ ⟨gain, -⟩; have w := Took.gains g.sure gain.at
    refine hp_bind (hp_put held w.sure ⟨rfl, rfl, rfl⟩ (fun h D μ u f r => ⟨{ f with
      values := ⟨fun y m => f.values.1 y (List.mem_append_left _ (by simpa using m)), f.values.2⟩
      blocks := ⟨f.blocks.1, fun u => ⟨(f.blocks.2 u).1, rfl⟩⟩, live := (u.plain · |>.elim), shared := nofun }, r, fun g => ⟨g.1, nofun, g.2.2⟩⟩) fun w' => ?_)
    hp_step
    refine ⟨rfl, _, _, rfl, rfl, (g.trans ((w.trans w').congr (δ' := fun _ _ => 0) fun h D μ u owes => ?_)).congr (by simp), gain.pending.trans p⟩
    rw [swap_sums, sum_congr rfl fun f m => congrArg _ ((owes.stack _ (stack_mem held)).2.1 y e f (mem_range.1 m))]
    simp only [Stack.V.worth, zero, Option.elim_some, Pi.zero_apply, zero_mul, sum_const_zero]
    exact (by intros; ring : ∀ a b : F, 0 = -a + (a + b - (0 + b))) _ _
/-- What the value of the fold depends on. -/
def _root_.Readable.Stack.V.bare (z : Stack.V) : Stack.V := { z with promised := [], valued := [], onFold := none, share := none }
theorem serves_shareFolds : Serves A (shareFolds.V sheet) o s L 0 0 fun _ o' s' _ => Quiet o o' ∧ s'.Fixed (key o sheet) ∧ (o'.pool = o.pool ∧ o'.spare = o.spare) ∧
    ∀ z ∈ o'.stack, ∀ [Decoding], z.worth = 0 := serves_took fun sure => by
  let _ := A.judge
  let Shares (L : Ledger) (q : ℕ × SecretV) := q.2.Picks ∧ Even q.2.key ∧ ∀ h (D : Decoding) μ, L.Allows h D μ →
    ∀ f < 2, ∑ card ∈ range q.2.shape[0]!, q.2.at μ 1 [card, f] = foldOf o.stack[q.1]!.bare.blocks f o.stack[q.1]!.bare.rowValue
  refine hp_bind (hp_get (hp_then (hp_filterMapM (fun _ l p L' => ∃ sheets, p = ({ o with sheets }, s) ∧ Took o { o with sheets } s s L L' (fun _ _ => 0) ∧
    key { o with sheets } sheet = key o sheet ∧ ∀ q ∈ l, Shares L' q) ⟨_, rfl, .refl sure, rfl, by simp⟩ fun _ a _ l _ L₁ e g =>
      hp_optionMapM (fun _ => by simpa only [Option.toList, List.append_nil] using g) fun _ _ => ?_) ?_))
  · obtain ⟨_, rfl, g, k, old⟩ := g
    have at' : o.stack[a.2]? = some a.1 := by simpa using List.mem_zipIdx_iff_getElem?.1 (e ▸ (by simp) : a ∈ o.stack.toList.zipIdx)
    refine hp_bind (hp_lift (hp_wp (wp_require fun rows => hp_bind (hp_addFill g.sure ((g.after.grown g.sure).keeps (sure.opening.2 _ (Array.mem_of_getElem? at')
      (of_decide_eq_true rows))) (fun v l => Stacked.fold a.1.blocks l[1]! (Stacked.onCard a.1 v l[0]!)) fun y _ w ⟨picks, even, _⟩ ⟨_, k'⟩ shape has => ?_))))
    refine hp_bind (hp_lift (hp_ghost (hp_pure ⟨_, rfl, (g.trans w).congr (by simp), k'.trans k, List.forall_mem_append.2
      ⟨fun q m => (old q m).imp_right (.imp_right fun r h D μ u => r h D μ (w.after.allows h D μ u).1),
        List.forall_mem_singleton.2 ⟨picks, even, fun h D μ u f m => ?_⟩⟩⟩)))
    rw [show o.stack[a.2]! = a.1 by simp [getElem!_def, at'], funext (rowValue_eq (z := a.1.bare)), fold_sum, shape]
    exact sum_congr rfl fun card n => has h D μ u _ (by simpa [m] using n)
  rintro shares _ L₁ ⟨_, rfl, g, k, each⟩
  refine hp_then (serves_commit.took g.sure) fun _ ⟨o₂, s₂⟩ L₂ ⟨w, done⟩ => hp_then (hp_for (fun _ p L' => ∃ stack s₃, p = ({ o₂ with stack }, s₃) ∧ L₂ = L' ∧
    Took o₂ { o₂ with stack } s₂ s₃ L₂ L₂ (fun _ _ => 0) ∧ ∀ j : ℕ, stack[j]!.bare = o.stack[j]!.bare) ⟨_, _, rfl, rfl, .refl w.sure, fun j => ?_⟩ ?_) ?_
  · have := congrArg (·[j]?) done.stack
    simp only [Array.getElem?_map, getElem!_def] at this ⊢
    cases a : o₂.stack[j]? <;> cases b : o.stack[j]? <;> rw [a, b] at this <;> first | rfl | exact (congrArg Stack.V.bare (Option.some.inj this) :) | cases this
  · rintro _ a _ _ _ e ⟨stack, s₃, rfl, rfl, g₃, same⟩
    obtain ⟨px, ex, has⟩ := each a (by simp [e]); have := Picks.lin px; obtain ⟨D₀, μ₀, fine⟩ := g₃.sure.shape
    hp_sure wp_claim fine.state.1 (by linear)
    rename_i ok; rintro _ s₄ ⟨gain, fixed⟩
    simp only [Stack.idle.V, decide_eq_true_eq, List.isEmpty_iff] at ok
    have held := inside_of_some (o := { o₂ with stack }) ok.2; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ok.2; have w₄ := Took.gains g₃.sure gain
    replace has h D μ u := same a.1 ▸ has h D μ (w.after.allows h D μ u).1
    refine hp_bind (hp_put held w₄.sure ⟨rfl, rfl, rfl⟩ (fun h D μ u f r => ⟨{ f with
      values := ⟨by simp [ok.1.1, px, ex, fixed], f.values.2⟩, blocks := ⟨f.blocks.1, fun u => ⟨(f.blocks.2 u).1, rfl⟩⟩
      live := (u.plain · |>.elim), shared := fun _ => rfl }, r, fun g => ⟨g.1, by rintro _ ⟨⟩; exact has h D μ u, g.2.2⟩⟩) fun w' => hp_pure
      ⟨rfl, _, _, rfl, rfl, ((g₃.trans w₄).trans w').congr fun h D μ u _ => ?_, fun j => (congrArg _ (put_at held j)).trans (by rw [← same]; split <;> [subst j; skip] <;> rfl)⟩)
    rw [swap_sums, sum_congr rfl fun f m => congrArg _ (has h D μ u f (mem_range.1 m))]
    simp only [Stack.V.worth, hv, Option.elim_some, Option.get!_some, Pi.zero_apply, zero_mul, sum_const_zero]
    exact (by intros; ring : ∀ a b : F, 0 = 0 + a + (0 + b - (a + b))) _ _
  rintro _ _ _ ⟨stack, s₃, rfl, rfl, g₃, -⟩
  obtain ⟨D₀, μ₀, fine⟩ := g₃.sure.shape
  refine hp_bind (hp_get (hp_lift (hp_wp (wp_require fun ok => ⟨((g.trans w).trans g₃).congr (by simp), done.quiet,
    g₃.after.fixed _ (k ▸ done.fixed), done.pools, fun z m => ?_⟩))))
  obtain ⟨a, b⟩ := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 ok z m)
  obtain b | b := b.imp Option.isNone_iff_eq_none.1 (fine.stack.1 z m).1.shared <;> simp [Stack.V.worth, b, List.isEmpty_iff.1 a]
end Readable.Direct
