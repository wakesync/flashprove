-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Claims on kept oracles, shares of folds and the tie. -/
import Direct.StackFold
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
def InLines (t : Placement) (a b : ArrV) : Prop := let lines := a.shape[1]!; let line := t.rows * t.pitch / lines
  lines ∣ t.rows * t.pitch ∧ Arr.size.V b ≤ line ∧ (Arr.size.V b = line ∨ lines = t.rows)
/-- The claim is on the tensor's padded rows, cut into lines. -/
theorem exact_claimKept [Judge] {k : Kept.V} {number} {a b : ArrV} {onLimb : Option ArrV} (ha : a.shape = [c, a.shape[1]!]) (hb : b.shape.length = 1) :
    let t := k.tensors[number]!; let z := o.stack[k.stack]!
    Exact (Kept.claim.V k number a b onLimb) o s (fun _ => ∑ card ∈ range c, ∑ line ∈ range a.shape[1]!, ∑ i ∈ range b.shape[0]!, ∑ l ∈ range z.limbs,
      a [card, line] * b [i] * onLimb.elim (if l = 0 then 1 else 0) (· [l]) *
        z.read (Kept.place.V k) t.part card l (t.first + t.rows * t.pitch / a.shape[1]! * line + i)) (fun _ _ => 0)
    fun _ o' s' => number < k.tensors.length ∧ o' = { o with rowClaims := o'.rowClaims } ∧ s' = s ∧ InLines t a b := by
  intro t z _ _ _
  obtain ⟨n, hn⟩ := List.length_eq_one_iff.1 hb
  refine wp_elim (fun _ => wp_lift wp_fail) fun t' e => wp_bind (wp_lift (wp_require fun ok => wp_bind (wp_lift (wp_define fun a' sa va =>
    wp_bind (wp_lift (wp_define fun b' sb vb => wp_modifyGet fun μ fine => ?_))))))
  obtain rfl : t = t' := by simp [t, e]
  set line := t.rows * t.pitch / a.shape[1]!
  have le : n ≤ line := by simpa [Arr.size.V, hn] using (of_decide_eq_true ok).2.1
  have pad : (Arr.padded.V b line).shape = [line] ∧ ∀ i < line, Arr.padded.V b line [i] = if i < n then b [i] else 0 := by
    unfold Arr.padded.V; clear_value line; clear ha va; split <;> simp_all +contextual
  refine ⟨later_of .refl, { fine with }, ⟨(List.getElem?_eq_some_iff.1 e).1, rfl, rfl, (of_decide_eq_true ok :)⟩, fun r => and_congr (Eq.congr_left ?_) ⟨fun h => { h with }, fun h => { h with }⟩⟩
  simp only [Oracles.V.worth, List.map_cons, List.sum_cons, RowClaim.V.worth, sa, sb, pad.1, Arr.size.V, List.prod_singleton, hn]
  refine (by rintro a b d e f _ t rfl; ring : ∀ a b d e f g t : F, d = g → a + (b + (d + e) + t) + (f + 0) = a + (b + e + t) + (f + g)) _ _ _ _ _ _ _
    (sum_congr rfl fun card x => sum_congr rfl fun l y => Eq.symm (sum_subset_zero_on_sdiff (range_subset_range.2 le) (fun i m => ?_) fun i m => ?_))
  all_goals simp only [mem_sdiff, mem_range] at x y m
  · simp [vb [i] (by simp [pad.1, m.1]), pad.2 i m.1, show ¬ i < n from m.2]
  · rw [vb [i] (by simp [pad.1, m.trans_le le]), pad.2 i (m.trans_le le), if_pos (show i < n from m), va _ (by rw [ha]; exact .cons x (.cons y .nil))]
    cases onLimb <;> rfl
theorem spec_claimKept {k : Kept.V} {number} {a b : ArrV} {onLimb : Option ArrV} (ha : a.shape = [c, a.shape[1]!]) (hb : b.shape.length = 1) :
    let t := k.tensors[number]!; let z := o.stack[k.stack]!
    Spec (Kept.claim.V k number a b onLimb) μ o s (∑ card ∈ range c, ∑ line ∈ range a.shape[1]!, ∑ i ∈ range b.shape[0]!, ∑ l ∈ range z.limbs,
      a [card, line] * b [i] * onLimb.elim (if l = 0 then 1 else 0) (· [l]) *
        z.read (Kept.place.V k) t.part card l (t.first + t.rows * t.pitch / a.shape[1]! * line + i)) 0
    fun _ μ' o' s' => μ' = μ ∧ number < k.tensors.length ∧ o' = { o with rowClaims := o'.rowClaims } ∧ s' = s ∧ InLines t a b := Exact.spec μ fun [_] => exact_claimKept ha hb
theorem exact_closeTame [Judge] {k : Kept.V} (plain : k.Tame) :
    Exact (Kept.close.V k) o s (fun _ => 0) (fun _ _ => 0) fun _ o' s' => s' = s ∧ o' = { o with closing := o.closing ++ [k] } :=
  fun _ _ => wp_modifyGet fun μ fine => ⟨later_of .refl, { fine with claims := ⟨List.forall_mem_append.2 ⟨fine.claims.1, by simpa using plain⟩, fine.claims.2⟩ },
    ⟨rfl, rfl⟩, fun r => and_congr .rfl ⟨fun h => { h with }, fun h => { h with }⟩⟩
theorem exact_close [Judge] {k : Kept.V} (plain : k.tiling.isNone) :
    Exact (Kept.close.V k) o s (fun _ => 0) (fun _ _ => 0) fun _ o' s' => s' = s ∧ o' = { o with closing := o.closing ++ [k] } :=
  fun [_] => exact_closeTame (k.tame plain)
theorem spec_close {k : Kept.V} (plain : k.tiling.isNone) : Spec (Kept.close.V k) μ o s 0 0 fun _ μ' o' s' =>
    μ' = μ ∧ s' = s ∧ o' = { o with closing := o.closing ++ [k] } := Exact.spec μ fun [_] => exact_close plain

/-- From o, s to a later state, without gains. -/
def Unchanged (μ : Meanings) (o : Oracles.V) (s : State) (r : F) (μ' : Meanings) (p : Oracles.V × State) : Prop :=
  o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ Quiet o p.1 ∧ (p.1.Holds μ' p.2 r → o.Holds μ s r)
theorem Unchanged.refl {r} (h : o.Fine μ s) : Unchanged μ o s r μ (o, s) := ⟨later_refl, h, by simp [Quiet], id⟩
theorem Unchanged.trans {r μ' μ'' p q} (h : Unchanged μ o s r μ' p) (g : Unchanged μ' p.1 p.2 r μ'' q) : Unchanged μ o s r μ'' q :=
  ⟨later_trans h.1 g.1, g.2.1, by have := h.2.2.1; have := g.2.2.1; simp_all [Quiet], h.2.2.2 ∘ g.2.2.2⟩
theorem inside_of_some {i} (h : o.stack[i]!.onFold.isSome) : i < o.stack.size := by
  by_contra a; rw [getElem!_neg o.stack i a] at h; cases h
theorem swap_sums (n : ℕ) (g : ℕ → F) (y : Values) : ∑ card ∈ range n, ∑ f ∈ range 2, g f * y [card, f] = ∑ f ∈ range 2, g f * ∑ card ∈ range n, y [card, f] := by
  simp only [mul_sum]; exact sum_comm
theorem spec_shareFolds : Spec (shareFolds.V sheet) μ o s 0 0 fun _ _ o' _ => Quiet o o' ∧ ∀ z ∈ o'.stack, z.worth = 0 := by
  intro r fine; simp only [Pi.zero_apply, add_zero]
  refine wp_bind (wp_get (wp_then (wp_filterMapM (fun _ l p => Unchanged μ o s r μ p ∧ ∀ q ∈ l, q.2.Picks ∧ Even q.2.key) ⟨.refl fine, by simp⟩
    fun _ a _ l p _ h => wp_optionMapM (fun _ => by simpa using h) fun _ _ => wp_bind (wp_lift (wp_require fun _ =>
      wp_bind (spec_add.use r h.1.2.1 ?_)))) fun shares p h => ?_))
  · rintro x _ o' s' l f ⟨rfl, q, px, ex, -⟩ b
    refine wp_bind (wp_lift (wp_ghost ?_))
    exact wp_pure ⟨h.1.trans ⟨l, f, q, fun u => by simpa using (b (by simpa using u)).1⟩, List.forall_mem_append.2 ⟨h.2, by simpa using ⟨px, ex⟩⟩⟩
  refine wp_bind (spec_commit.use r h.1.2.1 fun _ μ' o' s' l f q b => wp_then (wp_for (fun _ => Unchanged μ o s r μ')
    (h.1.trans ⟨l, f, q.1, fun u => by simpa using (b (by simpa using u)).1⟩) fun _ a _ ⟨o₁, s₁⟩ e g => ?_) fun _ p g => ?_)
  · obtain ⟨px, ex⟩ := h.2 a (by simp [e]); have := Picks.lin px
    refine wp_bind (wp_get (wp_bind (wp_lift (wp_require fun ok => wp_bind (wp_lift (wp_mono (wp_claim g.2.1.state.1 (by linear))
      fun _ s₂ ⟨gain, fixed⟩ => wp_bind (wp_changeStack (wp_pure ⟨rfl, g.trans ?_⟩))))))))
    simp only [Stack.idle.V, decide_eq_true_eq, List.isEmpty_iff] at ok
    have inside := inside_of_some ok.2; obtain ⟨fine₂, later⟩ := fine_gains g.2.1 gain; obtain ⟨good, tested⟩ := fine₂.stack.1 _ (stack_mem inside)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ok.2
    refine ⟨later_trans later (put_later inside rfl), put_fine inside fine₂ { good with
      values := ⟨by simp [ok.1.1, px, ex, fixed], good.values.2⟩, blocks := ⟨good.blocks.1, fun u => ⟨(good.blocks.2 u).1, rfl⟩⟩
      live := fun u => ⟨by simp, fun _ => (good.live u).2 (.inl ok.2)⟩, shared := fun _ => rfl } tested (fine₂.named.2 _ (stack_mem inside) :),
      by simp [Quiet, Oracles.V.put], fun u => ?_⟩
    obtain ⟨u, own, others⟩ := (put_holds inside (by rfl)).1 u
    refine ⟨?_, (owes_gains g.2.1 gain).1 ((owes_at inside).2 ⟨⟨own.1, by simp [Option.isNone_iff_eq_none.1 ok.1.2.2.2.1], own.2.2⟩, others⟩)⟩
    rw [gain.worth, swap_sums, sum_congr rfl fun f m => congrArg _ (own.2.1 _ rfl f (mem_range.1 m))] at u
    simp only [Stack.V.worth, hw, ok.1.2.1, Option.elim_some, Option.get!_some, Pi.zero_apply, zero_mul, sum_const_zero, List.map_nil, List.sum_nil] at u
    exact (by intros; ring : ∀ a b d e : F, a + d + e = a + b + d + (e + (0 + 0) - (b + 0))) _ _ _ _ |>.trans u
  refine wp_bind (wp_get (wp_lift (wp_require fun ok => ⟨μ', g.1, g.2.1, ⟨g.2.2.1, fun z m => ?_⟩, fun u => ⟨g.2.2.2 u, trivial⟩⟩)))
  obtain ⟨a, b | b⟩ := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 ok z m)
  · simp_all [Stack.V.worth]
  · simp_all [Stack.V.worth, (g.2.1.stack.1 z m).1.shared b]
theorem spec_resumeFolds : Spec resumeFolds.V μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ Quiet o o' := by
  intro r fine; simp only [Pi.zero_apply, add_zero]
  refine wp_bind (wp_get (wp_then (wp_for (fun _ => Unchanged μ o s r μ) (.refl fine) fun _ i _ ⟨o₁, s₁⟩ _ g => wp_bind (wp_get ?_))
    fun _ _ g => wp_pure ⟨μ, g.1, g.2.1, ⟨rfl, g.2.2.1⟩, fun u => ⟨g.2.2.2 u, trivial⟩⟩))
  cases e : o₁.stack[i]!.share with
  | none => exact wp_bind (wp_pure (wp_pure ⟨rfl, g⟩))
  | some x =>
    have inside : i < o₁.stack.size := by by_contra a; rw [getElem!_neg o₁.stack i a] at e; cases e
    have good := (g.2.1.stack.1 _ (stack_mem inside)).1; have zero := good.shared (by simp [e])
    have := Picks.lin (good.values.1 x (by simp [e])).1
    rw [Option.toList_some, List.forIn_cons]
    refine wp_bind (wp_bind (wp_bind (wp_lift (wp_coins (Batched 2 (fun _ : Unit => s₁.worth μ + o₁.worth μ + r) fun _ f =>
      foldOf o₁.stack[i]!.blocks f o₁.stack[i]!.rowValue - ∑ card ∈ range x.shape[0]!, x.at μ 1 [card, f]) (luck_linear _ _) fun raw _ _ batch => ?_))))
    refine wp_bind (wp_lift (wp_mono (wp_claim (by exact g.2.1.state.1) (by linear)) fun _ s₂ ⟨gain, _⟩ => wp_bind (wp_changeStack (wp_pure ?_))))
    refine wp_pure (wp_pure ⟨rfl, g.trans ?_⟩)
    replace gain := gain.at
    obtain ⟨fine₂, later⟩ := fine_gains g.2.1 gain; obtain ⟨good, tested⟩ := fine₂.stack.1 _ (stack_mem inside)
    refine ⟨later_trans later (put_later inside rfl), put_fine inside fine₂ { good with
      values := ⟨fun y m => good.values.1 y (List.mem_append_left _ (by simpa using m)), good.values.2⟩
      blocks := ⟨good.blocks.1, fun u => ⟨(good.blocks.2 u).1, rfl⟩⟩
      live := fun u => ⟨by rintro _ ⟨⟩ -; exact ⟨0, two_pos, (coinOf_ne _).1⟩, fun _ => (good.live u).2 (.inl (by simp [zero]))⟩, shared := nofun }
      tested (fine₂.named.2 _ (stack_mem inside) :), by simp [Quiet, Oracles.V.put], fun u => ?_⟩
    obtain ⟨u, own, others⟩ := (put_holds inside (by rfl)).1 u
    obtain ⟨a, b⟩ := batch (fun _ => by
      rw [gain.worth, swap_sums] at u
      simp only [Stack.V.worth, zero, Option.elim_some, Pi.zero_apply, zero_mul, sum_const_zero] at u
      simp only [mul_sub, sum_sub_distrib]
      exact (by intros; ring : ∀ a b d e f g : F, a + d + e + (f - b) = a + -b + d + (e + (f + g) - (0 + g))) _ _ _ _ _ _ |>.trans u) ()
    exact ⟨a, (owes_gains g.2.1 gain).1 ((owes_at inside).2 ⟨⟨own.1, by rw [e]; rintro _ ⟨⟩ f m; exact (sub_eq_zero.1 (b f m)).symm, own.2.2⟩, others⟩)⟩

/-- The rows of the copy: pads from the tie, entries from the first table. -/
def copiedRows [Decoding] (μ : Meanings) (pads : Words) (first : Oracle.V) : Values := fun l => let e := l[0]!; let row := l[1]!
  if e < first.code.randomness then μ pads.key [row % c, row / c, e - first.code.padStart] else first.value l
theorem spec_tie {first : Oracle.V} : Spec (tie.V first) μ o s 0 0 fun x μ' o' s' => o'.tie = some x ∧
    x.points.shape = [2] ∧ x.answers.shape = [2, first.rows] ∧ c * x.pads.places = first.rows ∧
    x.pads.width = first.code.randomness - first.code.padStart ∧ o'.stack = o.stack ∧ Even x.pads.key ∧ s'.Fixed x.pads.key ∧
    x.rows = some (clip (tops [first.code.randomness + first.code.length, first.rows]) (copiedRows μ' x.pads first)) := by
  intro r fine
  unfold tie.V; show wp _ _ _; wp_steps; rename_i ok
  simp only [decide_eq_true_eq, Option.isNone_iff_eq_none, Array.all_eq_true_iff_forall_mem, List.isEmpty_iff] at ok
  refine spec_commitWords.use r fine fun all μ' o₁ s₁ l f ⟨t, st, sizes, keys⟩ b => ?_
  refine wp_listCases (fun _ => wp_lift wp_fail) fun pads _ e => wp_listCases (fun _ => ?_) fun _ _ _ => wp_lift wp_fail
  subst_vars
  refine wp_bind (wp_lift (wp_bind (wp_hide (copiedRows μ' pads first) (wp_bind (wp_newWork (wp_bind (wp_fresh fun n le => ?_)))))))
  refine wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun z sz _ _ _ => wp_pure (wp_bind (wp_lift (wp_send fun y sy _ => ?_)))))
  refine wp_bind (wp_modifyGet (wp_pure ?_))
  have gain := (f.state.1.more (n := n + 1) (Nat.le_succ_of_le le)).to_at none false
  replace l := later_trans l (fine_gains f gain).2; replace b := b ∘ (add_zero (r + 0) ▸ (holds_gains f gain).1); replace f := (fine_gains f gain).1
  obtain ⟨ev, fx, -⟩ := keys pads (by simp); replace fx := gain.keeps _ fx; simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq] at sizes
  refine ⟨μ', { l with tie := by simp [ok.2.1] }, { f with stack := ⟨fun z m => (f.stack.1 z m).imp_left fun g =>
      { g with tied := by simp [ok.2.2 z (st ▸ m)] }, by rintro _ ⟨⟩; exact ⟨ev, fx⟩⟩ },
    ⟨rfl, sz, sy, sizes.1.1 ▸ Nat.mul_div_cancel' ok.1, sizes.1.2, st, ev, fx, rfl⟩, fun h => b ⟨h.1, { h.2 with stack := fun z m => ?_ }⟩⟩
  exact (h.2.stack z m).imp_right (.imp_right fun g u row v => ⟨(g u row v).1, by simp [t, ok.2.1]⟩)
end Readable.Direct
