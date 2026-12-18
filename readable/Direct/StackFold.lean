-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Row weights, and the running folds. Cf. VCV-io and ArkLib (Copyright (c) 2026 Quang Dao; Copyright (c) 2024-2026 ArkLib Contributors; Apache-2.0) for a part. -/
import Direct.StackFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
def mixedRows {α} (l : List α) (A : α → ℕ → ℕ → F) (blocks : List Block.V) : F :=
  ((l.zip blocks).map fun q => ∑ f ∈ range 2, ∑ j ∈ range q.2.count, q.2.coins (q.2.count * f + j) * A q.1 f j).sum
def Blocked {α} (l : List α) (kept : α → Kept.V) (xs : List Oracle.V) (old : List Block.V) (c₀ : F) (A : α → ℕ → ℕ → F) (g : ℕ → ℕ → F)
    (blocks : List Block.V) : Prop := List.Forall₂ (fun a b => b.first = (kept a).first ∧ b.count = c * (kept a).rows) l blocks ∧
  (∀ x ∈ xs, (∀ b ∈ blocks, b.first + b.count ≤ x.rows) → old ++ blocks ≠ [] → x.Unfolds (old ++ blocks) 2 none) ∧
  (c₀ + mixedRows l A blocks = 0 → c₀ = 0 ∧ ∀ a ∈ l, ∀ f < 2, ∀ j < c * (kept a).rows, A a f j = 0) ∧
  ((∀ p < 2, foldOf (old ++ blocks) 0 (g p) = 0) → ∀ b ∈ old ++ blocks, ∀ j < b.count, ∀ p < 2, g p (b.first + j) = 0)
private theorem cut_up {a b m : ℕ} (k : b < m) : (m * a + b) / m = a ∧ (m * a + b) % m = b := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt k, Nat.mod_eq_of_lt k]; exact ⟨rfl, rfl⟩
private theorem below {a b n m : ℕ} (h : a < n) (k : b < m) : m * a + b < n * m := by nlinarith
/-- Fresh row weights: folds unfold, the constraints A are batched into c₀, and the gaps g under the first fold. -/
theorem wp_drawBlocks {α : Type} (l : List α) (kept : α → Kept.V) (xs : List Oracle.V) (old : List Block.V) (fine : s.Fine)
    (good : ∀ x ∈ xs, x.Fine ∧ x.code.points = 2 ∧ (old ≠ [] → x.Unfolds old 2 none)) (c₀ : F) (A : α → ℕ → ℕ → F) (g : ℕ → ℕ → F)
    (tied : (∀ p < 2, foldOf old 0 (g p) = 0) → ∀ b ∈ old, ∀ j < b.count, ∀ p < 2, g p (b.first + j) = 0) :
    wp (drawBlocks.V (xs.map (·.code)) (l.map kept)) s fun blocks s' => Gains s s' 0 ∧
      Blocked l kept xs old c₀ A g blocks := by
  unfold drawBlocks.V
  rw [List.zipIdx_map, List.mapM_map]
  refine wp_mono (wp_mapM (fun (done : List (α × ℕ)) blocks s' => Gains s s' 0 ∧ Blocked (done.map (·.1)) kept xs old c₀ A g blocks)
    ⟨.refl fine, .nil, fun x m _ => by simpa using (good x m).2.2, by simp [mixedRows], by simpa using tied⟩ fun done a _ bs t _ ⟨gain, h⟩ => ?_) (by simp)
  set n := c * (kept a.1).rows; let b (x : ℕ → ℕ) : Block.V := ⟨(kept a.1).first, n, { size := 2 * n, raw := x }⟩
  have draw u v : wp (V.coins (2 * n) (((xs.map (·.code)).map (·.mixRisk n)).sum + degreeRisk 2)) (t.at u v) fun k s' =>
      Gains s s' 0 ∧ Blocked (done.map (·.1) ++ [a.1]) kept xs old c₀ A g (bs ++ [⟨(kept a.1).first, n, k⟩]) := by
    refine wp_coins (fun x => (∀ y ∈ xs, (∀ d ∈ bs ++ [b x], d.first + d.count ≤ y.rows) → y.Unfolds (old ++ bs ++ [b x]) 2 none) ∧
      Batched (2 * n) (fun _ : Unit => c₀ + mixedRows (done.map (·.1)) A bs) (fun _ i => A a.1 (i / n) (i % n)) x ∧
      Batched (2 * n) (fun p : Fin 2 => foldOf (old ++ bs) 0 (g p)) (fun p i => if i < n then g p ((kept a.1).first + i) else 0) x)
      (fun few => luck_both ?_ (degreeRisk_add 1 1 ▸ luck_both (luck_linear _ _ few) (luck_linear _ _ few))) fun x _ _ ⟨e₁, e₂, e₃⟩ => ?_
    · rw [List.map_map]
      refine (Pr_mono fun raw e => by simpa only [not_forall, exists_prop] using e).trans (Pr_list xs (fun y raw =>
        (∀ d ∈ bs ++ [b (raw 0)], d.first + d.count ≤ y.rows) ∧ ¬ y.Unfolds (old ++ bs ++ [b (raw 0)]) 2 none) _ fun y m => ?_)
      by_cases fit : (∀ d ∈ bs, d.first + d.count ≤ y.rows) ∧ (kept a.1).first + n ≤ y.rows
      · exact (Pr_mono fun _ => And.right).trans ((luck_mix (good y m).1 (good y m).2.1 (h.2.1 y m fit.1) fit.2 few).trans (by simp [Code.mixRisk, (good y m).2.1]))
      · exact (Pr_mono fun raw e => fit ⟨fun d u => e.1 d (by simp [u]), e.1 (b (raw 0)) (by simp)⟩).trans (Pr_false.trans_le zero_le)
    have split (y : ℕ → F) : ∑ i ∈ range (2 * n), (b x).coins i * y i = ∑ f ∈ range 2, ∑ j ∈ range n, (b x).coins (n * f + j) * y (n * f + j) :=
      sum_range_mul _ 2 n
    refine ⟨gain.to_at .., List.rel_append h.1 (.cons ⟨rfl, rfl⟩ .nil), fun y m u _ => List.append_assoc .. ▸ e₁ y m u, fun e => ?_, fun e => ?_⟩
    · obtain ⟨u, v⟩ := e₂ (fun _ => by
        rw [← e, mixedRows, mixedRows, List.zip_append h.1.length_eq, List.map_append, List.sum_append, add_assoc]
        refine congrArg _ (congrArg _ ((split _).trans (Eq.symm ((add_zero _).trans (sum_congr rfl fun f _ => sum_congr rfl fun j m => ?_)))))
        simp only [cut_up (show j < n from mem_range.1 m)]; rfl) ()
      refine ⟨(h.2.2.1 u).1, List.forall_mem_append.2 ⟨(h.2.2.1 u).2, List.forall_mem_singleton.2 fun f hf j hj => ?_⟩⟩
      simpa only [cut_up (show j < n from hj)] using v _ (below hf hj)
    · have := e₃ fun p => by
        refine Eq.trans ?_ (e p p.2); rw [← List.append_assoc, foldOf_both _ [_]]
        refine congrArg _ ((split _).trans ?_)
        simp only [sum_range_succ, range_zero, sum_empty, foldOf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_zero, zero_add, mul_one]
        exact congrArg₂ _ (sum_congr rfl fun j m => by rw [if_pos (mem_range.1 m)]) (sum_eq_zero fun j _ => by rw [if_neg (by omega), mul_zero])
      rw [← List.append_assoc]
      refine List.forall_mem_append.2 ⟨h.2.2.2 fun p hp => (this ⟨p, hp⟩).1, List.forall_mem_singleton.2 fun j (hj : j < n) p hp => ?_⟩
      simpa only [if_pos hj] using (this ⟨p, hp⟩).2 j (by omega)
  rw [List.map_append]
  exact wp_bind (wp_pure (wp_ite (fun _ => wp_bind (wp_newWork (wp_then (draw _ _) fun _ _ q => wp_pure q))) fun _ => wp_then (draw t.unread t.opened) fun _ _ q => wp_pure q))

theorem Picks.lin {x : SecretV} (h : x.Picks) (l) : Lin fun y => x.entry y l := let ⟨_, e⟩ := h; by simp only [e]; exact Lin.id.at _
/-- Claims in a loop. -/
theorem wp_claimEach [Judge] {α σ : Type} {l : List α} {x : α → SecretV} {w : α → Values → F} {o : σ} (fine : s.Fine) (lin : ∀ a ∈ l, Lin fun y => w a ((x a).entry y)) :
    wp (forIn l PUnit.unit fun a _ => (do StateT.lift (V.claim (x a) (w a) 1); pure (.yield .unit) : StateT σ V _)) (o, s) fun _ p =>
      ∃ s', p = (o, s') ∧ Gains s s' fun μ => (l.map fun a => w a ((x a).at μ)).sum :=
  wp_for (fun l p => ∃ s', p = (o, s') ∧ Gains s s' fun μ => (l.map fun a => w a ((x a).at μ)).sum) ⟨_, rfl, .refl fine⟩ fun _ a _ _ e ⟨_, u, h⟩ => u ▸
    wp_bind (wp_lift (wp_mono (wp_claim h.fine (lin a (by simp [e]))) fun _ _ g => wp_pure ⟨rfl, _, rfl, (h.trans g.1).congr fun _ => by simp⟩))
/-- What a fold gains: the new rows' values, less the committed ones. -/
theorem fold_gain [Decoding] {l : List (Kept.V × SecretV)} {blocks} (h : List.Forall₂ (fun a (b : Block.V) => b.first = a.1.first ∧ b.count = c * a.1.rows) l blocks)
    (onFold v : ℕ → F) : ∑ f ∈ range 2, onFold f * foldOf blocks f v + ((l.zip blocks).map fun q => -∑ f ∈ range 2, ∑ row ∈ range q.1.1.rows,
      ∑ card ∈ range c, onFold f * q.2.coins (q.2.count * f + c * row + card) * q.1.2.at μ 1 [card, row]).sum =
    mixedRows l (fun a f j => onFold f * (v (a.1.first + j) - a.2.at μ 1 [j % c, j / c])) blocks := by
  induction h with
  | nil => simp [foldOf, mixedRows]
  | @cons a b _ _ e _ ih =>
    simp only [mixedRows, foldOf, List.zip_cons_cons, List.map_cons, List.sum_cons, mul_add, sum_add_distrib] at ih ⊢
    rw [← ih, add_add_add_comm, ← sub_eq_add_neg, ← sum_sub_distrib]
    refine congrArg (· + _) (sum_congr rfl fun f _ => ?_)
    rw [mul_sum, e.1]; generalize b.count * f = k
    rw [e.2, mul_comm c, sum_range_mul, sum_range_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun row _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun card m => by rw [(cut_up (mem_range.1 m)).1, (cut_up (mem_range.1 m)).2, add_assoc]; ring
theorem wp_layFolds {x blocks first n Q} (h : wp (Sheet.add.V sheet [2, n]) (o, s) Q) : wp (layFolds.V x blocks sheet first n) (o, s) Q :=
  wp_then h fun _ ⟨_, _⟩ q => wp_bind (wp_lift (wp_ghost (wp_pure q)))
theorem spec_foldStack {i} : Spec (foldStack.V i sheet) μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending := by
  intro r fine
  unfold foldStack.V
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_pure (wp_ite (fun _ => wp_pure ⟨μ, later_refl, fine, ⟨rfl, rfl⟩, fun h => ⟨h, trivial⟩⟩) fun busy =>
    wp_bind (wp_lift (wp_require fun ok => ?_)))))))
  simp only [decide_eq_true_eq, List.all_eq_true, not_or, List.isEmpty_iff, Bool.not_eq_true, Option.isSome_eq_false_iff] at ok busy
  have inside := inside_of_rows ok.2.1; obtain ⟨good, tested⟩ := fine.stack.1 _ (stack_mem inside)
  have put s z := And.intro (put_fine (μ := μ) (s := s) (z := z) inside) (And.intro (put_later (μ := μ) (s := s) (z := z) inside) (put_holds (μ := μ) (s := s) (z := z) (r := r) inside))
  set z := o.stack[i]!; obtain ⟨code, two, -⟩ := good.oracle ok.2.1
  refine wp_then (P := fun g p => ∃ s', p = (o, s') ∧ Gains s s' 0 ∧ (∃ f < 2, g f ≠ 0) ∧ (z.onFold = some g ∨ z.onFold = none ∧ z.blocks = []))
    (wp_getDM (fun e => wp_bind (wp_lift (wp_coins_all fun k _ _ size drawn => wp_pure ⟨_, rfl, (Gains.refl fine.state.1).to_at ..,
      ⟨0, two_pos, (drawn.ne _).1⟩, .inr ⟨e, by_contra fun a => by simpa [e] using (good.blocks.2 a).2⟩⟩)))
      fun g e => ⟨_, rfl, .refl fine.state.1, (good.live trivial).1 g e busy.2, .inl e⟩) ?_
  rintro onFold _ ⟨s₁, rfl, g₁, alive, was⟩
  refine wp_bind (wp_lift (wp_mono (wp_drawBlocks z.valued (·.1) [z.oracle] z.blocks g₁.fine (by simpa [code, two] using fun a => (good.blocks.2 a).1 trivial)
    (s.worth μ + o.worth μ + r) (fun a f j => onFold f * (z.rowValue (a.1.first + j) - a.2.at μ 1 [j % c, j / c]))
    (fun p => o.tie.elim 0 (·.gap μ z.oracle p)) (by cases e : o.tie; simp; exact good.tied trivial _ e)) ?_))
  rintro blocks s₂ ⟨g₂, each, unfolds, batch, tied⟩
  refine wp_then (wp_claimEach g₂.fine fun a m => ?_) ?_
  · have := Picks.lin (good.values.1 a.1.2 (List.mem_append_left _ (List.mem_map_of_mem (List.of_mem_zip m).1))).1; linear
  rintro - _ ⟨s₃, rfl, g₃⟩
  have gain := (g₁.trans g₂).trans g₃; obtain ⟨fine₃, later₃⟩ := fine_gains fine gain
  have fit : ∀ b ∈ blocks, b.first + b.count ≤ z.oracle.rows := fun b m => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m; have := each.length_eq
    obtain ⟨u, v⟩ := (List.forall₂_iff_get.1 each).2 k (by omega) hk
    exact le_of_eq_of_le (congrArg₂ _ u v) (ok.2.2 _ (List.get_mem ..))
  obtain ⟨a, b, d⟩ := put s₃ { z with blocks := z.blocks ++ blocks, valued := [], onFold := some onFold }
  have good₃ := (fine₃.stack.1 _ (stack_mem inside)).1
  have fine₄ := a fine₃ { good₃ with
    values := ⟨fun x m => good₃.values.1 x (List.mem_append_right _ m), good₃.values.2⟩
    blocks := ⟨List.forall_mem_append.2 ⟨good.blocks.1, fit⟩, fun u => ⟨fun _ => unfolds _ (by simp) fit u, rfl⟩⟩
    tied := fun _ x e => by rw [show o.tie = some x from e] at tied; exact tied
    live := fun _ => ⟨by rintro _ ⟨⟩ -; exact alive, fun _ => (good.live trivial).2 (was.elim (by simp [·]) fun e => .inr fun u => busy.1 ⟨by simp_all, e.2⟩)⟩
    shared := fun u => by simp_all } tested (fine₃.named.2 _ (stack_mem inside) :)
  have back (h : Oracles.V.Holds μ (o.put i { z with blocks := z.blocks ++ blocks, valued := [], onFold := some onFold }) s₃ r) : o.Holds μ s r := by
    obtain ⟨e, own, others⟩ := (d rfl).1 h
    obtain ⟨u, v⟩ := batch (by
      rw [← fold_gain each, ← e, gain.worth]
      have : z.onFold.elim 0 (fun g => ∑ f ∈ range 2, g f * foldOf z.blocks f z.rowValue) = ∑ f ∈ range 2, onFold f * foldOf z.blocks f z.rowValue := by
        rcases was with e | e <;> simp [e, foldOf]
      simp only [Stack.V.worth, this, Option.elim_some, foldOf_both, mul_add, sum_add_distrib, Pi.add_apply, Pi.zero_apply]
      exact (by intros; ring : ∀ a b d e f g h : F, a + b + d + (e + f) = a + (0 + 0 + f) + b + (d + (g + e + h) - (g + h))) _ _ _ _ _ _ _)
    refine ⟨u, (owes_gains fine gain).1 ((owes_at inside).2 ⟨⟨fun q m card x row y => ?_, fun a m => (nomatch (Option.isNone_iff_eq_none.1 busy.2).symm.trans m), own.2.2⟩, others⟩)⟩
    obtain ⟨f, hf, ne⟩ := alive
    have := v q m f hf _ ((below y x).trans_eq (mul_comm ..))
    simp only [cut_up x, mul_eq_zero_iff_left ne, sub_eq_zero, ← add_assoc] at this
    exact this.symm
  have later₄ := later_trans later₃ (b rfl)
  refine wp_bind (wp_changeStack (wp_bind (wp_get (wp_ite (fun _ => ?_) fun _ => wp_pure ⟨μ, later₄, fine₄, ⟨rfl, rfl⟩, fun h => ⟨by simpa using back (by simpa using h), trivial⟩⟩))))
  refine wp_bind (wp_layFolds (spec_add.use r fine₄ ?_)); rintro x _ o₅ s₅ l₅ fine₅ ⟨rfl, q₅, px, ex, -, -, sx, -⟩ h₅
  refine wp_bind (wp_layFolds (spec_add.use r fine₅ ?_)); rintro y _ o₆ s₆ l₆ fine₆ ⟨rfl, q₆, py, -, -, -, sy, -⟩ h₆
  have later₆ := later_trans later₄ (later_trans l₅ l₆); obtain ⟨size, same⟩ := later_stack later₆ i
  have e : o₆.stack[i]!.oracle = z.oracle := congrArg (·.1) same
  have inside := inside.trans_eq size.symm; obtain ⟨good₆, tested₆⟩ := fine₆.stack.1 _ (stack_mem inside)
  refine wp_changeStack ⟨_, later_trans later₆ (put_later inside rfl), put_fine inside fine₆
    { good₆ with laid := by rintro _ ⟨⟩; exact ⟨px, ex, e ▸ sx, y, py, e ▸ sy, e ▸ rfl⟩ } tested₆ (fine₆.named.2 _ (stack_mem inside) :),
    ⟨rfl, q₆.2.2.1.trans q₅.2.2.1⟩, fun h => ⟨?_, trivial⟩⟩
  obtain ⟨u, v⟩ := (put_holds inside (by rfl)).1 h
  simp only [Pi.zero_apply, add_zero] at h₅ h₆ u ⊢
  exact back (h₅ (h₆ ⟨(congrArg _ (add_sub_cancel_right ..).symm).trans u, (owes_at inside).2 v⟩).1).1
end Readable.Direct
