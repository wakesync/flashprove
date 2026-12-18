-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- twoRows on twins. -/
import Direct.Twins.Rows
import Direct.Batching
import Direct.StageRowsCells
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
variable [Setting] {H α β : Type} {μ : H → Meanings} {s s' s'' : State} {o : Oracles.V} {rows : ℕ}
/-- The secret means f within its shape, and 0 outside. -/
def Boxed (μ : Meanings) (x : SecretV) (f : Values) : Prop := ∀ l, μ x.key l = if InBox l x.shape then f l else 0
/-- Terms worth d were taken off the claim, under each of these meanings. -/
def TookRows (μ : H → Meanings) (s s' : State) (d : H → F) : Prop := ∃ δ, Gains s s' δ ∧ ∀ h, δ (μ h) = -d h
theorem TookRows.trans {d e} (a : TookRows μ s s' d) (b : TookRows μ s' s'' e) : TookRows μ s s'' (d + e) :=
  let ⟨_, g, a⟩ := a; let ⟨_, g', b⟩ := b; ⟨_, g.trans g', fun h => by simp [a, b, add_comm]⟩
theorem TookRows.fine {d} (a : TookRows μ s s' d) : s'.Fine := let ⟨_, g, _⟩ := a; g.fine
theorem TookRows.congr {d e} (a : TookRows μ s s' d) (h : ∀ x, d x = e x) : TookRows μ s s' e := funext h ▸ a
/-- A table with its row values, each with its meaning on (card, j1, j2, row). -/
abbrev Valued (H : Type) := Placed.V × List (SecretV × (H → ℕ → ℕ → ℕ → ℕ → F))
def Valued.bare (q : Valued H) : Placed.V × List SecretV := (q.1, q.2.map (·.1))
def Valued.shape (q : Valued H) (rows : ℕ) : List ℕ := [Setting.parameters.cards, q.2.length, q.1.toTable.J1, q.1.toTable.J2, rows]
def Valued.operand (q : Valued H) (h : H) : Values := fun l => q.2[l.getD 1 0]?.elim 0 (·.2 h (l.getD 0 0) (l.getD 2 0) (l.getD 3 0) (l.getD 4 0))
/-- Row values lie on the table's rows, or on those of the whole copy. -/
def Valued.Means (μ : H → Meanings) (rows : ℕ) (q : Valued H) : Prop := let R := Table.rows.V q.1.toTable
  R ≤ rows ∧ ∀ z ∈ q.2, ∃ J R', z.1.shape = [Setting.parameters.cards, q.1.toTable.J1, J, R'] ∧
    (J = q.1.toTable.J2 ∧ R' = R ∨ J = 1 ∧ R' = q.1.toTable.J2 * R) ∧ ∀ h, Boxed (μ h) z.1 fun l =>
      let r := R' * l.getD 2 0 + l.getD 3 0; z.2 h (l.getD 0 0) (l.getD 1 0) (r / R) (r % R)
def inner (w : ArrV) (y : Values) : F := overAll w.shape fun l => w l * y l
def plain (w : ArrV) : Summand.V := { Summand.dense.V w 1 with byCard := false }
variable [Judge]
theorem wp_take {x : SecretV} {f : H → Values} {Q} (fine : s.Fine) (means : ∀ h, Boxed (μ h) x (f h)) {k : LeafV → V β}
    (next : ∀ (w : LeafV) s', w.shape = x.shape → TookRows μ s s' (inner w.toArrV <| f ·) → wp (k w) s' Q) :
    wp (V.weightsOn x x.shape 1 >>= fun a => V.define a >>= k) s Q :=
  wp_then (wp_weightsOn fine) fun W s' ⟨a, g, _, e⟩ => wp_bind (wp_define fun w b c =>
    next w s' (b.trans a) ⟨_, g, fun h => by
      simp only [pow_one, means h _]; rw [inner, b, overAll_congr fun l m => by rw [c l m], a, ← e]⟩)
theorem wp_takeAll {l : List α} {f : α → V β} (R : α → β → Prop) (d : α → β → H → F) (fine : s.Fine)
    (step : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a) s fun b s' => R a b ∧ TookRows μ s s' (d a b)) :
    wp (l.mapM f) s fun bs s' => List.Forall₂ R l bs ∧ TookRows μ s s' fun h => (l.zipWith (d · · h) bs).sum := by
  refine wp_mapM (fun l bs s' => List.Forall₂ R l bs ∧ TookRows μ s s' fun h => (l.zipWith (d · · h) bs).sum)
    ⟨.nil, 0, .refl fine, by simp⟩ ?_
  rintro done a rest bs s' e ⟨r, t⟩
  exact wp_mono (step a (by simp [e]) s' t.fine) fun b p q => ⟨List.rel_append r (.cons q.1 .nil),
    (t.trans q.2).congr fun h => by simp [List.zipWith_append r.length_eq]⟩
theorem wp_filter {l : List α} {x : α → SecretV} :
    wp (l.filterM fun a => V.hasTerms (x a) 1) s fun bs p => p = s ∧ bs ⊆ l := by
  suffices ∀ rest acc, rest ⊆ l → acc ⊆ l → wp (List.filterAuxM _ rest acc) s fun bs p => p = s ∧ bs ⊆ l from
    wp_then (this l [] (fun _ => id) nofun) fun _ _ q => wp_pure ⟨q.1, List.reverse_subset.2 q.2⟩
  intro rest
  induction rest with
  | nil => exact fun _ _ a => wp_pure ⟨rfl, a⟩
  | cons a rest ih => exact fun acc u v => wp_bind (wp_hasTerms fun b _ => ih _ (List.cons_subset.1 u).2 (by
      cases b; exacts [v, List.cons_subset.2 ⟨(List.cons_subset.1 u).1, v⟩]))

/-- **Up to the move.** G k is the Gram matrix of table k on all rows, and T k its totals. -/
theorem wp_weightsOnRows {grams : List SecretV} {tables : List (Valued H)} (G : H → ℕ → ℕ → ℕ → F) (T : H → ℕ → ℕ → F) (owed : H → F)
    (fine : s.Fine) (pos : 0 < rows) (values : ∀ q ∈ tables, q.Means μ rows)
    (squares : ∀ x ∈ grams.zipIdx, ∃ m ≤ rows, x.1.shape = [m, m] ∧ ∀ h, Boxed (μ h) x.1 fun l => G h x.2 (l.getD 0 0) (l.getD 1 0)) :
    wp (weightsOnRows.V grams (tables.map (·.bare)) rows) s fun y s' => y.1.shape = [grams.length, rows, rows] ∧
      y.2.1.shape = [grams.length, rows] ∧ List.Forall₂ (fun q w => w.shape = q.shape rows) tables y.2.2 ∧ ∃ d : H → F,
      TookRows μ s s' (fun h => inner y.1.toArrV (fun l => G h (l.getD 0 0) (l.getD 1 0) (l.getD 2 0)) + inner y.2.1 (fun l => T h (l.getD 0 0) (l.getD 1 0)) +
        (tables.zipWith (fun q w => inner w.toArrV (q.operand h)) y.2.2).sum - d h) ∧
      (∀ h, (∀ k < grams.length, ∀ i < rows, T h k i = G h k i i) → d h = 0) ∧
      (Sure → (∀ h, owed h + d h = 0) → ∀ h, owed h = 0 ∧ ∀ k < grams.length, ∀ i < rows, T h k i = G h k i i) := by
  unfold weightsOnRows.V
  refine wp_bind (wp_pure (wp_bind (wp_batch_if (fun j : H × Fin rows => owed j.1) (fun j k => T j.1 k j.2 - G j.1 k j.2 j.2)
    fun c _ _ _ luck => wp_bind (wp_eqCoins_if owed (fun h i => ∑ k ∈ range grams.length, c k * (T h k i - G h k i i))
    fun r _ u v _ luck' => wp_then wp_filter ?_))))
  rintro some _ ⟨rfl, sub⟩
  refine wp_then (wp_takeAll (μ := μ) (fun _ (b : ℕ × LeafV) => b.1 < grams.length ∧ b.2.shape.head! ≤ rows) (fun _ b h =>
    ∑ x ∈ range b.2.shape.head!, ∑ y ∈ range b.2.shape.head!, b.2 [x, y] * G h b.1 x y) (fine.at u v) fun x m s fine => ?_) ?_
  · obtain ⟨n, le, shape, means⟩ := squares x (sub m)
    exact wp_take fine means fun w s' e t => wp_pure ⟨⟨by simpa using List.snd_lt_of_mem_zipIdx (sub m), by simpa [e, shape]⟩,
      t.congr fun h => by simp [inner, e, shape]⟩
  rintro onGrams s₁ ⟨fit, t₁⟩
  refine wp_bind (wp_define fun W shape hW => ?_)
  rw [List.mapM_map]
  refine wp_then (wp_takeAll (μ := μ) (fun q (w : LeafV) => w.shape = q.shape rows) (fun q w h => inner w.toArrV (q.operand h)) t₁.fine
    fun q m s fine => ?_) ?_
  · obtain ⟨le, each⟩ := values q m
    generalize hR : Table.rows.V q.1.toTable = R at le each
    let f (θ : LeafV) card j1 j2 r := if θ.shape[3]! = R then θ [card, j1, j2, r] else θ [card, j1, 0, R * j2 + r]
    simp only [Function.comp, Valued.bare, List.mapM_map, hR]
    refine wp_then (wp_takeAll (μ := μ) (fun _ _ => True) (fun z θ h => ∑ card ∈ range Setting.parameters.cards, ∑ j1 ∈ range q.1.toTable.J1,
      ∑ j2 ∈ range q.1.toTable.J2, ∑ r ∈ range R, f θ card j1 j2 r * z.2 h card j1 j2 r) fine fun z m s fine => ?_) ?_
    · obtain ⟨J, R', shape, cases, means⟩ := each z m
      refine wp_take (k := pure) fine means fun w s' e t => wp_pure ⟨trivial, t.congr fun h => ?_⟩
      have two {j r} (m : r ∈ range R) : (R * j + r) / R = j ∧ (R * j + r) % R = r := by
        have := mem_range.1 m
        rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]; simp
      simp only [inner, e, shape, overAll, f]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := cases
      · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ m => by simp [two m]
      · rw [sum_range_one, sum_cards]
        refine sum_congr rfl fun j a => sum_congr rfl fun r m => ?_
        split
        · rename_i e
          obtain rfl : j = 0 := by have := mem_range.1 a; have := mem_range.1 m; simp at e; nlinarith
          simp [Nat.div_eq_of_lt (mem_range.1 m), Nat.mod_eq_of_lt (mem_range.1 m)]
        · simp [two m]
    rintro thetas s' ⟨len, t⟩
    refine wp_define fun w e hw => ⟨by simpa using! e, t.congr fun h => ?_⟩
    replace len := len.length_eq
    rw [inner, e, overAll_congr fun l m => by rw [hw l m]]
    simp only [overAll, onFirst, onNone, List.length_map, len]
    rw [sum_comm, sum_range, ← List.sum_ofFn]
    refine congrArg _ (List.ext_getElem (by simp [len]) fun k a b => ?_)
    rw [List.getElem_ofFn, List.getElem_zipWith]
    refine sum_congr rfl fun card _ => sum_congr rfl fun j1 _ => sum_congr rfl fun j2 _ => ?_
    rw [on_values le (f · card j1 j2)]
    simp [Valued.operand, List.getElem?_eq_getElem (show k < q.2.length by simpa [len] using b)]
  rintro ws s₂ ⟨shapes, t₂⟩
  obtain ⟨_, g, e⟩ := t₁.trans t₂
  refine wp_pure ⟨shape, rfl, shapes, fun h => ∑ i ∈ range rows, r [i] * ∑ k ∈ range grams.length, c k * (T h k i - G h k i i),
    ⟨_, g.at.at, fun h => (e h).trans (congrArg _ ?_)⟩, fun h a => ?_, fun sure a h => ?_⟩
  · have : ∀ {l : List (SecretV × ℕ)} {bs : List (ℕ × LeafV)} {P : _ → Prop} (g : _ → F), List.Forall₂ (fun _ b => P b) l bs →
        l.zipWith (fun _ => g) bs = bs.map g ∧ ∀ b ∈ bs, P b := fun g a => by induction a <;> simp [*]; tauto
    dsimp only
    rw [Pi.add_apply, (this _ fit).1, inner, shape, overAll_congr fun l m => by rw [hW l m]]
    simp only [inner, overAll, onFirst, onNone, List.getD_cons_zero, List.getD_cons_succ]
    rw [on_grams c (r [·]) (G h) (·.1) (·.2.shape.head!) (·.2 [·, ·]) onGrams (this 0 fit).2]
    simp only [mul_sum, mul_sub, sum_sub_distrib, sum_comm (s := range rows), mul_left_comm (r _), mul_assoc]
    ring
  · exact sum_eq_zero fun i m => by rw [sum_eq_zero fun k n => by rw [a k (mem_range.1 n) i (mem_range.1 m), sub_self, mul_zero], mul_zero]
  · have := luck sure fun j => luck' sure a j.1 j.2 j.2.2
    exact ⟨(this (h, ⟨0, pos⟩)).1, fun k b i c => sub_eq_zero.1 ((this (h, ⟨i, c⟩)).2 k b)⟩
end Readable.Direct
