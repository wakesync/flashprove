-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The tie, and the test of a stack's fold. -/
import Direct.StackFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset
attribute [local irreducible] prime
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => cardCount
variable {x : Oracle.V} {blocks : List Block.V} {w : SecretV}
theorem foldOf_plus (f) (a b : ℕ → F) : foldOf blocks f (fun r => a r + b r) = foldOf blocks f a + foldOf blocks f b := by
  simp only [foldOf, mul_add, sum_add_distrib, List.sum_map_add]
theorem fold_mul (f) (k : F) (a : ℕ → F) : foldOf blocks f (fun r => k * a r) = k * foldOf blocks f a := by
  simp only [foldOf, ← List.sum_map_mul_left, mul_sum, mul_left_comm]
theorem fold_sub (f) (a b : ℕ → F) : foldOf blocks f (fun r => a r - b r) = foldOf blocks f a - foldOf blocks f b := by
  rw [eq_sub_iff_add_eq, ← foldOf_plus]; simp only [sub_add_cancel]
theorem fold_sum (f n) (a : ℕ → ℕ → F) : foldOf blocks f (fun r => ∑ i ∈ range n, a i r) = ∑ i ∈ range n, foldOf blocks f (a i) := by
  induction n with
  | zero => simp [foldOf]
  | succ n ih => simp only [sum_range_succ, foldOf_plus, ih]
/-- The first fold's weights, row by row. -/
theorem fold_rows {rows} (inside : ∀ b ∈ blocks, b.first + b.count ≤ rows) (a : ℕ → F) : ∑ row ∈ range rows,
    (blocks.map fun b => ∑ j ∈ range b.count, (if row = b.first + j then 1 else 0) * b.coins j).sum * a row = foldOf blocks 0 a := by
  induction blocks with
  | nil => simp [foldOf]
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ih fun b m => inside b (.tail _ m), foldOf, sum_mul]
    congr 1; rw [sum_comm]; refine sum_congr rfl fun j m => ?_
    have := inside b (.head _); have := mem_range.1 m
    simp [show b.first + j < rows by omega]

/-- **Positions, three coins and the test**, beside a claim that is worth k. -/
theorem wp_tested {Q} (fine : s.Fine) (h : x.Fine) (two : x.code.points = 2) (linear : w.Linear) (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows)
    (μ : Meanings) (k : F) (go : ∀ s' δ, Gains s s' δ → (k + δ μ = 0 → k = 0 ∧ x.Near blocks 2 (w.at μ) ∧ x.Answers blocks 2 none (w.at μ)) → Q () s') :
    wp (Oracle.open.V x) s fun columns s => wp (V.coins x.code.t (degreeRisk 1)) s fun a s => wp (V.coins 2 (degreeRisk 1)) s fun b s =>
      wp (V.coins 2 (degreeRisk 1)) s fun rho s => wp (Oracle.test.V x columns blocks w a b rho) s Q := by
  refine wp_mono (wp_open fine h (x.Agrees blocks 2 (w.at μ))) fun columns s₁ ⟨g, place, opened, near⟩ => ?_
  let P (f q : ℕ) := evalF (w.at μ 1 [·, f]) x.code.decoded.len (Setting.ground.pt (place q)) - foldOf blocks f (x.rowsWord [place q, ·])
  let A (f z : ℕ) := pastF (w.at μ 1 [·, f]) x.code.padStart x.code.decoded.len (x.points [z]) - foldOf blocks f (x.answers [z, ·])
  refine wp_batch (J := Fin 2) 0 (P ·) fun a _ _ _ ha => wp_batch (J := Fin 2) (fun f => ∑ q ∈ range x.code.t, a q * P f q) (A ·) fun b _ _ _ hb =>
    wp_batch (J := Unit) (fun _ => k) (fun _ f => ∑ q ∈ range x.code.t, a q * P f q + ∑ z ∈ range 2, b z * A f z) fun rho _ _ size hr =>
    wp_mono (wp_test (((g.fine.at _ _).at _ _).at _ _) h opened linear inside) fun _ s' g' => go _ _ (g.trans g'.at.at.at) fun e => ?_
  simp only [Pi.add_apply, Pi.zero_apply, zero_add, size, two] at e ha
  obtain ⟨zero, e⟩ := hr (fun _ => e) ()
  have e := hb fun f => e f f.2
  exact ⟨zero, near fun q m f lt => sub_eq_zero.1 ((ha (e · |>.1) ⟨f, lt⟩).2 q m),
    fun z m f lt => ⟨sub_eq_zero.1 ((e ⟨f, lt⟩).2 z (two ▸ m)), nofun⟩⟩

/-- What the tie batches in at point p. -/
def tieTerm (μ : Meanings) (t : Tie.V) (x : Oracle.V) (blocks : List Block.V) (w : Values) (p : ℕ) : F :=
  foldOf blocks 0 (fun row => ∑ e ∈ range t.pads.width, t.points [p] ^ (x.code.padStart + e) * μ t.pads.key [row % c, row / c, e]) -
  foldOf blocks 0 (t.answers [p, ·]) + ∑ i ∈ range x.code.length, t.points [p] ^ (x.code.randomness + i) * w [x.code.randomness + i, 0]
theorem tieTerm_gap [Decoding] {t : Tie.V} {w : Values} (p)
    (h : ∀ i < x.code.length, w [x.code.randomness + i, 0] = foldOf blocks 0 (x.value [x.code.randomness + i, ·])) :
    tieTerm μ t x blocks w p = -foldOf blocks 0 (t.gap μ x p) := by
  unfold Tie.V.gap tieTerm
  rw [fold_sub, foldOf_plus, fold_sum _ x.code.length, sum_congr rfl fun i m => by rw [h i (mem_range.1 m), ← fold_mul]]; ring
theorem tieTerm_sum {t : Tie.V} {w R W : Values} {k : ℕ → F} (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows)
    (fit : c * t.pads.places = x.rows ∧ x.code.padStart + t.pads.width = x.code.randomness)
    (hR : ∀ row < x.rows, R [row] = (blocks.map fun b => ∑ j ∈ range b.count, (if row = b.first + j then 1 else 0) * b.coins j).sum)
    (hW : ∀ e < x.code.randomness + x.code.length, W [e] = ∑ z ∈ range 2, k z * t.points [z] ^ e) :
    ∑ i ∈ range x.code.length, W [x.code.randomness + i] * w [x.code.randomness + i, 0] +
    ∑ card ∈ range c, ∑ j ∈ range t.pads.places, ∑ e ∈ range t.pads.width, R [c * j + card] * W [x.code.padStart + e] * μ t.pads.key [card, j, e] +
    -∑ z ∈ range 2, ∑ row ∈ range x.rows, k z * R [row] * t.answers [z, row] = ∑ z ∈ range 2, k z * tieTerm μ t x blocks w z := by
  have rows (a : ℕ → F) : foldOf blocks 0 a = ∑ row ∈ range x.rows, R [row] * a row :=
    (fold_rows inside a).symm.trans (sum_congr rfl fun _ m => by rw [hR _ (mem_range.1 m)])
  simp only [tieTerm, rows, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [add_assoc, add_comm, ← sub_eq_add_neg]; congr 1; congr 1
  · rw [← fit.1, mul_comm c, sum_comm]; simp only [sum_range_mul, mul_sum]
    rw [eq_comm, sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun card m => ?_
    have m := mem_range.1 m
    rw [sum_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt m, add_zero]
    refine sum_congr rfl fun e m => ?_
    rw [hW _ (by have := mem_range.1 m; omega), mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  · simp only [mul_sum, mul_assoc]
  · simp only [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun i m => ?_
    rw [hW _ (by have := mem_range.1 m; omega), sum_mul]; simp only [mul_assoc]
theorem spec_batchIn {t : Tie.V} (linear : w.Linear) (inside : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) :
    Spec (Tie.batchIn.V t x blocks w) μ o s 0 0 (fun _ μ' o' _ => μ' = μ ∧ o' = { o with words := o'.words }) fun _ _ =>
      (∀ i < x.code.length, w.at μ 1 [x.code.randomness + i, 0] = foldOf blocks 0 (x.value [x.code.randomness + i, ·])) →
        ∀ p < 2, foldOf blocks 0 (t.gap μ x p) = 0 := fun r fine => by
  unfold Tie.batchIn.V
  wp_step
  refine wp_batch (J := Unit) (fun _ => s.worth μ + o.worth μ + r) (fun _ => tieTerm μ t x blocks (w.at μ)) fun k u v size luck => ?_
  wp_steps
  rename_i fit R _ hR W _ hW
  refine wp_mono (wp_addKnown (fine.state.1.at u v)) fun _ s₁ g₁ => wp_bind ?_
  have g₁ := g₁.at; have f₁ := fine_gains fine g₁
  refine (spec_claimWords (onCard := none) (by simp) nofun rfl).use
    (r + ∑ i ∈ range x.code.length, W [x.code.randomness + i] * w.at μ 1 [x.code.randomness + i, 0]) f₁.1 fun _ μ' o₂ s₂ l₂ f₂ ⟨e, same⟩ back => ?_
  subst μ'
  wp_use wp_claim f₂.state.1 (by unfold SecretV.Linear at linear; linear)
  rintro _ s₃ ⟨g₃, -⟩; have f₃ := fine_gains f₂ g₃
  refine spec_closeWords.use r f₃.1 fun _ μ' o₄ s₄ l₄ f₄ ⟨e, _, same'⟩ back' => ?_
  subst μ'
  refine ⟨_, later_trans f₁.2 (later_trans l₂ (later_trans f₃.2 l₄)), f₄, ⟨rfl, by rw [same', same]⟩, fun h => ?_⟩
  have h := (holds_gains fine g₁).1 (back (by simpa using (holds_gains f₂ g₃).1 (back' h).1)).1
  have e := tieTerm_sum (μ := μ) (w := w.at μ) inside (of_decide_eq_true fit) (fun row m => hR [row] (.cons m .nil)) fun e m => hW [e] (.cons m .nil)
  obtain ⟨zero, all⟩ := luck (fun _ => by have := h.1; simp at this; rw [← e]; linear_combination this) ()
  exact ⟨⟨by simpa using zero, h.2⟩, fun a p m => neg_eq_zero.1 (tieTerm_gap p a ▸ all p m)⟩

/-- The fold's term, read off a fold y on (card, fold, i) that has the folded entries. -/
theorem laid_worth [Decoding] {z : Stack.V} {g : ℕ → F} {y : Values} (whole : c * z.limbs * z.width ∣ z.oracle.code.length)
    (h : let n := z.oracle.code.length / c; ∀ f < 2, ∀ card < c, ∀ i < n,
      y [card, f, i] = foldOf z.blocks f (z.oracle.value [z.oracle.code.randomness + (n * card + i), ·])) :
    let places := z.oracle.code.length / (c * z.limbs * z.width)
    ∑ f ∈ range 2, ∑ card ∈ range c, ∑ l ∈ range z.limbs, ∑ j ∈ range places, ∑ e ∈ range z.width,
      g f * z.onRun card j * z.onLimb l * z.onWord e * y [card, f, z.width * (places * l + j) + e] =
    ∑ f ∈ range 2, g f * foldOf z.blocks f z.rowValue := by
  unfold Stack.V.rowValue Stack.V.entry
  simp only [fold_sum, fold_mul, mul_sum]
  refine sum_congr rfl fun f a => sum_congr rfl fun card b => sum_congr rfl fun l d => sum_congr rfl fun j m => sum_congr rfl fun e n => ?_
  obtain ⟨P, hP⟩ := whole
  simp only [mem_range] at a b d m n
  have one : z.oracle.code.length / c = z.limbs * (z.width * P) := by rw [hP, mul_assoc, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  rw [hP, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))] at m
  rw [show z.oracle.code.length / (c * z.limbs * z.width) = P by rw [hP, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))],
    h f a card b _ (by
      have : P * l + j + 1 ≤ P * z.limbs := by nlinarith
      rw [one]; nlinarith), one, Nat.mul_div_cancel_left _ (by omega)]
  simp only [mul_add, mul_assoc, add_assoc]

theorem spec_testStack {i} : Spec (testStack.V i) μ o s 0 0 fun _ μ' o' _ => μ' = μ ∧ o'.ending = o.ending ∧ o'.folded = o.folded := fun r fine => by
  unfold testStack.V
  wp_steps
  generalize hz : o.stack[i]! = z
  cases laid : z.laid with
  | none => exact wp_pure (wp_pure ⟨μ, later_refl, fine, ⟨rfl, rfl, rfl⟩, fun h => ⟨h, trivial⟩⟩)
  | some q =>
  simp only [Option.toList, List.forIn_cons, List.forIn_nil]
  wp_steps
  obtain ⟨cover, rows, share, ending, -⟩ := of_decide_eq_true ‹_›
  have inside : i < o.stack.size := inside_of_rows (hz ▸ rows)
  have zf : z.Fine μ o.tie s := hz ▸ (fine.stack.1 _ (stack_mem inside)).1
  obtain ⟨xf, two, whole, dvd, -⟩ := zf.oracle rows
  obtain ⟨picks, -, shape, a, picks', shape', folded⟩ := zf.laid q laid
  have linear : q.1.Linear := folded ▸ foldedRows_linear picks picks'
  obtain ⟨b₀, m₀, -⟩ := covered cover (Nat.pos_of_ne_zero rows)
  obtain ⟨unfolds, on⟩ := zf.blocks.2 (List.ne_nil_of_mem m₀)
  obtain ⟨g, on⟩ := Option.isSome_iff_exists.1 on
  rw [Option.isNone_iff_eq_none] at share
  refine wp_changeStack ?_
  rw [hz]; generalize hy : Stack.V.mk .. = y
  have same : (y.oracle, y.width, y.limbs) = (o.stack[i]!.oracle, o.stack[i]!.width, o.stack[i]!.limbs) := by rw [hz, ← hy]
  have f₁ : (o.put i y).Fine μ s := put_fine inside fine (hy ▸ { zf with
      blocks := ⟨nofun, fun h => absurd rfl h⟩, tied := fun _ _ _ _ => nofun, laid := nofun, shared := by simp [share]
      live := fun l => ⟨nofun, fun _ => (zf.live l).2 (.inl (by simp [on]))⟩ }) (fun _ => ending) (by subst hy; exact fine.named.2 z (hz ▸ stack_mem inside))
  wp_use wp_claim fine.state.1 (by obtain ⟨ι, e⟩ := picks; simp only [e]; linear)
  rintro _ s₁ ⟨g₁, -⟩
  have fin (s₂ δ) (g₂ : Gains s₁ s₂ δ) (luck : s₁.worth μ + (o.put i y).worth μ + r + δ μ = 0 → s₁.worth μ + (o.put i y).worth μ + r = 0 ∧
      z.oracle.Near z.blocks 2 (q.1.at μ) ∧ z.oracle.Answers z.blocks 2 none (q.1.at μ)) (h : (o.put i y).Holds μ s₂ r)
      (tied : 0 < z.oracle.code.randomness → ∀ t ∈ o.tie, (∀ i < z.oracle.code.length, q.1.at μ 1 [z.oracle.code.randomness + i, 0] =
        foldOf z.blocks 0 (z.oracle.value [z.oracle.code.randomness + i, ·])) → ∀ p < 2, foldOf z.blocks 0 (t.gap μ z.oracle p) = 0) : o.Holds μ s (r + 0) := by
    obtain ⟨zero, near, answers⟩ := luck (by have := h.1; rw [g₂.worth] at this; linear_combination this)
    obtain ⟨good, is⟩ := unfolds trivial _ near answers
    have is f m e (lt : e < z.oracle.code.length) := is f m (z.oracle.code.randomness + e) (Nat.add_lt_add_left lt _) (xf.code.2.1.trans (Nat.le_add_right ..))
    obtain ⟨owes, others⟩ := (put_owes inside).1 ((owes_gains f₁ (g₁.trans g₂)).1 h.2)
    refine ⟨?_, (owes_at inside).2 ⟨hz ▸ ⟨by subst hy; exact owes.1, by simp [share], fun _ row m => ?_⟩, others⟩⟩
    · have e := laid_worth (g := g) (y := q.2.at μ) whole fun f m card lt i lt' => by
        rw [← is f m _ (by have := Nat.mul_div_le z.oracle.code.length c; nlinarith), folded]
        exact (foldedRows_entry (interleaved := false) shape shape' dvd lt lt').symm
      have w : z.worth = ∑ f ∈ range 2, g f * foldOf z.blocks f z.rowValue + y.worth := by
        subst hy; simp only [Stack.V.worth, on, Option.elim, zero_add]; rfl
      rw [g₁.worth, put_worth inside same, hz, w] at zero
      simp only [on, Option.get!_some] at zero e
      rw [e] at zero; linear_combination zero
    · obtain ⟨b, u, j, v, rfl⟩ := covered cover m
      exact ⟨good b u j v, fun pos t n => zf.tied trivial t n (tied pos t n (is 0 two_pos)) b u j v⟩
  refine wp_bind (wp_lift (wp_mono (wp_tested g₁.fine xf two linear zf.blocks.1 μ (s₁.worth μ + (o.put i y).worth μ + r) ?_) fun _ _ h =>
    wp_bind (wp_lift (wp_mono h fun _ _ h => wp_bind (wp_lift (wp_mono h fun _ _ h => wp_bind (wp_lift (wp_mono h fun _ _ h => wp_bind (wp_lift h)))))))))
  intro s₂ δ g₂ luck
  have f₂ := fine_gains f₁ (g₁.trans g₂); have l₂ := later_trans (put_later inside same) f₂.2
  have none (no) : ∃ μ', o.Later μ s μ' (o.put i y) s₂ ∧ (o.put i y).Fine μ' s₂ ∧ (μ' = μ ∧ o.ending = o.ending ∧ o.folded = o.folded) ∧
      ((o.put i y).Holds μ' s₂ (r + 0) → o.Holds μ s (r + 0) ∧ True) := ⟨μ, l₂, f₂.1, ⟨rfl, rfl, rfl⟩, fun h => ⟨fin _ _ g₂ luck (by simpa using h) no, trivial⟩⟩
  refine wp_ite (fun pos => ?_) fun no => wp_pure (wp_pure (wp_pure (none fun h => absurd h no)))
  wp_step
  cases tie : o.tie with
  | none => rw [show (o.put i y).tie = _ from tie]; exact wp_pure (wp_pure (wp_pure (wp_pure (none (by simp [tie])))))
  | some t =>
    rw [show (o.put i y).tie = _ from tie]; simp only [List.forIn_cons, List.forIn_nil]; wp_step
    refine (spec_batchIn linear zf.blocks.1).use r f₂.1 fun _ μ' o₃ s₃ l₃ f₃ ⟨e, same'⟩ back => ?_
    subst μ'; wp_step
    exact ⟨_, later_trans l₂ l₃, f₃, ⟨rfl, by rw [same']; rfl, by rw [same']; rfl⟩, fun h =>
      ⟨fin _ _ g₂ luck (by simpa using (back h).1) fun _ _ m => by cases tie.symm.trans m; exact (back h).2, trivial⟩⟩
end Readable.Direct
