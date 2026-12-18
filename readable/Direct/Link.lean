-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The page Link. -/
import Direct.Last
import Direct.Twins.Link
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {μ : Meanings} {o : Oracles.V} {s : State} {x : Oracle.V} {t : Tie.V} {blocks : List Block.V} {w : SecretV}
local notation "c" => cardCount
/-- The copy's rows have the first table's entries, and the tie's answers at its points. -/
def Tied (t : Tie.V) (x : Oracle.V) : Prop := ∃ rows ∈ t.rows, ∀ r < x.rows,
  (∀ i < x.code.length, x.value [x.code.randomness + i, r] = rows [x.code.randomness + i, r]) ∧
  ∀ j < 2, t.answers [j, r] = pastF (rows [·, r]) x.code.padStart (x.code.randomness + x.code.length) (t.points [j])
theorem tied_of_gaps (pad : x.code.padStart ≤ x.code.randomness) (width : t.pads.width = x.code.randomness - x.code.padStart)
    (rows : t.rows = some (clip (tops [x.code.randomness + x.code.length, x.rows]) (copiedRows μ t.pads x)))
    (gaps : ∀ r < x.rows, ∀ p < 2, t.gap μ x p r = 0) : Tied t x := by
  have at' {e r} (he : e < x.code.randomness + x.code.length) (hr : r < x.rows) :
      clip (tops [x.code.randomness + x.code.length, x.rows]) (copiedRows μ t.pads x) [e, r] = copiedRows μ t.pads x [e, r] :=
    if_pos (.cons (Nat.le_sub_one_of_lt he) (.cons (Nat.le_sub_one_of_lt hr) .nil))
  refine ⟨_, rows, fun r hr => ⟨fun i hi => by rw [at' (by omega) hr]; simp [copiedRows], fun j hj => ?_⟩⟩
  rw [sub_eq_zero.1 (gaps r hr j hj), pastF, width, Nat.sub_add_comm pad, sum_range_add]
  refine congrArg₂ _ (sum_congr rfl fun e m => ?_) (sum_congr rfl fun e m => ?_) <;> have := mem_range.1 m
  · rw [at' (by omega) hr, mul_comm]; simp [copiedRows, show x.code.padStart + e < x.code.randomness by omega]
  · rw [← add_assoc, Nat.add_sub_cancel' pad, at' (by omega) hr, mul_comm]; simp [copiedRows]

theorem spec_openAndTest (h : x.Fine) (two : x.code.points = 2) (linear : w.Linear) (lying : ∀ b ∈ blocks, b.first + b.count ≤ x.rows) :
    Spec (StateT.lift (Oracle.openAndTest.V x blocks w)) μ o s 0 0 (fun _ μ' _ _ => μ' = μ) fun _ _ =>
      x.Near blocks 2 (w.at μ) ∧ x.Answers blocks 2 none (w.at μ) := fun r fine => by
  unfold Oracle.openAndTest.V
  refine wp_lift (wp_then (wp_fixed fine.state.1) fun _ s₁ g => ?_)
  refine wp_then (wp_tested g.1.fine h two linear lying μ (s.worth μ + o.worth μ + r) fun s₂ δ g' luck => ?_)
    fun _ _ a => wp_then a fun _ _ a => wp_then a fun _ _ a => wp_then a fun _ _ a => a
  have both := g.1.trans g'
  refine ⟨μ, (fine_gains fine both).2, (fine_gains fine both).1, rfl, fun e => ?_⟩
  obtain ⟨e, owes⟩ := (holds_gains fine both).1 e
  obtain ⟨zero, tested⟩ := luck (by simpa [add_assoc] using e)
  exact ⟨⟨by simpa using zero, owes⟩, tested⟩

/-- **A link is sound.** -/
theorem wp_link {oracles} (fine : o.Fine μ s) (h : x.Fine) (two : x.code.points = 2) : wp (link.V x oracles) (o, s) fun t _ => Tied t x := by
  unfold link.V
  refine wp_bind (spec_tie.use 0 fine fun t μ₁ o s _ fine ⟨_, _, _, _, width, _, _, fixed, rows⟩ _ => ?_)
  wp_step
  refine spec_newSheet.use 0 fine ?_
  rintro sheet μ₁ o s l₁ f₁ ⟨rfl, _⟩ -
  have := wp_drawBlocks oracles id [x] [] f₁.state.1 (by simpa using ⟨h, two⟩) 0 0 (t.gap μ₁ x) (by simp)
  rw [List.map_id] at this
  wp_use this
  intro blocks s ⟨g, _, unfolds, _, batched⟩
  obtain ⟨f₂, l₂⟩ := fine_gains f₁ g
  wp_steps; rename_i ok
  simp only [decide_eq_true_eq, List.all_eq_true] at ok
  refine wp_layFolds (spec_add.use 0 f₂ ?_)
  rintro a μ₁ o s l₃ f₃ ⟨rfl, _, ha, _⟩ -
  refine wp_bind (wp_layFolds (spec_add.use 0 f₃ ?_))
  rintro b μ₁ o s l₄ f₄ ⟨rfl, _, hb, _⟩ -
  have linear := foldedRows_linear (code := x.code) (i := false) ha hb
  refine wp_bind (spec_commit.use 0 f₄ fun _ μ₂ o s l₅ f₅ _ _ => wp_bind ((spec_openAndTest h two linear ok.2).use 0 f₅ fun _ _ o s _ f₆ e tested => ?_))
  subst e
  refine wp_bind ((spec_batchIn linear ok.2).use 0 f₆ fun _ _ o s _ f₇ _ joined => wp_then (wp_openAll f₇) fun _ _ holds => wp_pure ?_)
  obtain ⟨before, gaps⟩ := joined (by simpa using holds.1)
  obtain ⟨-, near, answers⟩ := tested (by simpa using before)
  have same := ((((l₁.keeps.trans l₂.keeps).trans l₃.keeps).trans l₄.keeps).trans l₅.keeps _ fixed).2
  refine tied_of_gaps h.code.2.1 width rows fun r hr => ?_
  obtain ⟨b, m, j, hj, rfl⟩ := covered ok.1 hr
  refine batched (fun p hp => ?_) b m j hj
  have := gaps (fun i hi => (unfolds x (by simp) ok.2 (List.ne_nil_of_mem m) _ near answers).2 0 two_pos _ (Nat.add_lt_add_left hi _)
    (h.code.2.1.trans (Nat.le_add_right ..))) p hp
  unfold Tie.V.gap at this ⊢; rwa [same] at this

/-- **A twin is sound**: both stacks are good and have the same entries. -/
theorem wp_twin {y : Oracle.V} {oracles} (fine : o.Fine μ s) (h : ∀ z ∈ [x, y], z.Fine ∧ z.code.points = 2 ∧ c ∣ z.code.randomness)
    (rows : y.rows = x.rows) (length : y.code.length = x.code.length ∧ c ∣ x.code.length) : wp (Readable.twin.V x y oracles) (o, s) fun _ _ =>
      ∀ r < x.rows, x.Good r ∧ y.Good r ∧ ∀ i < x.code.length, x.value [x.code.randomness + i, r] = y.value [y.code.randomness + i, r] := by
  unfold Readable.twin.V
  let gap (i r : ℕ) := x.value [x.code.randomness + i, r] - y.value [y.code.randomness + i, r]
  obtain ⟨e, he⟩ : ∃ e, (e < x.code.length → ∀ r < x.rows, gap e r = 0) → ∀ i < x.code.length, ∀ r < x.rows, gap i r = 0 := by
    by_cases all : ∀ i < x.code.length, ∀ r < x.rows, gap i r = 0; exact ⟨0, fun _ => all⟩
    obtain ⟨e, no⟩ := not_forall.1 all; exact ⟨e, fun a => absurd a no⟩
  obtain ⟨⟨hx, x2, xc⟩, hy, y2, yc⟩ : _ ∧ _ := by simpa using h
  wp_step
  refine wp_batch (J := Empty) 0 0 fun _ u v _ _ => ?_
  wp_step
  refine spec_newSheet.use 0 (fine_gains fine ((Gains.refl fine.state.1).to_at u v)).1 fun sheet μ o s _ f₁ _ _ => ?_
  have := wp_drawBlocks oracles id [x, y] [] f₁.state.1 (by simpa using ⟨⟨hx, x2⟩, hy, y2⟩) 0 0 (fun _ => gap e) (by simp)
  rw [List.map_id] at this
  wp_use this
  intro blocks s ⟨g, _, unfolds, _, batched⟩
  wp_steps; rename_i ok
  simp only [decide_eq_true_eq, List.all_eq_true] at ok
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, List.zip_cons_cons, List.zip_nil_right, List.forIn_cons, List.forIn_nil]
  refine wp_layFolds <| spec_add.use 0 (fine_gains f₁ g).1 fun a _ _ _ _ f₂ ⟨_, _, ha, _, _, _, sa, _⟩ _ => wp_bind (wp_layFolds <| spec_add.use 0 f₂ fun b _ _ _ _ f₃ ⟨_, _, hb, _, _, _, sb, _⟩ _ =>
    wp_bind (wp_layFolds <| spec_add.use 0 f₃ fun d _ _ _ _ f₄ ⟨_, _, hd, _, _, _, sd, _⟩ _ => wp_bind (spec_commit.use 0 f₄ fun _ μ _ _ _ f₅ _ _ =>
    wp_bind ((spec_openAndTest hx x2 (foldedRows_linear ha hb) ok.2).use 0 f₅ fun _ _ _ _ _ f₆ e first => ?_))))
  subst e
  refine wp_bind ((spec_openAndTest hy y2 (foldedRows_linear ha hd) (rows ▸ ok.2)).use 0 f₆ fun _ _ _ _ _ f₇ _ second =>
    wp_mono (wp_openAll f₇) fun _ _ holds r hr => ?_)
  obtain ⟨before, tested⟩ := second (by simpa using holds.1)
  obtain ⟨-, tested'⟩ := first (by simpa using before)
  obtain ⟨k, m, j, hj, rfl⟩ := covered ok.1 hr
  have X := unfolds x (by simp) ok.2 (List.ne_nil_of_mem m) _ tested'.1 tested'.2
  have Y := unfolds y (by simp) (rows ▸ ok.2) (List.ne_nil_of_mem m) _ tested.1 tested.2
  refine ⟨X.1 k m j hj, Y.1 k m j hj, fun i hi => sub_eq_zero.1 (he (fun lt r hr => ?_) i hi _ hr)⟩
  obtain ⟨k, m, j, hj, rfl⟩ := covered ok.1 hr
  refine batched (fun _ _ => ?_) k m j hj 0 two_pos
  obtain ⟨n, len⟩ := length.2
  have pos := fine.state.2.1; have cut : x.code.length / c = n := by rw [len, Nat.mul_div_cancel_left _ pos]
  have n0 : 0 < n := Nat.pos_of_mul_pos_left (len ▸ Nat.zero_lt_of_lt lt)
  refine ((foldOf_linear 0).map_sub _ _).trans ?_
  rw [← X.2 0 two_pos _ (Nat.add_lt_add_left lt _) (hx.code.2.1.trans (Nat.le_add_right ..)),
    ← Y.2 0 two_pos _ (Nat.add_lt_add_left (length.1 ▸ lt) _) (hy.code.2.1.trans (Nat.le_add_right ..)), ← Nat.div_add_mod e n]
  have card := Nat.div_lt_of_lt_mul (mul_comm c n ▸ len ▸ lt)
  exact sub_eq_zero.2 ((foldedRows_entry (interleaved := false) (cut ▸ sa) sb xc card (Nat.mod_lt _ n0)).trans
    (foldedRows_entry (interleaved := false) (cut ▸ sa) sd yc card (Nat.mod_lt _ n0)).symm)
end Readable.Direct
