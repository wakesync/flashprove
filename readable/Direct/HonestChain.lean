-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest side of the chain. -/
import Direct.StageChain
import Direct.HonestMove
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Direct
open KL hiding State
open Finset Sumcheck
attribute [local irreducible] prime
variable [Setting] {A : Aim} {o o₁ : Oracles.V} {s s₁ s₂ : State} {L L₁ : Ledger} {u u' : Hid → Meanings → F}
  {tables : List Placed.V} {T : Layout} {x : Chain.V} {Z : SecretV}
local notation "c" => Setting.parameters.cards
theorem Went.state (w : Went o s L o₁ s₁ L₁ 0 u) : s₁.Fine := let ⟨_, _, f⟩ := w.sure.shape; f.state.1
theorem Went.gain {δ} (w : Went o s L o₁ s₁ L₁ 0 u) (g : Gains s₁ s₂ δ) (e : ∀ h (D : Decoding) μ, L₁.Allows h D μ → u h μ = u' h μ + δ μ) :
    Went o s L o₁ s₂ L₁ 0 u' := w.trans { went_gains w.sure g with
  holds h D μ p _ r k := (holds_gains (w.sure.fine _ _ _ p).1 g).2 (by rwa [add_assoc, ← e h D μ p]) }
/-- A move on two masked operands, behind the step that names them. -/
theorem Went.twoMasked {n₀ n₁ n₂ byCard Q} {f g : Hid → ℕ → ℕ → ℕ → F}
    (w : Went o s L o₁ s₁ L₁ 0 fun h _ => ∑ i ∈ range n₀, ∑ j ∈ range n₁, ∑ k ∈ range n₂, f h i j k * g h i j k) (settled : L.Settled f ∧ L.Settled g)
    {hint : Mind → Mind} (is : hint L₁.mind = L₁.mind.operands fun _ i h => twoValues (f h) (g h) i) (next : ∀ out o₂ s₂ L₂, (∀ y, out.left = [y] → (AtPoint y 1 n₁ ∧ AtPoint y 2 n₂) ∧
      Went o s L o₂ s₂ L₂ 0 fun h _ => Reduced.coef.V y 0 * atThree y n₀ n₁ n₂ (f h) + Reduced.coef.V y 1 * atThree y n₀ n₁ n₂ (g h)) → Q out (o₂, s₂) L₂) :
    hp A (move.V [twoMasked n₀ n₁ n₂ byCard] none false 1) (o₁, s₁) (L₁.think hint) Q := by
  obtain ⟨a, b, d, -⟩ := sure_keeps (f := hint) w.sure fun _ _ ne => is ▸ Function.update_of_ne ne ..
  have e n i h : (L₁.think hint).mind.operand n i h = twoValues (f h) (g h) i := by simp [Ledger.think, is, Mind.operand, Mind.operands]
  refine (serves_move fun h h' p n _ i _ l _ => ?_).use a fun out _ _ _ w' k => next out _ _ _ fun y left => ⟨(left ▸ k.2.2.2).atPoint, ?_⟩
  · have := w.after.le.same _ _ (b.le.same _ _ p)
    rw [e, e, settled.1 h h' this, settled.2 h h' this]
  · refine (w.trans (went_ledger ⟨a, b, d⟩)).trans ?_
    simpa only [e, left, valueAll, owedAll, List.length_singleton, sum_range_one, List.getElem!_cons_zero, twoMasked_value, twoMasked_owed] using w'
theorem forall₂_starts {P : Placed.V → SecretV → Prop} {zs} :
    List.Forall₂ (fun q z => P q.1 z) (tables.zip (starts (tables.map (Table.chunks.V ·.toTable)))) zs ↔ List.Forall₂ P tables zs := by
  conv_rhs => rw [← List.map_fst_zip (l₁ := tables) (l₂ := starts (tables.map (Table.chunks.V ·.toTable))) (by simp), List.forall₂_map_left_iff]
/-- **The test.** Nothing is left once the new row values have their meanings. -/
theorem hp_chainTest (same : T.tables = tables.map (·.slab)) (drawn : x.Drawn T) (linear : Z.Linear) {X : Hid → Wide F} (settled : L.Settled X)
    (stack : L.mind.stacked = fun h => T.stacked (X h) T.tables 0) (right : ∀ h (D : Decoding) μ, L.Allows h D μ → x.Right T (X h) (Z.at μ))
    (sure : o.Sure s L) : hp A (Chain.test.V x Z tables) (o, s) L fun out p L' => ∃ u : Hid → Meanings → F, Went o s L p.1 p.2 L' 0 u ∧
      List.Forall₂ (fun t z => z.shape = [c, t.slab.J1, t.slab.J2, t.slab.rows] ∧ Odd z.key ∧ 2 * s.count ≤ z.key ∧ p.2.Fixed z.key) tables out.1 ∧
      let Named h (μ : Meanings) := List.Forall₂ (fun t z => μ z.key = T.clipped (X h) t.slab ((x.sifting c).v out.2)) tables out.1
      ∀ h μ, (Named h μ → u h μ = 0) ∧ ∃ μ', (∀ k ∉ out.1.map (·.key), μ' k = μ k) ∧ Named h μ' := by
  let _ := A.judge
  have w₀ : Went o s L o s L 0 0 := .refl sure
  unfold Chain.test.V; hp_step
  refine hp_wp (wp_coins_all fun g4 u v _ _ => ?_)
  hp_step
  refine hp_wp (wp_coins_all fun g3 u' v' _ _ => ?_)
  hp_sure wp_claim ((w₀.state.at u v).at u' v') (Lin.neg (.sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .left _ (.at _ linear)))
  rintro _ s₁ ⟨g₁, -⟩
  hp_step
  refine (w₀.gain g₁.at.at fun h D μ p => ?_).twoMasked (f := fun h => (x.sifting c).upper (T.stacked (X h) T.tables 0) g3) (g := fun _ => (x.sifting c).upperBits g4)
    ⟨settled.map ((x.sifting c).upper <| T.stacked · T.tables 0) |>.map (· g3), .const _⟩ (by rw [Mind.upperChain, stack]) fun out o₂ s₂ L₂ k => ?_
  · rw [← show _ = ∑ card ∈ range c, ∑ chunk ∈ range x.chunks, _ from (x.sifting c).upper_eq _ g4 g3, sums_by_card drawn.fits.cards]
    exact (add_neg_eq_zero.2 (sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d =>
      congrArg _ (right h D μ p _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d)).symm)).symm
  refine hp_listCases (fun _ => hp_lift (hp_wp wp_fail)) fun up tail e => hp_listCases ?_ fun _ _ _ => hp_lift (hp_wp wp_fail)
  rintro rfl
  obtain ⟨m₂, w₂⟩ := k up e
  obtain ⟨low, high, v, a1, a2, a3, a4⟩ := upper_step drawn m₂.1 g4
  hp_step; rw [a1]; hp_step; rw [a2]; hp_step; rw [a3]
  hp_sure wp_addKnown w₂.state
  rintro _ s₃ g₃
  hp_step
  refine (w₂.gain g₃ fun h D μ p => congrArg₂ _ ((x.sifting c).lower_eq ..) (congrArg _ a4.symm)).twoMasked
    ⟨settled.map fun y => (x.sifting c).lower (T.stacked y T.tables 0) _ _ _, .const _⟩
    (by rw [Mind.lowerChain, show L₂.mind.stacked = _ from Eq.trans (by unfold Mind.stacked; rw [w₂.after.registers _ (by decide)]) stack]) fun out o₄ s₄ L₄ k => ?_
  refine hp_listCases (fun _ => hp_lift (hp_wp wp_fail)) fun down tail e => hp_listCases ?_ fun _ _ _ => hp_lift (hp_wp wp_fail)
  rintro rfl
  obtain ⟨m₄, w₄⟩ := k down e
  obtain ⟨low, high, v', a1, a2, a3, a5⟩ := lower_step (y := up) drawn m₄.2 g3
  hp_step; rw [a1]; hp_step; rw [a2]; hp_step; rw [a3]
  hp_sure wp_addKnown w₄.state
  rintro _ s₅ g₅
  have w₅ := w₄.gain g₅ fun h D μ p => congrArg _ (congrArg _ a5.symm)
  refine hp_bind (hp_of (wp_named g₅.fine _ _ (onChainValues up down) fun _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .sum fun _ _ => .left _ (.at _ .id)) ?_)
  rintro zs ⟨_, s₆⟩ ⟨rfl, -, new, g₆, named⟩
  refine hp_pure ⟨_, w₅.gain g₆ fun h D μ p => (sub_add_cancel ..).symm, forall₂_starts.1 (new.imp fun _ _ ⟨a, _, b, d, e⟩ =>
    ⟨a, b, (Nat.mul_le_mul_left 2 w₅.after.count).trans d, e⟩), fun h μ => ⟨fun k => sub_eq_zero.2 (last_step same drawn _ (forall₂_starts.2 k)).symm, ?_⟩⟩
  exact (named (fun q => T.clipped (X h) q.1.slab _) μ).imp fun _ => .imp_right forall₂_starts.1
end Readable.Direct
