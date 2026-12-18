-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 6 of a stage: from two row weights to the fold. -/
import Direct.StageHalf
import Direct.Sheet
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical NNRat
namespace Readable.Direct
open KL Finset Sumcheck
variable [Setting] {s : State} {L : Layout} {C : Checks F} {e : ℕ} {R X : Wide F} {Y : ℕ → ℕ → ℕ → Sums F}
  {all : List (Layout.Left F)} {A : Matrix} {y : OneRow.V} {μ μ' : Meanings} {o : Oracles.V} {s' : State}
theorem lin_picks {x : SecretV} (h : x.Picks) : Lin x.entry := let ⟨_, e⟩ := h
  ⟨fun _ _ => funext fun _ => by simp [e], fun _ _ => funext fun _ => by simp [e]⟩
def _root_.Readable.OneRow.V.Masked (y : OneRow.V) (s : State) : Prop :=
  y.masks.Picks ∧ y.pads.Picks ∧ s.Fixed y.masks.key ∧ s.Fixed y.pads.key
variable (L C e R Y A y μ) in
def Cornered : Prop := ∃ S r, Told L A y S r ∧ S.Drawn C L e R Y ∧ S.Chain L C e R Y (y.atCorner μ) [(r 0, 0), (r 1, 0)]
theorem Keeps.masked (k : Keeps μ s μ' s') (h : y.Masked s) : y.Masked s' ∧ y.atCorner μ' = y.atCorner μ ∧ ∀ out, y.claimed out μ' = y.claimed out μ :=
  ⟨⟨h.1, h.2.1, (k _ h.2.2.1).1, (k _ h.2.2.2).1⟩, by unfold OneRow.V.atCorner; rw [k.at h.2.2.1],
    fun _ => by unfold OneRow.V.claimed; rw [k.at h.2.2.1, k.at h.2.2.2]⟩
theorem gains_at (h : s.Fine) (u v) : Gains s (s.at u v) 0 := (Gains.refl h).to_at u v

theorem spec_oneRow {x : TwoRows.V} {c} (fits : A.Fits c) (hC : C.m = A.syndromes ∧ C.committed = A.committed) (rows : 0 < L.rows)
    (shape : x.a.shape = [L.rows]) (few : e < 4974) : Spec (oneRow.V x A (5 + L.w)) μ o s (L.Q all X (x.a [·]) (x.b [·]) + L.l all X (x.a [·]))
      (fun y _ => y.ofQ * L.Q all X (y.lambda [·]) (y.lambda [·]) + y.ofL * L.l all X (y.lambda [·]))
      fun y μ' _ s' => y.Masked s' ∧ Cornered L C e R Y A y μ' := fun r fine => by
  have size : Arr.size.V x.a = L.rows := by simp [Arr.size.V, shape]
  let S : Samples F := ⟨(x.a [·]), (x.b [·]), 0, 5 + L.w + 6, log2 (A.heldRoom A.committed), A.heldRoom A.committed, A.heldAt A.committed, 0⟩
  generalize ht : L.Q all X (x.a [·]) (x.b [·]) + L.l all X (x.a [·]) = t
  unfold oneRow.V; rw [size]
  refine wp_bind (spec_masks.use (r + t) fine fun m₁ μ₁ o₁ s₁ l₁ f₁ ⟨_, _, _, _, _, p₁, _, _, x₁⟩ b₁ =>
    wp_bind (spec_masks.use (r + t) f₁ fun m₂ μ₂ o₂ s₂ l₂ f₂ ⟨_, _, _, _, _, p₂, _, _, x₂⟩ b₂ => ?_))
  refine wp_bind (wp_lift (wp_mono (wp_drawSamples (R := R) (Y := Y) S ⟨le_log2 _, fun _ a b => A.held_covers fits (hC.1 ▸ a) (hC.2 ▸ b)⟩ rows
      (show e ≤ _ by omega) rfl) ?_))
  rintro ⟨k, z, ρ⟩ _ ⟨⟨u, v, rfl⟩, raw, drawn, drew⟩
  wp_steps
  refine wp_send fun sent _ _ => ?_
  have g := gains_at f₂.state.1 none v
  obtain ⟨f₃, l₃⟩ := fine_gains f₂ g
  refine wp_bind (spec_masks.use (r + t) f₃ fun m μ₄ o₄ s₄ l₄ f₄ ⟨_, _, _, _, _, p, _⟩ b₄ => wp_bind <| wp_lift <| wp_ghost <| wp_bind (wp_lift (wp_mono
    (wp_overCorners (L := L) (C := C) (R := R) (Y := Y) (S := S.at (5 + L.w) raw) (all := all) (X := X)
      (val := fun j i => sent [4 * j + i] - m₁.at μ₄ 1 [j, i]) f₄.state.1 (lin_picks p) few μ₄ (o₄.worth μ₄ + r)) ?_)))
  rintro _ s₅ ⟨a, b, q, rfl, ⟨_, g₅⟩, weights, chain, back⟩
  refine wp_bind (wp_lift (wp_mono (wp_weighSamples drew rfl) ?_))
  rintro ⟨W, ps⟩ _ ⟨rfl, h₁, h₂, h₃⟩
  refine wp_bind (wp_lift (wp_mono (wp_lambdaAt (S := S.at (5 + L.w) raw) size rfl rfl drew.c weights) ?_))
  rintro l _ ⟨rfl, h₄, h₅⟩
  have l₅ := later_trans l₃ (later_trans l₄ (fine_gains f₄ g₅).2)
  refine wp_pure ⟨μ₄, later_trans l₁ (later_trans l₂ l₅), (fine_gains f₄ g₅).1, ⟨⟨p₁, p₂, ((l₂.keeps.trans l₅.keeps) _ x₁).1, (l₅.keeps _ x₂).1⟩,
    _, q, ⟨⟨rfl, rfl⟩, ⟨h₄, h₁, h₂⟩, h₅, h₃, weights⟩, drawn, chain⟩, fun ⟨worth, owes⟩ => ?_⟩
  simp only [Pi.zero_apply, add_zero] at b₁ b₂ b₄
  simp only [Layout.Q, Layout.l, Layout.onRows_congr h₅] at worth
  have : _ + t = 0 := ht ▸ back (by simp only [Layout.Q, Layout.l]; linear_combination worth)
  exact b₁ (b₂ (by simpa using (holds_gains f₂ g).1 (b₄ ⟨by linear_combination this, (owes_gains f₄ g₅).1 owes⟩).1)).1

theorem spec_bindLanes (rows : 0 < L.rows) (few : e < 4974) (masked : y.Masked s) (h : Cornered L C e R Y A y μ) :
    Spec (bindLanes.V y L.half) μ o s (y.ofQ * L.Q all X (y.lambda [·]) (y.lambda [·]) + y.ofL * L.l all X (y.lambda [·]))
      (fun out _ => Reduced.coef.V out.left.head! 0 * L.atLanes all X y.ofQ y.ofL (y.lambda [·]) (pointOf out.point))
      fun out μ' _ _ => BoundAt L (pointOf out.point) out.left.head! ∧ ∀ onLane : ℕ → F, (∀ i < 32, onLane i = onLanes (pointOf out.point) i) →
        Bound L C e R X Y all A y out μ' (out.left.head!.weights[2]! [·]) onLane := fun r fine => by
  obtain ⟨S, q, told, drawn, chain⟩ := h
  refine wp_bind (spec_masks.use _ fine fun m μ₁ o₁ s₁ l₁ f₁ ⟨_, _, _, _, _, p, _⟩ b₁ => wp_bind <| wp_lift <| wp_ghost <| wp_lift (wp_mono
    (wp_laneRounds (all := all) (X := X) f₁.state.1 (lin_picks p) few μ₁ (o₁.worth μ₁ + r) told.shapes.2.2 ((l₁.keeps.masked masked).2.1 ▸ chain) rfl
      (y.slope μ₁) y.ofQ y.ofL (y.lambda [·])) fun out s' ⟨long, bound, ⟨_, g⟩, chain, back⟩ => ⟨μ₁, later_trans l₁ (fine_gains f₁ g).2,
        (fine_gains f₁ g).1, ⟨bound, fun _ => told.bound rows drawn long chain bound.onCard.2⟩, fun ⟨worth, owes⟩ =>
          (b₁ ⟨?_, (owes_gains f₁ g).1 owes⟩).imp_left (add_zero (r + _) ▸ ·)⟩))
  have := back (by linear_combination worth)
  simp only [Pi.zero_apply]; linear_combination this
end Readable.Direct
