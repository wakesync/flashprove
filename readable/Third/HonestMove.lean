-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest move over G, and blocks over G for the honest prover. -/
import Third.HonestSumcheck
import Third.Deck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Thd
open KL Finset Sumcheck Readable.Chain Chain
variable [Setting] {A : Aim} {G : Third.V} {s : State} {L L' : Ledger} {ss : List Summand.V}
def _root_.Readable.Chain.Third.V.first (G : Third.V) : ℕ := lateKey G.poolTable.id 0
/-- The masks that weren't given out aren't spent. -/
def _root_.Readable.Chain.Third.V.Stocked (G : Third.V) (L : Ledger) : Prop :=
  G.first + G.masks ≤ 2 ^ 42 ∧ ∀ i < G.masks, G.used ≤ i → ¬L.own.spent (G.first + i)
/-- Steps over G lead from L to L'. -/
structure Leads (G : Third.V) (L L' : Ledger) : Prop where
  (calm : L'.Calm) (follows : Follows L L' (· ∈ Ico G.first (G.first + G.masks))) (pool : G.Stocked L')
theorem hp_moveG (fine : s.Fine) (calm : L.Calm) (pool : G.Stocked L) (settled : ∀ j i, L.Plainly ((minds L).operand j i)) :
    hp A (moveG.V ss) (G, s) L fun out p L' => (∃ used, p.1 = { G with used }) ∧ Moved ss out.point out.left ∧ (∃ δ, Gains s p.2 δ) ∧
      Leads p.1 L L' ∧ ∀ h, L'.good h → ∀ μ : Meanings, μ G.key = G.pairs h →
        p.2.worth μ + owedAll ss ((minds L).operand · · h) out.left = s.worth μ + valueAll ss ((minds L).operand · · h) := by
  let _ := A.judge
  obtain ⟨small, free⟩ := pool
  refine hp_bind (hp_lift (hp_wp (wp_require fun axes => hp_bind (hp_modifyGet (hp_bind (hp_lift (hp_wp (wp_require fun room =>
    hp_bind (hp_lift (hp_wp (wp_require fun fits => ?_)))))))))))
  replace fits : Fits ss := ⟨by simpa only [Sumcheck.Axes, List.all_eq_true, decide_eq_true_eq] using axes, List.all_eq_true.1 fits⟩
  replace room : G.used + ((degreesOf ss).masks + padsOf.V (placed ss 1)) ≤ G.masks := (of_decide_eq_true room).2
  let L₁ := thought L (·.set "secret" G.key G.pairs)
  have means : (minds L₁).secret G.key = G.pairs := by simp [L₁, Mind.secret, Mind.set]
  refine hp_bind (hp_lift (hp_ghost (hp_bind (hp_lift (hp_ghost (hp_lift (hp_mono (hp_sumcheck_dense (g := degreesOf ss) (ss := placed ss 1) (L := L₁)
    (k := G.first + G.used) fine (by rintro _ ⟨⟩; exact Lin.part Lin.id) (calm_thought calm _) fits.2
    (fun t lt => ?_) fun j _ i _ l _ _ _ u => congrFun (settled j i _ _ { u with }) l) ?_)))))))
  · rw [add_assoc]; refine ⟨fun h => ?_, free _ (by omega) (by omega), by omega⟩
    simp [maskAt, SecretV.at, Secret.part.V, Secret.view.V, Third.pool.V, Mind.meanings, digits.V, means, Third.V.pairs, longMask,
      show G.used + t < G.masks by omega, Third.V.first, lateKey]
  rintro out s' (L' : Ledger) ⟨ended, gains, ⟨calm', after, -⟩, worth⟩
  refine ⟨⟨_, rfl⟩, ended.moved fits, gains, ⟨calm', (Follows.thought calm.going _).trans <|
    (Follows.thought (L := L₁) calm.going _).trans (after.mono fun j => by
    show _ → _ ∈ Ico G.first (G.first + G.masks); simp only [mem_Ico]; omega), small, fun i lt le u => ?_⟩, fun h p μ same => ?_⟩
  · replace le : G.used + ((degreesOf ss).masks + padsOf.V (placed ss 1)) ≤ i := le
    exact (after.spent _ u).elim (free i lt (by omega)) (by show G.first + i ∉ _; simp only [mem_Ico]; omega)
  · rw [← (fits.sums _ out.left).1, ← (fits.sums _ out.left).2]; exact worth h p μ (same.trans (congrFun means h).symm)
@[reducible] def honestWalk (A : Aim) : Walk := letI := A.judge
  ⟨(Third.V × State) × Ledger, (·.1.1), (·.1.2), fun m w Q => hp A m w.1 w.2 fun b p L => Q b (p, L), fun h g => hp_mono h fun _ _ _ => g _ _,
    fun h => hp_pure h, fun h => hp_bind h, hp_lift (hp_wp wp_fail), fun h => hp_get h⟩
abbrev tabs (L : Ledger) (h : Hid) : Tabs Direct.F := (L.mind.get "table" · h)
variable {ρ : Load Values} (masks : ∀ h, L.good h → ρ (tabs L h) = G.pairs h)
def Deck.honest (A) (s : State) : @Deck _ (honestWalk A) A.judge := letI := honestWalk A; letI := A.judge
  { I _ w r := (∃ used, w.1.1 = { G with used }) ∧ (∃ δ, Gains s w.1.2 δ) ∧ Leads w.1.1 L w.2 ∧
      ∀ h, w.2.good h → w.1.2.worth (fun _ => ρ (tabs L h)) + r (tabs L h) = 0
    θ := 0, ρ, G
    Open i := L.Plainly (tabs L · i)
    Given E := ∀ h, L.good h → E (tabs L h)
    state h := ⟨h.2.1.choose_spec.fine, h.1⟩
    mono h _ := h
    hence a b h g := b _ (a h g)
    swap a e := fun ⟨x, y, z, u⟩ => ⟨x, y, z, fun h g => e _ (a h (z.follows.le.good h g)) ▸ u h g⟩
    gains δ m := fun ⟨a, ⟨_, b⟩, d, e⟩ => hp_lift (hp_of m fun _ _ q => ⟨q.1, a, ⟨_, b.trans q.2⟩, d, fun h g => by
      rw [q.2.worth]; linear_combination e h g⟩)
    batches z := fun ⟨a, ⟨_, b⟩, d, e⟩ => hp_lift (hp_wp (wp_coins_all fun _ _ _ n _ => ⟨n, a, ⟨_, b.to_at ..⟩, d, fun h g => by
      beta_reduce; rw [sum_eq_zero fun i m => mul_eq_zero_of_right _ (z h (d.follows.le.good h g) i (mem_range.1 m)), add_zero]; exact e h g⟩))
    move := fun {_ w _ r y} clear ⟨⟨_, a⟩, ⟨_, b⟩, d, e⟩ => by
      let f (m : Mind) := m.operands fun n i h => y n i (tabs w.2 h)
      have is n i h : (minds (thought w.2 f)).operand n i h = y n i (tabs L h) := by
        unfold f tabs; simp [Mind.operands, Mind.operand, d.follows.get]
      have t := d.follows.trans (.thought d.calm.going f)
      refine hp_lift (hp_think (hp_mono (hp_moveG (L := thought w.2 f) b.fine (calm_thought d.calm f) d.pool
        fun n i h h' u => by rw [is, is]; exact clear _ _ (fun _ o => o h h' (t.near _ _ u)) n i) ?_))
      rintro x p L' ⟨⟨u, c⟩, moved, ⟨_, g⟩, l, worth⟩
      have up := (Follows.thought d.calm.going f).trans l.follows
      refine ⟨moved, ⟨u, by rw [c, a]⟩, ⟨_, b.trans g⟩, ⟨l.calm, (by rw [c]; exact t : Follows ..).trans l.follows, l.pool⟩, fun h o => ?_⟩
      have := worth h o (fun _ => ρ (tabs L h)) (by
        rw [masks h (t.le.good h (l.follows.le.good h o)), a]; rfl)
      simp only [is] at this; linear_combination this + e h (up.le.good h o) }
include masks in
/-- **A block over G**, seen from the claim over the prime. -/
theorem hp_block {β} {s : Direct.State} {v : GV β} {r : Load} {r' : β → Load} {P : β → Prop} {Q : β → State → Prop} (fine : s.Fine) (lin : G.Fine)
    (calm : L.Calm) (pool : G.Stocked L) (claim : ∀ h, L.good h → G.worth (ρ (tabs L h)) + r (tabs L h) = 0)
    (h : letI := honestWalk A; letI := A.judge; ∀ Φ : Deck, Φ.ρ = ρ ∧ Φ.G = G ∧ (∀ i, L.Plainly (tabs L · i) → Φ.Open i) ∧
      (∀ E, (∀ h, L.good h → E (tabs L h)) → Φ.Given E) → ∀ w, Φ.I True w r → go v w fun b w' => Q b (Walk.s w') ∧ Φ.I (P b) w' (r' b)) :
    hp A (runG.V v G) s L fun y s' L' => Direct.Gains s s' 0 ∧ (∃ used t, y.2 = State.park t { G with used } ∧ Q y.1 t) ∧ y.2.Fine ∧
      Leads y.2 L L' ∧ ∀ h, L'.good h → y.2.worth (ρ (tabs L h)) + r' y.1 (tabs L h) = 0 := letI := A.judge
  hp_runG (hp_mono (h (.honest masks A (.start G s)) ⟨rfl, rfl, fun _ => id, fun _ => id⟩ ((G, _), L)
    ⟨⟨_, rfl⟩, ⟨_, .refl lin⟩, ⟨calm, .refl calm.going, pool⟩, claim⟩) fun _ _ _ ⟨q, ⟨u, e⟩, ⟨_, g⟩, l, z⟩ =>
      ⟨back_gains fine g.pending, ⟨u, _, congrArg (State.park _) e, q⟩, g.fine, ⟨l.1, l.2, l.3⟩, z⟩)
end Readable.Direct.Thd
