-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The deferred terms of a late claim close. -/
import Modular.QueriesCloseSteps
import Modular.Queries
import Modular.HonestMove
import Modular.Twins.Draws
noncomputable section
namespace Readable.Direct.Mod.Deferred
open Mod.Sumcheck Layer
variable [Setting] {x : QueryState.V} {o : Oracles.V} {s : State} {n : ℕ}
def aged (s : State) (y : QueryTerm.V) : QueryTerm.V := { y with table := { y.table with entry := (s.since y.age * y.table ·) } }
theorem mapM_since (f : QueryTerm.V → StateT QueryState.V (StateT Unit (StateT Oracles.V V)) QueryTerm.V)
    (h : ∀ y k, f y x () o k s = k (((aged s y, x), ()), o) s) (l : List _) (k) : l.mapM f x () o k s = k (((l.map (aged s), x), ()), o) s := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact (h ..).trans (ih _)
/-- **The equations of the closing.** -/
theorem draws_eq (h : x.Ok n) (o s) : ∃ m : StateT Oracles.V V Unit,
    (∀ k, run closeLateDraws.V k (x, (), o, s) = run m (fun _ p => k () ({ x with deferred := #[] }, (), p)) (o, s)) ∧
    (m = pure () ∧ x.waiting s.since = 0 ∨ ∃ (P : Prop) (S : _) (S' : _ → _) (Y : _) (Y' : _ → _) (K : _ → _ → F),
      m = (StateT.lift (V.require P) >>= fun _ => moving S Y >>= fun a => moving (S' a) (Y' a) >>= fun b => StateT.lift (V.addKnown (K a b))) ∧
      ((∀ s ∈ S, s.veilsAll = false) ∧ ∀ a, ∀ s ∈ S' a, s.veilsAll = false) ∧
      valueAll S Y = x.waiting s.since ∧ (P → ∀ a {κ}, Moved κ S a.point a.left → owedAll S Y a.left = valueAll (S' a) (Y' a)) ∧
      ∀ a (b : Outcome.V) {κ}, Moved κ (S' a) b.point b.left → owedAll (S' a) (Y' a) b.left = K a b) := by
  unfold closeLateDraws.V; simp only [Array.mapM_eq_mapM_toList]
  obtain ⟨qs, ⟨_ | ⟨y, l⟩⟩, t, links⟩ := x; · exact ⟨_, fun _ => rfl, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨P, S, S', Y, Y', K, e, plain, first, rest⟩ := closeTerms_eq (ds := (y :: l).map (aged s)) (qs.size - 1) h.queries
    (List.forall_mem_map.2 fun z m => (h.deferred z (by simpa using m)).1.imp_right fun f => ⟨f.1, f.2⟩)
  refine ⟨_, fun k => by exact (mapM_since _ (fun _ _ => rfl) _ _).trans (congrArg (run · (fun _ p => k () (⟨qs, #[], t, links⟩, (), p)) (o, s)) e),
    .inr ⟨P, S, S', Y, Y', K, rfl, by simp, first.trans (congrArg _ ((List.map_map ..).trans (List.map_congr_left fun z _ => ?_))), rest⟩⟩
  simp only [Function.comp, QueryTerm.V.val, aged, mul_left_comm _ (s.since _), overAll_mul]
theorem _root_.Readable.Direct.Mod.QueryState.V.Ok.closed (h : x.Ok n) (m since) :
    QueryState.V.Ok { x with deferred := #[] } m ∧ QueryState.V.waiting { x with deferred := #[] } since = 0 := ⟨{ h with deferred := by simp }, rfl⟩
/-- **The closing is sound.** All other terms gain cs. -/
theorem spec_draws [Large] (h : x.Ok n) (fine : s.Fine) (pools : o.Fine) (μ r) : wp closeLateDraws.V (x, (), o, s) fun _ p => ∃ o' s', ∃ cs : List F,
    p = ({ x with deferred := #[] }, (), o', s') ∧ o.Still o' ∧ (∃ δ, Gains (cs.foldl State.scale s) s' δ) ∧
    (s'.worth μ + cs.prod * r = 0 → s.worth μ + r + x.waiting s.since = 0) := fun goal k a => by
  obtain ⟨m, e, u⟩ := draws_eq h o s
  refine e k ▸ (?_ : wp m (o, s) _) goal _ fun _ _ => a _ _
  obtain ⟨rfl, z⟩ | ⟨P, S, S', Y, Y', K, rfl, plain, first, second, last⟩ := u
  · exact wp_pure ⟨_, _, [], rfl, rfl, ⟨_, .refl fine⟩, by simp [z]⟩
  refine wp_bind (wp_lift (wp_require fun p => wp_bind (wp_bind (wp_lift (wp_ghost (wp_mono (spec_move fine pools plain.1 μ r Y) ?_))))))
  rintro a ⟨o₁, s₁⟩ ⟨c, ⟨q₁, -, ⟨_, m₁⟩, _, g₁⟩, b₁⟩
  refine wp_bind (wp_bind (wp_lift (wp_ghost (wp_mono (spec_move g₁.fine (q₁.fine pools) (plain.2 a) μ (c * r) (Y' a)) ?_))))
  rintro b ⟨o₂, s₂⟩ ⟨d, ⟨q₂, -, ⟨_, m₂⟩, _, g₂⟩, b₂⟩
  refine wp_lift (wp_mono (wp_addKnown g₂.fine) fun _ s₃ g => ⟨_, _, [c, d], rfl, q₂.trans q₁, ⟨_, ((g₁.scale d).trans g₂).trans g⟩, fun z => ?_⟩)
  rw [second p a m₁, first] at b₁; rw [last a b m₂] at b₂
  rw [g.worth, List.prod_cons, List.prod_singleton] at z; exact b₁ (b₂ (by linear_combination z))
variable {A : Aim} {L : Ledger} {z : SecretV} {k m : ℕ} (fine : s.Fine) (calm : L.Calm) (pool : Stocked z k m o L)
/-- What late steps keep of the ledger. -/
def Kept (z : SecretV) (k m : ℕ) (o : Oracles.V) (L L' : Ledger) : Prop :=
  L'.Calm ∧ Follows L L' (· ∈ Finset.Ico k (k + m)) ∧ Stocked z k m o L' ∧ (minds L).Keeps (minds L')
theorem Kept.trans {o' L' L''} (a : Kept z k m o L L') (b : Kept z k m o' L' L'') : Kept z k m o' L L'' :=
  ⟨b.1, a.2.1.trans b.2.1, b.2.2.1, fun n u v => (b.2.2.2 n u v).trans (a.2.2.2 n u v)⟩
include fine calm pool
theorem hp_moving {ss Y} (plain : ∀ y ∈ ss, y.veilsAll = false) : hp A (moving ss Y) (o, s) L fun out p L' => ∃ c, After ss 1 o s c out p.1 p.2 ∧
    Kept z k m p.1 L L' ∧ ∀ h, L'.good h → ∀ μ : Meanings, μ z.key = (minds L).secret z.key h →
      p.2.worth μ + owedAll ss Y out.left = c * (s.worth μ + valueAll ss Y) := by
  let _ := A.judge
  have e n i g : (minds (thought L (shown Y))).operand n i g = Y n i := by simp [Mind.operand, Mind.operands]
  have keeps : (minds L).Keeps (minds (thought L (shown Y))) := fun _ _ ne => by rw [minds_thought]; exact Function.update_of_ne ne ..
  have same := congrFun (keeps "secret" (by decide) (by decide)) z.key
  refine hp_bind (hp_lift (hp_ghost (hp_mono (hp_move fine (calm_thought calm _) (pool.mono same) plain fun _ _ _ _ _ _ _ _ _ => by simp only [e]) ?_)))
  rintro _ _ (L' : Ledger) ⟨c, a, b, d⟩
  exact ⟨c, a, Kept.trans ⟨calm_thought calm _, .thought calm.going _, pool.mono same, keeps⟩ b, fun h g μ u => by
      simpa only [e] using d h g μ (u.trans (congrFun same h).symm)⟩
/-- **The closing is complete, and hides.** -/
theorem hp_draws (h : x.Ok n) : hp A closeLateDraws.V (x, (), o, s) L fun _ p L' => ∃ o' s', ∃ cs : List F,
    p = ({ x with deferred := #[] }, (), o', s') ∧ o.Still o' ∧ (∃ δ, Gains (cs.foldl State.scale s) s' δ) ∧ Kept z k m o' L L' ∧
    ∀ h, L'.good h → ∀ μ : Meanings, μ z.key = (minds L).secret z.key h → s'.worth μ = cs.prod * (s.worth μ + x.waiting s.since) := fun κ a => by
  let _ := A.judge
  obtain ⟨w, e, u⟩ := draws_eq h o s
  refine e κ ▸ (?_ : hp A w (o, s) L _) _ fun _ _ _ => a _ _ _
  obtain ⟨rfl, y⟩ | ⟨P, S, S', Y, Y', K, rfl, plain, first, second, last⟩ := u
  · exact hp_pure ⟨_, _, [], rfl, rfl, ⟨_, .refl fine⟩, ⟨calm, .refl calm.going, pool, fun _ _ _ => rfl⟩, by simp [y]⟩
  refine hp_bind (hp_lift (hp_wp (wp_require fun p => hp_bind (hp_mono (hp_moving fine calm pool plain.1) ?_))))
  rintro a ⟨o₁, s₁⟩ L₁ ⟨c, ⟨q₁, -, ⟨_, m₁⟩, _, g₁⟩, k₁, b₁⟩
  refine hp_bind (hp_mono (hp_moving g₁.fine k₁.1 k₁.2.2.1 (plain.2 a)) ?_)
  rintro b ⟨o₂, s₂⟩ L₂ ⟨d, ⟨q₂, -, ⟨_, m₂⟩, _, g₂⟩, k₂, b₂⟩
  refine hp_lift (hp_of (wp_addKnown g₂.fine) fun _ s₃ g => ⟨_, _, [c, d], rfl, q₂.trans q₁, ⟨_, ((g₁.scale d).trans g₂).trans g⟩,
    k₁.trans k₂, fun h v μ u => ?_⟩)
  rw [second p a m₁, first] at b₁; rw [last a b m₂] at b₂
  rw [g.worth, b₂ h v μ (u.trans (congrFun₂ (k₁.2.2.2 "secret" (by decide) (by decide)) ..).symm), b₁ h (k₂.2.1.le.good _ v) μ u]; simp; ring
end Readable.Direct.Mod.Deferred
